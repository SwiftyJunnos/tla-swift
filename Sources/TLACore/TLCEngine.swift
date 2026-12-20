import Foundation

public struct TLCOptions: Equatable, Sendable {
    public var maxStates: Int
    public var maxDepth: Int
    /// Overrides `.cfg`'s `CHECK_DEADLOCK` if non-nil. Defaults to `true` (TLC standard) when neither is set.
    public var checkDeadlock: Bool?

    public init(
        maxStates: Int = 100_000,
        maxDepth: Int = 200,
        checkDeadlock: Bool? = nil
    ) {
        self.maxStates = maxStates
        self.maxDepth = maxDepth
        self.checkDeadlock = checkDeadlock
    }
}

public struct TLCTraceStep: Equatable, Sendable {
    public let stepIndex: Int
    /// `nil` for `<Init>`.
    public let action: String?
    public let state: TLAState
    public let changes: [(name: String, old: TLAValue?, new: TLAValue?)]

    public init(
        stepIndex: Int,
        action: String?,
        state: TLAState,
        changes: [(name: String, old: TLAValue?, new: TLAValue?)] = []
    ) {
        self.stepIndex = stepIndex
        self.action = action
        self.state = state
        self.changes = changes
    }

    public static func == (lhs: TLCTraceStep, rhs: TLCTraceStep) -> Bool {
        lhs.stepIndex == rhs.stepIndex
            && lhs.action == rhs.action
            && lhs.state == rhs.state
            && lhs.changes.count == rhs.changes.count
            && zip(lhs.changes, rhs.changes).allSatisfy {
                $0.name == $1.name && $0.old == $1.old && $0.new == $1.new
            }
    }
}

public enum TLCResult: Equatable, Sendable {
    case passed(stats: CheckStats)
    case invariantViolation(invariant: String, trace: [TLCTraceStep], stats: CheckStats)
    case propertyViolation(property: String, trace: [TLCTraceStep], lassoLoopStart: Int?, stats: CheckStats)
    case deadlock(trace: [TLCTraceStep], stats: CheckStats)
    case error(error: TLCError, trace: [TLCTraceStep], stats: CheckStats)
    case limitReached(reason: LimitReason, stats: CheckStats)

    public var isPassed: Bool {
        if case .passed = self { return true }
        return false
    }

    public var stats: CheckStats {
        switch self {
        case .passed(let s),
             .invariantViolation(_, _, let s),
             .propertyViolation(_, _, _, let s),
             .deadlock(_, let s),
             .error(_, _, let s),
             .limitReached(_, let s):
            return s
        }
    }
}

/// Full TLC-compatible explicit-state model checker with:
/// - Multi-initial-state BFS safety verification
/// - State & action constraints
/// - Deadlock detection
/// - Temporal Liveness & Weak/Strong Fairness (`WF_v(A)`, `SF_v(A)`) via iterative Tarjan SCC
public struct TLCEngine: Sendable {
    public init() {}

    private struct Node {
        let state: TLAState
        let parentIndex: Int?
        let actionLabel: String?
        let depth: Int
    }

    private struct GraphEdge {
        let from: Int
        let to: Int
        let actionLabel: String
    }

    private struct FairnessConstraint {
        let kind: TLAFairnessKind
        let vars: TLAExpr
        let action: TLAExpr
        let boundLocals: [String: TLAValue]
    }

    private struct ResolvedSpec {
        let initExpr: TLAExpr
        let nextExpr: TLAExpr
        let fairness: [FairnessConstraint]
    }

    public func check(
        module: TLAModule,
        config: TLCConfig = TLCConfig(),
        options: TLCOptions = TLCOptions()
    ) -> TLCResult {
        let clock = ContinuousClock()
        let start = clock.now

        func elapsedMs() -> Double {
            let d = start.duration(to: clock.now)
            return Double(d.components.seconds) * 1000.0
                + Double(d.components.attoseconds) / 1e15
        }

        let evaluator: TLCEvaluator
        do {
            evaluator = try TLCEvaluator(module: module, config: config)
        } catch let err as TLCError {
            return .error(error: err, trace: [], stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs()))
        } catch {
            return .error(error: .invalidSpecification("\(error)"), trace: [], stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs()))
        }

        // Check ASSUME statements
        for assume in module.assumptions {
            do {
                let ok = try evaluator.evalBool(assume, ctx: .init(), context: "ASSUME")
                if !ok {
                    return .error(
                        error: .assertionFailed("ASSUME statement evaluated to FALSE"),
                        trace: [],
                        stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs())
                    )
                }
            } catch let err as TLCError {
                return .error(error: err, trace: [], stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs()))
            } catch {
                return .error(error: .invalidSpecification("\(error)"), trace: [], stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs()))
            }
        }

        // Resolve Init, Next, and Fairness constraints from SPECIFICATION or INIT/NEXT
        let resolved: ResolvedSpec
        do {
            resolved = try resolveSpec(module: module, config: config, evaluator: evaluator)
        } catch let err as TLCError {
            return .error(error: err, trace: [], stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs()))
        } catch {
            return .error(error: .invalidSpecification("\(error)"), trace: [], stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs()))
        }

        // Enumerate initial states
        let initialStates: [TLAState]
        do {
            let rawInit = try evaluator.solveInit(resolved.initExpr)
            initialStates = try rawInit.filter { state in
                try checkConstraints(config.constraints, state: state, evaluator: evaluator)
            }
        } catch let err as TLCError {
            return .error(error: err, trace: [], stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs()))
        } catch {
            return .error(error: .invalidSpecification("\(error)"), trace: [], stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs()))
        }

        if initialStates.isEmpty {
            return .error(
                error: .invalidSpecification("Init predicate yielded 0 initial states"),
                trace: [],
                stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs())
            )
        }

        let needGraph = !config.properties.isEmpty
        let checkDeadlock = options.checkDeadlock ?? config.checkDeadlock ?? true

        var nodes: [Node] = []
        var stateToIndex: [TLAState: Int] = [:]
        var initialIndices: [Int] = []
        var edges: [GraphEdge] = []
        var adj: [[Int]] = []
        var edgeByPair: [Int: [Int: String]] = [:]

        func buildTrace(endingAt index: Int) -> [TLCTraceStep] {
            var chain: [Node] = []
            var cur: Int? = index
            while let idx = cur {
                chain.append(nodes[idx])
                cur = nodes[idx].parentIndex
            }
            chain.reverse()
            return formatTraceChain(chain)
        }

        // Insert initial states and check invariants on them
        for st in initialStates {
            let idx = nodes.count
            nodes.append(Node(state: st, parentIndex: nil, actionLabel: nil, depth: 0))
            stateToIndex[st] = idx
            initialIndices.append(idx)
            if needGraph { adj.append([]) }

            if let violation = checkInvariants(config.invariants, state: st, evaluator: evaluator, nodeIndex: idx, buildTrace: buildTrace, stats: CheckStats(distinctStates: nodes.count, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs())) {
                return violation
            }
        }

        var queueHead = 0
        var transitionsEvaluated = 0
        var maxDepthReached = 0
        var hitDepthLimit = false

        // BFS exploration
        while queueHead < nodes.count {
            let currentIdx = queueHead
            queueHead += 1
            let current = nodes[currentIdx]

            if current.depth >= options.maxDepth {
                hitDepthLimit = true
                continue
            }

            let steps: [TLCLabeledStep]
            do {
                steps = try evaluator.solveNext(resolved.nextExpr, from: current.state)
            } catch let err as TLCError {
                return .error(
                    error: err,
                    trace: buildTrace(endingAt: currentIdx),
                    stats: CheckStats(distinctStates: nodes.count, transitionsEvaluated: transitionsEvaluated, maxDepthReached: maxDepthReached, durationMs: elapsedMs())
                )
            } catch {
                return .error(
                    error: .invalidSpecification("\(error)"),
                    trace: buildTrace(endingAt: currentIdx),
                    stats: CheckStats(distinctStates: nodes.count, transitionsEvaluated: transitionsEvaluated, maxDepthReached: maxDepthReached, durationMs: elapsedMs())
                )
            }

            var anyEnabled = false

            for step in steps {
                // Action constraints & state constraints
                do {
                    if !config.actionConstraints.isEmpty {
                        let ok = try checkActionConstraints(config.actionConstraints, from: current.state, to: step.nextState, evaluator: evaluator)
                        if !ok { continue }
                    }
                    if !config.constraints.isEmpty {
                        let ok = try checkConstraints(config.constraints, state: step.nextState, evaluator: evaluator)
                        if !ok { continue }
                    }
                } catch let err as TLCError {
                    return .error(
                        error: err,
                        trace: buildTrace(endingAt: currentIdx),
                        stats: CheckStats(distinctStates: nodes.count, transitionsEvaluated: transitionsEvaluated, maxDepthReached: maxDepthReached, durationMs: elapsedMs())
                    )
                } catch {
                    return .error(
                        error: .invalidSpecification("\(error)"),
                        trace: buildTrace(endingAt: currentIdx),
                        stats: CheckStats(distinctStates: nodes.count, transitionsEvaluated: transitionsEvaluated, maxDepthReached: maxDepthReached, durationMs: elapsedMs())
                    )
                }

                anyEnabled = true
                transitionsEvaluated += 1

                let targetIdx: Int
                if let existing = stateToIndex[step.nextState] {
                    targetIdx = existing
                } else {
                    let nextDepth = current.depth + 1
                    if nextDepth > maxDepthReached { maxDepthReached = nextDepth }
                    targetIdx = nodes.count
                    nodes.append(Node(state: step.nextState, parentIndex: currentIdx, actionLabel: step.actionLabel, depth: nextDepth))
                    stateToIndex[step.nextState] = targetIdx
                    if needGraph { adj.append([]) }

                    if let violation = checkInvariants(
                        config.invariants,
                        state: step.nextState,
                        evaluator: evaluator,
                        nodeIndex: targetIdx,
                        buildTrace: buildTrace,
                        stats: CheckStats(distinctStates: nodes.count, transitionsEvaluated: transitionsEvaluated, maxDepthReached: maxDepthReached, durationMs: elapsedMs())
                    ) {
                        return violation
                    }

                    if nodes.count >= options.maxStates {
                        return .limitReached(
                            reason: .maxStates(options.maxStates),
                            stats: CheckStats(distinctStates: nodes.count, transitionsEvaluated: transitionsEvaluated, maxDepthReached: maxDepthReached, durationMs: elapsedMs())
                        )
                    }
                }

                if needGraph {
                    if edgeByPair[currentIdx]?[targetIdx] == nil {
                        adj[currentIdx].append(targetIdx)
                        edgeByPair[currentIdx, default: [:]][targetIdx] = step.actionLabel
                        edges.append(GraphEdge(from: currentIdx, to: targetIdx, actionLabel: step.actionLabel))
                    }
                }
            }

            if checkDeadlock && !anyEnabled {
                return .deadlock(
                    trace: buildTrace(endingAt: currentIdx),
                    stats: CheckStats(distinctStates: nodes.count, transitionsEvaluated: transitionsEvaluated, maxDepthReached: maxDepthReached, durationMs: elapsedMs())
                )
            }
        }

        let stats = CheckStats(
            distinctStates: nodes.count,
            transitionsEvaluated: transitionsEvaluated,
            maxDepthReached: maxDepthReached,
            durationMs: elapsedMs()
        )

        if hitDepthLimit {
            return .limitReached(reason: .maxDepth(options.maxDepth), stats: stats)
        }

        // Liveness & Temporal Property Checking via Iterative Tarjan SCC
        if !config.properties.isEmpty {
            do {
                let checker = try LivenessChecker(
                    nodes: nodes,
                    initialIndices: initialIndices,
                    adj: adj,
                    edgeLabels: edgeByPair,
                    fairness: resolved.fairness,
                    evaluator: evaluator
                )
                for propName in config.properties {
                    guard let propDef = evaluator.lookupOperator(propName, localOps: [:]) else {
                        return .error(error: .undefinedIdentifier(propName), trace: [], stats: stats)
                    }
                    if let failure = try checker.checkProperty(name: propName, expr: propDef.body) {
                        return .propertyViolation(
                            property: propName,
                            trace: failure.trace,
                            lassoLoopStart: failure.loopStart,
                            stats: CheckStats(
                                distinctStates: nodes.count,
                                transitionsEvaluated: transitionsEvaluated,
                                maxDepthReached: maxDepthReached,
                                durationMs: elapsedMs()
                            )
                        )
                    }
                }
            } catch let err as TLCError {
                return .error(error: err, trace: [], stats: stats)
            } catch {
                return .error(error: .invalidSpecification("\(error)"), trace: [], stats: stats)
            }
        }

        return .passed(stats: CheckStats(
            distinctStates: nodes.count,
            transitionsEvaluated: transitionsEvaluated,
            maxDepthReached: maxDepthReached,
            durationMs: elapsedMs()
        ))
    }

    // MARK: - Spec Resolution (INIT/NEXT or SPECIFICATION Spec)

    private func resolveSpec(module: TLAModule, config: TLCConfig, evaluator: TLCEvaluator) throws -> ResolvedSpec {
        if let specName = config.specification {
            guard let specDef = evaluator.lookupOperator(specName, localOps: [:]) else {
                throw TLCError.undefinedIdentifier(specName)
            }
            var initParts: [TLAExpr] = []
            var nextExpr: TLAExpr?
            var fairness: [FairnessConstraint] = []

            try unpackSpecFormula(
                specDef.body,
                evaluator: evaluator,
                locals: [:],
                initParts: &initParts,
                nextExpr: &nextExpr,
                fairness: &fairness,
                depth: 0
            )

            guard !initParts.isEmpty else {
                throw TLCError.invalidSpecification("SPECIFICATION '\(specName)' has no Init conjunct")
            }
            guard let resolvedNext = nextExpr else {
                throw TLCError.invalidSpecification("SPECIFICATION '\(specName)' has no [][Next]_vars conjunct")
            }
            let initCombined = initParts.dropFirst().reduce(initParts[0]) { .binary(.and, $0, $1) }
            return ResolvedSpec(initExpr: initCombined, nextExpr: resolvedNext, fairness: fairness)
        }

        let initName = config.initName ?? "Init"
        let nextName = config.nextName ?? "Next"
        guard let initDef = evaluator.lookupOperator(initName, localOps: [:]) else {
            throw TLCError.undefinedIdentifier(initName)
        }
        guard let nextDef = evaluator.lookupOperator(nextName, localOps: [:]) else {
            throw TLCError.undefinedIdentifier(nextName)
        }
        return ResolvedSpec(initExpr: initDef.body, nextExpr: nextDef.body, fairness: [])
    }

    private func unpackSpecFormula(
        _ expr: TLAExpr,
        evaluator: TLCEvaluator,
        locals: [String: TLAValue],
        initParts: inout [TLAExpr],
        nextExpr: inout TLAExpr?,
        fairness: inout [FairnessConstraint],
        depth: Int
    ) throws {
        if depth > 32 { throw TLCError.recursionLimitExceeded("SPECIFICATION") }

        switch expr {
        case .binary(.and, let lhs, let rhs):
            try unpackSpecFormula(lhs, evaluator: evaluator, locals: locals, initParts: &initParts, nextExpr: &nextExpr, fairness: &fairness, depth: depth + 1)
            try unpackSpecFormula(rhs, evaluator: evaluator, locals: locals, initParts: &initParts, nextExpr: &nextExpr, fairness: &fairness, depth: depth + 1)

        case .unary(.always, .stutterAction(let action, _)):
            nextExpr = action

        case .fairness(let kind, let vars, let action):
            fairness.append(FairnessConstraint(kind: kind, vars: vars, action: action, boundLocals: locals))

        case .quantifier(.forall, let bounds, let body) where containsFairness(body):
            // Expand `\A p \in Proc : WF_vars(Action(p))` into concrete per-element fairness constraints!
            let expandedEnvs = try expandConstantBounds(bounds, evaluator: evaluator, locals: locals)
            for env in expandedEnvs {
                try unpackSpecFormula(body, evaluator: evaluator, locals: env, initParts: &initParts, nextExpr: &nextExpr, fairness: &fairness, depth: depth + 1)
            }

        case .identifier(let name):
            if let def = evaluator.lookupOperator(name, localOps: [:]), def.params.isEmpty {
                if containsTemporalOrFairness(def.body, evaluator: evaluator, depth: 0) {
                    try unpackSpecFormula(def.body, evaluator: evaluator, locals: locals, initParts: &initParts, nextExpr: &nextExpr, fairness: &fairness, depth: depth + 1)
                    return
                }
            }
            initParts.append(expr)

        default:
            initParts.append(expr)
        }
    }

    private func containsFairness(_ expr: TLAExpr) -> Bool {
        switch expr {
        case .fairness: return true
        case .binary(.and, let l, let r): return containsFairness(l) || containsFairness(r)
        case .quantifier(.forall, _, let b): return containsFairness(b)
        default: return false
        }
    }

    private func containsTemporalOrFairness(_ expr: TLAExpr, evaluator: TLCEvaluator, depth: Int) -> Bool {
        if depth > 16 { return false }
        switch expr {
        case .fairness, .unary(.always, _), .unary(.eventually, _), .binary(.leadsTo, _, _), .stutterAction:
            return true
        case .binary(.and, let l, let r):
            return containsTemporalOrFairness(l, evaluator: evaluator, depth: depth + 1)
                || containsTemporalOrFairness(r, evaluator: evaluator, depth: depth + 1)
        case .quantifier(.forall, _, let b):
            return containsTemporalOrFairness(b, evaluator: evaluator, depth: depth + 1)
        case .identifier(let name):
            if let def = evaluator.lookupOperator(name, localOps: [:]), def.params.isEmpty {
                return containsTemporalOrFairness(def.body, evaluator: evaluator, depth: depth + 1)
            }
            return false
        default:
            return false
        }
    }

    private func expandConstantBounds(
        _ bounds: [TLABound],
        evaluator: TLCEvaluator,
        locals: [String: TLAValue]
    ) throws -> [[String: TLAValue]] {
        var envs: [[String: TLAValue]] = [locals]
        for bound in bounds {
            for pat in bound.patterns {
                var next: [[String: TLAValue]] = []
                for env in envs {
                    let domVal = try evaluator.evalExpr(bound.domain, ctx: .init(locals: env))
                    guard case .set(let items) = domVal else {
                        throw TLCError.typeMismatch(expected: "Set", got: domVal, context: "fairness domain")
                    }
                    for item in items {
                        var ext = env
                        switch pat {
                        case .single(let n): ext[n] = item
                        case .tuple(let ns):
                            guard case .tuple(let vs) = item, vs.count == ns.count else {
                                throw TLCError.typeMismatch(expected: "Tuple", got: item, context: "fairness tuple")
                            }
                            for (n, v) in zip(ns, vs) { ext[n] = v }
                        }
                        next.append(ext)
                    }
                }
                envs = next
            }
        }
        return envs
    }

    // MARK: - Invariant & Constraint Checks

    private func checkInvariants(
        _ invariants: [String],
        state: TLAState,
        evaluator: TLCEvaluator,
        nodeIndex: Int,
        buildTrace: (Int) -> [TLCTraceStep],
        stats: CheckStats
    ) -> TLCResult? {
        for invName in invariants {
            guard let def = evaluator.lookupOperator(invName, localOps: [:]) else {
                return .error(error: .undefinedIdentifier(invName), trace: buildTrace(nodeIndex), stats: stats)
            }
            do {
                let ok = try evaluator.evalBool(def.body, ctx: .init(current: state), context: "invariant '\(invName)'")
                if !ok {
                    return .invariantViolation(invariant: invName, trace: buildTrace(nodeIndex), stats: stats)
                }
            } catch let err as TLCError {
                return .error(error: err, trace: buildTrace(nodeIndex), stats: stats)
            } catch {
                return .error(error: .invalidSpecification("\(error)"), trace: buildTrace(nodeIndex), stats: stats)
            }
        }
        return nil
    }

    private func checkConstraints(_ names: [String], state: TLAState, evaluator: TLCEvaluator) throws -> Bool {
        for name in names {
            guard let def = evaluator.lookupOperator(name, localOps: [:]) else {
                throw TLCError.undefinedIdentifier(name)
            }
            if !(try evaluator.evalBool(def.body, ctx: .init(current: state), context: "CONSTRAINT '\(name)'")) {
                return false
            }
        }
        return true
    }

    private func checkActionConstraints(_ names: [String], from: TLAState, to: TLAState, evaluator: TLCEvaluator) throws -> Bool {
        for name in names {
            guard let def = evaluator.lookupOperator(name, localOps: [:]) else {
                throw TLCError.undefinedIdentifier(name)
            }
            if !(try evaluator.evalBool(def.body, ctx: .init(current: from, next: to), context: "ACTION_CONSTRAINT '\(name)'")) {
                return false
            }
        }
        return true
    }

    private static func formatTraceChain(_ chain: [Node]) -> [TLCTraceStep] {
        var steps: [TLCTraceStep] = []
        for (i, node) in chain.enumerated() {
            let changes = i == 0 ? [] : node.state.changedVariables(from: chain[i - 1].state)
            steps.append(TLCTraceStep(
                stepIndex: i,
                action: node.actionLabel,
                state: node.state,
                changes: changes
            ))
        }
        return steps
    }

    private func formatTraceChain(_ chain: [Node]) -> [TLCTraceStep] {
        Self.formatTraceChain(chain)
    }

    // MARK: - Tarjan SCC Liveness & Fairness Checker

    private struct LivenessFailure {
        let trace: [TLCTraceStep]
        let loopStart: Int?
    }

    private struct PrecomputedFairness {
        let kind: TLAFairnessKind
        /// `enabled[u]` = true iff `<<A>>_v` is enabled in state `u`.
        let enabled: [Bool]
        /// Set of `(u, w)` pairs where transition `u -> w` executes `<<A>>_v`.
        let firedEdges: [Set<Int>]
    }

    private final class LivenessChecker {
        let nodes: [Node]
        let initialIndices: [Int]
        let adj: [[Int]]
        let edgeLabels: [Int: [Int: String]]
        let evaluator: TLCEvaluator
        let fairness: [PrecomputedFairness]

        init(
            nodes: [Node],
            initialIndices: [Int],
            adj: [[Int]],
            edgeLabels: [Int: [Int: String]],
            fairness: [FairnessConstraint],
            evaluator: TLCEvaluator
        ) throws {
            self.nodes = nodes
            self.initialIndices = initialIndices
            self.adj = adj
            self.edgeLabels = edgeLabels
            self.evaluator = evaluator

            var precomputed: [PrecomputedFairness] = []
            for f in fairness {
                let angleExpr: TLAExpr = .angleAction(action: f.action, vars: f.vars)
                var enabled = Array(repeating: false, count: nodes.count)
                var firedEdges = Array(repeating: Set<Int>(), count: nodes.count)

                for u in 0..<nodes.count {
                    let steps = try evaluator.solveNext(angleExpr, from: nodes[u].state, initialLocals: f.boundLocals)
                    if !steps.isEmpty {
                        enabled[u] = true
                        let nextSet = Set(steps.map(\.nextState))
                        for w in adj[u] where nextSet.contains(nodes[w].state) {
                            firedEdges[u].insert(w)
                        }
                    }
                }
                precomputed.append(PrecomputedFairness(kind: f.kind, enabled: enabled, firedEdges: firedEdges))
            }
            self.fairness = precomputed
        }

        func checkProperty(name: String, expr: TLAExpr, locals: [String: TLAValue] = [:]) throws -> LivenessFailure? {
            switch expr {
            case .binary(.and, let lhs, let rhs):
                if let f = try checkProperty(name: name, expr: lhs, locals: locals) { return f }
                return try checkProperty(name: name, expr: rhs, locals: locals)

            case .quantifier(.forall, let bounds, let body):
                let envs = try expandBounds(bounds, locals: locals)
                for env in envs {
                    if let f = try checkProperty(name: name, expr: body, locals: env) { return f }
                }
                return nil

            case .identifier(let opName):
                if let def = evaluator.lookupOperator(opName, localOps: [:]), def.params.isEmpty {
                    return try checkProperty(name: name, expr: def.body, locals: locals)
                }
                // Bare state predicate: must hold in all initial states
                return try checkInitialPredicate(expr, locals: locals)

            case .unary(.always, .unary(.eventually, let inner)):
                // `[]<>P`: violated if there is any reachable fair SCC completely within `~P`
                let holdsP = try evaluateStatePredicate(inner, locals: locals)
                let notP = Set((0..<nodes.count).filter { !holdsP[$0] })
                if let scc = findFairSCC(within: notP) {
                    return buildLassoFailure(scc: scc, stemStartNodes: initialIndices, allowedStem: Set(0..<nodes.count))
                }
                return nil

            case .unary(.eventually, .unary(.always, let inner)):
                // `<>[]P`: violated if there is any reachable fair SCC containing at least one `~P` state
                let holdsP = try evaluateStatePredicate(inner, locals: locals)
                let allNodes = Set(0..<nodes.count)
                if let scc = findFairSCC(within: allNodes, requiring: { component in
                    component.contains { !holdsP[$0] }
                }) {
                    return buildLassoFailure(scc: scc, stemStartNodes: initialIndices, allowedStem: allNodes)
                }
                return nil

            case .unary(.always, let inner):
                // `[]P`: safety check on every reachable state
                let holdsP = try evaluateStatePredicate(inner, locals: locals)
                for i in 0..<nodes.count where !holdsP[i] {
                    return LivenessFailure(trace: buildStemTrace(to: i), loopStart: nil)
                }
                return nil

            case .unary(.eventually, let inner):
                // `<>P`: violated if an initial state in `~P` can reach a fair SCC while staying in `~P`
                let holdsP = try evaluateStatePredicate(inner, locals: locals)
                let notP = Set((0..<nodes.count).filter { !holdsP[$0] })
                let startInNotP = initialIndices.filter { notP.contains($0) }
                let reachableNotP = reachableNodes(from: startInNotP, restrictedTo: notP)
                if let scc = findFairSCC(within: reachableNotP) {
                    return buildLassoFailure(scc: scc, stemStartNodes: startInNotP, allowedStem: reachableNotP)
                }
                return nil

            case .binary(.leadsTo, let pExpr, let qExpr):
                // `P ~> Q` (`[](P => <>Q)`): violated if a reachable `P /\ ~Q` state can reach a fair SCC staying in `~Q`
                let holdsP = try evaluateStatePredicate(pExpr, locals: locals)
                let holdsQ = try evaluateStatePredicate(qExpr, locals: locals)
                let notQ = Set((0..<nodes.count).filter { !holdsQ[$0] })
                let triggerStates = (0..<nodes.count).filter { holdsP[$0] && !holdsQ[$0] }
                if triggerStates.isEmpty { return nil }
                let reachableWithoutQ = reachableNodes(from: triggerStates, restrictedTo: notQ)
                if let scc = findFairSCC(within: reachableWithoutQ) {
                    // Build stem: Init -> triggerState -> scc -> cycle
                    return buildLeadsToLasso(triggers: triggerStates, scc: scc, allowedMid: reachableWithoutQ)
                }
                return nil

            default:
                return try checkInitialPredicate(expr, locals: locals)
            }
        }

        private func checkInitialPredicate(_ expr: TLAExpr, locals: [String: TLAValue]) throws -> LivenessFailure? {
            for idx in initialIndices {
                let ok = try evaluator.evalBool(expr, ctx: .init(current: nodes[idx].state, locals: locals))
                if !ok {
                    return LivenessFailure(trace: buildStemTrace(to: idx), loopStart: nil)
                }
            }
            return nil
        }

        private func evaluateStatePredicate(_ expr: TLAExpr, locals: [String: TLAValue]) throws -> [Bool] {
            var res = Array(repeating: false, count: nodes.count)
            for i in 0..<nodes.count {
                res[i] = try evaluator.evalBool(expr, ctx: .init(current: nodes[i].state, locals: locals))
            }
            return res
        }

        private func reachableNodes(from starts: [Int], restrictedTo allowed: Set<Int>) -> Set<Int> {
            var visited = Set<Int>()
            var queue: [Int] = []
            for s in starts where allowed.contains(s) {
                if visited.insert(s).inserted { queue.append(s) }
            }
            var head = 0
            while head < queue.count {
                let u = queue[head]; head += 1
                for w in adj[u] where allowed.contains(w) {
                    if visited.insert(w).inserted { queue.append(w) }
                }
            }
            return visited
        }

        /// Finds a fair SCC within `subset` satisfying optional predicate `requiring`.
        /// Uses iterative Tarjan SCC + exact Emerson-Lei WF/SF pruning!
        private func findFairSCC(
            within subset: Set<Int>,
            requiring predicate: (([Int]) -> Bool)? = nil
        ) -> [Int]? {
            if subset.isEmpty { return nil }
            var worklist: [Set<Int>] = [subset]

            while let currentSub = worklist.popLast() {
                if currentSub.isEmpty { continue }
                let sccs = tarjanSCC(in: currentSub)

                for component in sccs {
                    if let predicate, !predicate(component) {
                        continue
                    }
                    let compSet = Set(component)
                    var violatedWF = false
                    var sfRemoveSet = Set<Int>()

                    for f in fairness {
                        let anyFiredInside = component.contains { u in
                            f.firedEdges[u].contains { compSet.contains($0) }
                        }
                        if anyFiredInside { continue }

                        switch f.kind {
                        case .weak:
                            let allEnabled = component.allSatisfy { f.enabled[$0] }
                            if allEnabled {
                                // WF violated across the entire component (and any sub-component)
                                violatedWF = true
                            }
                        case .strong:
                            let enabledHere = component.filter { f.enabled[$0] }
                            if !enabledHere.isEmpty {
                                // SF cannot hold on any sub-component containing these enabled states
                                sfRemoveSet.formUnion(enabledHere)
                            }
                        }
                        if violatedWF { break }
                    }

                    if violatedWF {
                        continue
                    }
                    if !sfRemoveSet.isEmpty {
                        let remainder = compSet.subtracting(sfRemoveSet)
                        if !remainder.isEmpty {
                            worklist.append(remainder)
                        }
                        continue
                    }

                    // All fairness constraints satisfied on this SCC!
                    return component
                }
            }

            return nil
        }

        /// Tarjan's strongly connected components algorithm restricted to `allowed`.
        private func tarjanSCC(in allowed: Set<Int>) -> [[Int]] {
            var index = 0
            var indices: [Int: Int] = [:]
            var lowlink: [Int: Int] = [:]
            var onStack = Set<Int>()
            var stack: [Int] = []
            var result: [[Int]] = []

            func strongConnect(_ v: Int) {
                indices[v] = index
                lowlink[v] = index
                index += 1
                stack.append(v)
                onStack.insert(v)

                for w in adj[v] where allowed.contains(w) {
                    if indices[w] == nil {
                        strongConnect(w)
                        lowlink[v] = min(lowlink[v]!, lowlink[w]!)
                    } else if onStack.contains(w) {
                        lowlink[v] = min(lowlink[v]!, indices[w]!)
                    }
                }

                if lowlink[v] == indices[v] {
                    var comp: [Int] = []
                    while let w = stack.popLast() {
                        onStack.remove(w)
                        comp.append(w)
                        if w == v { break }
                    }
                    result.append(comp)
                }
            }

            for v in allowed.sorted() where indices[v] == nil {
                strongConnect(v)
            }
            return result
        }

        // MARK: - Lasso Counterexample Reconstruction

        private func buildStemTrace(to target: Int) -> [TLCTraceStep] {
            var chain: [Node] = []
            var cur: Int? = target
            while let idx = cur {
                chain.append(nodes[idx])
                cur = nodes[idx].parentIndex
            }
            chain.reverse()
            return TLCEngine.formatTraceChain(chain)
        }

        private func shortestPath(from starts: [Int], to goals: Set<Int>, allowed: Set<Int>) -> [Int]? {
            var parent: [Int: Int] = [:]
            var visited = Set<Int>()
            var queue: [Int] = []
            for s in starts where allowed.contains(s) {
                if goals.contains(s) { return [s] }
                if visited.insert(s).inserted { queue.append(s) }
            }
            var head = 0
            while head < queue.count {
                let u = queue[head]; head += 1
                for w in adj[u] where allowed.contains(w) {
                    if visited.insert(w).inserted {
                        parent[w] = u
                        if goals.contains(w) {
                            var path = [w]
                            var cur = w
                            while let p = parent[cur] {
                                path.append(p)
                                cur = p
                            }
                            return path.reversed()
                        }
                        queue.append(w)
                    }
                }
            }
            return nil
        }

        private func buildCycle(startingAt anchor: Int, inside compSet: Set<Int>) -> [Int] {
            // Collect all states we should visit inside the SCC so every fair action or witness state is traversed
            if compSet.count == 1 {
                return [anchor] // Stuttering loop `anchor -> anchor`
            }
            var path = [anchor]
            var cur = anchor
            var targets = Array(compSet.subtracting([anchor])).sorted()
            while !targets.isEmpty {
                let nextTarget = targets.removeFirst()
                if let leg = shortestPath(from: [cur], to: [nextTarget], allowed: compSet) {
                    path.append(contentsOf: leg.dropFirst())
                    cur = nextTarget
                    targets.removeAll { path.contains($0) }
                }
            }
            // Close the loop back to anchor
            if cur != anchor, let back = shortestPath(from: [cur], to: [anchor], allowed: compSet) {
                path.append(contentsOf: back.dropFirst().dropLast())
            }
            return path
        }

        private func buildLassoFailure(scc: [Int], stemStartNodes: [Int], allowedStem: Set<Int>) -> LivenessFailure {
            let compSet = Set(scc)
            let stem = shortestPath(from: stemStartNodes, to: compSet, allowed: allowedStem) ?? [scc[0]]
            let anchor = stem.last!
            let loopStart = stem.count - 1
            let cycle = buildCycle(startingAt: anchor, inside: compSet)
            let fullIndices = stem + Array(cycle.dropFirst())
            return LivenessFailure(trace: indicesToTrace(fullIndices), loopStart: loopStart)
        }

        private func buildLeadsToLasso(triggers: [Int], scc: [Int], allowedMid: Set<Int>) -> LivenessFailure {
            let compSet = Set(scc)
            let mid = shortestPath(from: triggers, to: compSet, allowed: allowedMid) ?? [scc[0]]
            let trigger = mid[0]
            let prefix = shortestPath(from: initialIndices, to: [trigger], allowed: Set(0..<nodes.count)) ?? [trigger]
            let stem = prefix + Array(mid.dropFirst())
            let anchor = stem.last!
            let loopStart = stem.count - 1
            let cycle = buildCycle(startingAt: anchor, inside: compSet)
            let fullIndices = stem + Array(cycle.dropFirst())
            return LivenessFailure(trace: indicesToTrace(fullIndices), loopStart: loopStart)
        }

        private func indicesToTrace(_ indices: [Int]) -> [TLCTraceStep] {
            var steps: [TLCTraceStep] = []
            for (stepNum, nodeIdx) in indices.enumerated() {
                let state = nodes[nodeIdx].state
                if stepNum == 0 {
                    steps.append(TLCTraceStep(stepIndex: 0, action: nil, state: state, changes: []))
                } else {
                    let prevIdx = indices[stepNum - 1]
                    let label = edgeLabels[prevIdx]?[nodeIdx] ?? (prevIdx == nodeIdx ? "Stuttering" : "Next")
                    let changes = state.changedVariables(from: nodes[prevIdx].state)
                    steps.append(TLCTraceStep(stepIndex: stepNum, action: label, state: state, changes: changes))
                }
            }
            return steps
        }

        private func expandBounds(_ bounds: [TLABound], locals: [String: TLAValue]) throws -> [[String: TLAValue]] {
            var envs = [locals]
            for bound in bounds {
                for pat in bound.patterns {
                    var next: [[String: TLAValue]] = []
                    for env in envs {
                        let dom = try evaluator.evalExpr(bound.domain, ctx: .init(locals: env))
                        guard case .set(let items) = dom else {
                            throw TLCError.typeMismatch(expected: "Set", got: dom, context: "property quantifier")
                        }
                        for item in items {
                            var ext = env
                            if case .single(let n) = pat { ext[n] = item }
                            next.append(ext)
                        }
                    }
                    envs = next
                }
            }
            return envs
        }
    }
}
