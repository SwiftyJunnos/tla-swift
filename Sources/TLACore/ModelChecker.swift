import Foundation

public struct CheckOptions: Equatable, Sendable {
    public var maxStates: Int
    public var maxDepth: Int
    public var checkDeadlock: Bool

    public init(
        maxStates: Int = 100_000,
        maxDepth: Int = 100,
        checkDeadlock: Bool = false
    ) {
        self.maxStates = maxStates
        self.maxDepth = maxDepth
        self.checkDeadlock = checkDeadlock
    }
}

public struct CheckStats: Equatable, Sendable {
    public let distinctStates: Int
    public let transitionsEvaluated: Int
    public let maxDepthReached: Int
    public let durationMs: Double

    public init(
        distinctStates: Int,
        transitionsEvaluated: Int,
        maxDepthReached: Int,
        durationMs: Double
    ) {
        self.distinctStates = distinctStates
        self.transitionsEvaluated = transitionsEvaluated
        self.maxDepthReached = maxDepthReached
        self.durationMs = durationMs
    }
}

public struct TraceStep: Equatable, Sendable {
    public let stepIndex: Int
    /// `nil` for the initial state (`<Init>`).
    public let action: String?
    public let state: State
    public let changes: [(name: String, old: Value?, new: Value?)]

    public init(
        stepIndex: Int,
        action: String?,
        state: State,
        changes: [(name: String, old: Value?, new: Value?)] = []
    ) {
        self.stepIndex = stepIndex
        self.action = action
        self.state = state
        self.changes = changes
    }

    public static func == (lhs: TraceStep, rhs: TraceStep) -> Bool {
        lhs.stepIndex == rhs.stepIndex
            && lhs.action == rhs.action
            && lhs.state == rhs.state
            && lhs.changes.count == rhs.changes.count
            && zip(lhs.changes, rhs.changes).allSatisfy {
                $0.name == $1.name && $0.old == $1.old && $0.new == $1.new
            }
    }
}

public enum LimitReason: Equatable, Sendable, CustomStringConvertible {
    case maxStates(Int)
    case maxDepth(Int)

    public var description: String {
        switch self {
        case .maxStates(let n): return "Reached max state limit (\(n))"
        case .maxDepth(let n): return "Reached max depth limit (\(n))"
        }
    }
}

public enum CheckResult: Equatable, Sendable {
    case passed(stats: CheckStats)
    case invariantViolation(invariant: String, trace: [TraceStep], stats: CheckStats)
    case deadlock(trace: [TraceStep], stats: CheckStats)
    case evaluationError(error: EvalError, action: String?, trace: [TraceStep], stats: CheckStats)
    case limitReached(reason: LimitReason, stats: CheckStats)

    public var isPassed: Bool {
        if case .passed = self { return true }
        return false
    }

    public var stats: CheckStats {
        switch self {
        case .passed(let s),
             .invariantViolation(_, _, let s),
             .deadlock(_, let s),
             .evaluationError(_, _, _, let s),
             .limitReached(_, let s):
            return s
        }
    }
}

/// Explicit-state Breadth-First Search (BFS) model checker.
/// BFS guarantees that any invariant violation or deadlock reports a shortest counterexample trace.
public struct ModelChecker: Sendable {
    public init() {}

    private struct Node {
        let state: State
        let parentIndex: Int?
        let actionLabel: String?
        let depth: Int
    }

    public func check(_ spec: Spec, options: CheckOptions = CheckOptions()) -> CheckResult {
        let clock = ContinuousClock()
        let start = clock.now

        func elapsedMs() -> Double {
            let d = start.duration(to: clock.now)
            return Double(d.components.seconds) * 1000.0
                + Double(d.components.attoseconds) / 1e15
        }

        let evaluator: Evaluator
        do {
            evaluator = try Evaluator(spec: spec)
        } catch let err as EvalError {
            return .evaluationError(
                error: err,
                action: nil,
                trace: [],
                stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs())
            )
        } catch {
            return .evaluationError(
                error: .invalidAssignmentTarget("\(error)"),
                action: nil,
                trace: [],
                stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs())
            )
        }

        let initialState: State
        do {
            initialState = try evaluator.evaluateInitialState(for: spec)
        } catch let err as EvalError {
            return .evaluationError(
                error: err,
                action: "<Init>",
                trace: [],
                stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs())
            )
        } catch {
            return .evaluationError(
                error: .invalidAssignmentTarget("\(error)"),
                action: "<Init>",
                trace: [],
                stats: CheckStats(distinctStates: 0, transitionsEvaluated: 0, maxDepthReached: 0, durationMs: elapsedMs())
            )
        }

        var nodes: [Node] = [
            Node(state: initialState, parentIndex: nil, actionLabel: nil, depth: 0)
        ]
        var visited: Set<State> = [initialState]
        var queueHead = 0
        var transitionsEvaluated = 0
        var maxDepthReached = 0
        var hitDepthLimit = false

        func buildTrace(endingAt index: Int) -> [TraceStep] {
            var chain: [Node] = []
            var cur: Int? = index
            while let idx = cur {
                chain.append(nodes[idx])
                cur = nodes[idx].parentIndex
            }
            chain.reverse()

            var steps: [TraceStep] = []
            for (i, node) in chain.enumerated() {
                let changes: [(name: String, old: Value?, new: Value?)]
                if i == 0 {
                    changes = []
                } else {
                    changes = node.state.changedVariables(from: chain[i - 1].state)
                }
                steps.append(TraceStep(
                    stepIndex: i,
                    action: node.actionLabel,
                    state: node.state,
                    changes: changes
                ))
            }
            return steps
        }

        // Check invariants on the initial state
        for inv in spec.invariants {
            do {
                let ok = try evaluator.evaluateInvariant(inv, state: initialState)
                if !ok {
                    return .invariantViolation(
                        invariant: inv.name,
                        trace: buildTrace(endingAt: 0),
                        stats: CheckStats(
                            distinctStates: visited.count,
                            transitionsEvaluated: 0,
                            maxDepthReached: 0,
                            durationMs: elapsedMs()
                        )
                    )
                }
            } catch let err as EvalError {
                return .evaluationError(
                    error: err,
                    action: "invariant \(inv.name)",
                    trace: buildTrace(endingAt: 0),
                    stats: CheckStats(
                        distinctStates: visited.count,
                        transitionsEvaluated: 0,
                        maxDepthReached: 0,
                        durationMs: elapsedMs()
                    )
                )
            } catch {
                return .evaluationError(
                    error: .invalidAssignmentTarget("\(error)"),
                    action: "invariant \(inv.name)",
                    trace: buildTrace(endingAt: 0),
                    stats: CheckStats(
                        distinctStates: visited.count,
                        transitionsEvaluated: 0,
                        maxDepthReached: 0,
                        durationMs: elapsedMs()
                    )
                )
            }
        }

        // BFS loop
        while queueHead < nodes.count {
            let currentIndex = queueHead
            queueHead += 1
            let current = nodes[currentIndex]

            if current.depth >= options.maxDepth {
                hitDepthLimit = true
                continue
            }

            var anyEnabled = false

            for action in spec.actions {
                let outcomes: [ActionStepResult]
                do {
                    outcomes = try evaluator.executeAction(action, from: current.state)
                } catch let err as EvalError {
                    return .evaluationError(
                        error: err,
                        action: action.name,
                        trace: buildTrace(endingAt: currentIndex),
                        stats: CheckStats(
                            distinctStates: visited.count,
                            transitionsEvaluated: transitionsEvaluated,
                            maxDepthReached: maxDepthReached,
                            durationMs: elapsedMs()
                        )
                    )
                } catch {
                    return .evaluationError(
                        error: .invalidAssignmentTarget("\(error)"),
                        action: action.name,
                        trace: buildTrace(endingAt: currentIndex),
                        stats: CheckStats(
                            distinctStates: visited.count,
                            transitionsEvaluated: transitionsEvaluated,
                            maxDepthReached: maxDepthReached,
                            durationMs: elapsedMs()
                        )
                    )
                }

                if !outcomes.isEmpty {
                    anyEnabled = true
                }

                for outcome in outcomes {
                    transitionsEvaluated += 1

                    if visited.insert(outcome.nextState).inserted {
                        let nextDepth = current.depth + 1
                        if nextDepth > maxDepthReached {
                            maxDepthReached = nextDepth
                        }
                        let newIndex = nodes.count
                        nodes.append(Node(
                            state: outcome.nextState,
                            parentIndex: currentIndex,
                            actionLabel: outcome.displayLabel,
                            depth: nextDepth
                        ))

                        // Check invariants immediately on discovery
                        for inv in spec.invariants {
                            do {
                                let ok = try evaluator.evaluateInvariant(inv, state: outcome.nextState)
                                if !ok {
                                    return .invariantViolation(
                                        invariant: inv.name,
                                        trace: buildTrace(endingAt: newIndex),
                                        stats: CheckStats(
                                            distinctStates: visited.count,
                                            transitionsEvaluated: transitionsEvaluated,
                                            maxDepthReached: maxDepthReached,
                                            durationMs: elapsedMs()
                                        )
                                    )
                                }
                            } catch let err as EvalError {
                                return .evaluationError(
                                    error: err,
                                    action: "invariant \(inv.name)",
                                    trace: buildTrace(endingAt: newIndex),
                                    stats: CheckStats(
                                        distinctStates: visited.count,
                                        transitionsEvaluated: transitionsEvaluated,
                                        maxDepthReached: maxDepthReached,
                                        durationMs: elapsedMs()
                                    )
                                )
                            } catch {
                                return .evaluationError(
                                    error: .invalidAssignmentTarget("\(error)"),
                                    action: "invariant \(inv.name)",
                                    trace: buildTrace(endingAt: newIndex),
                                    stats: CheckStats(
                                        distinctStates: visited.count,
                                        transitionsEvaluated: transitionsEvaluated,
                                        maxDepthReached: maxDepthReached,
                                        durationMs: elapsedMs()
                                    )
                                )
                            }
                        }

                        if visited.count >= options.maxStates {
                            return .limitReached(
                                reason: .maxStates(options.maxStates),
                                stats: CheckStats(
                                    distinctStates: visited.count,
                                    transitionsEvaluated: transitionsEvaluated,
                                    maxDepthReached: maxDepthReached,
                                    durationMs: elapsedMs()
                                )
                            )
                        }
                    }
                }
            }

            if options.checkDeadlock && !anyEnabled {
                return .deadlock(
                    trace: buildTrace(endingAt: currentIndex),
                    stats: CheckStats(
                        distinctStates: visited.count,
                        transitionsEvaluated: transitionsEvaluated,
                        maxDepthReached: maxDepthReached,
                        durationMs: elapsedMs()
                    )
                )
            }
        }

        let stats = CheckStats(
            distinctStates: visited.count,
            transitionsEvaluated: transitionsEvaluated,
            maxDepthReached: maxDepthReached,
            durationMs: elapsedMs()
        )

        if hitDepthLimit {
            return .limitReached(reason: .maxDepth(options.maxDepth), stats: stats)
        }

        return .passed(stats: stats)
    }
}
