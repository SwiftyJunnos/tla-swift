import Foundation

public enum TLCError: Error, Equatable, Sendable, CustomStringConvertible {
    case undefinedIdentifier(String)
    case missingConstant(String)
    case typeMismatch(expected: String, got: TLAValue, context: String)
    case divisionByZero
    case domainError(key: TLAValue, target: TLAValue)
    case chooseUnsatisfied
    case caseNoMatch
    case assertionFailed(String)
    case arityMismatch(name: String, expected: Int, got: Int)
    case unassignedVariable(String, context: String)
    case nonFiniteSet(String)
    case recursionLimitExceeded(String)
    case invalidSpecification(String)

    public var description: String {
        switch self {
        case .undefinedIdentifier(let n): return "Undefined identifier '\(n)'"
        case .missingConstant(let n): return "CONSTANT '\(n)' is not assigned in configuration"
        case .typeMismatch(let exp, let got, let ctx): return "Type mismatch in \(ctx): expected \(exp), got \(got)"
        case .divisionByZero: return "Division or modulo by zero"
        case .domainError(let key, let target): return "Key \(key) is not in DOMAIN of \(target)"
        case .chooseUnsatisfied: return "CHOOSE found no element satisfying the predicate"
        case .caseNoMatch: return "CASE expression had no matching arm and no OTHER clause"
        case .assertionFailed(let msg): return "Assertion failed: \(msg)"
        case .arityMismatch(let n, let exp, let got): return "Operator '\(n)' expects \(exp) arg(s), got \(got)"
        case .unassignedVariable(let v, let ctx): return "State variable '\(v)' was not assigned in \(ctx)"
        case .nonFiniteSet(let s): return "Cannot enumerate infinite set '\(s)'"
        case .recursionLimitExceeded(let n): return "Recursion limit exceeded in '\(n)'"
        case .invalidSpecification(let msg): return "Invalid specification: \(msg)"
        }
    }
}

public struct TLCLabeledStep: Equatable, Hashable, Sendable {
    public let actionLabel: String
    public let nextState: TLAState

    public init(actionLabel: String, nextState: TLAState) {
        self.actionLabel = actionLabel
        self.nextState = nextState
    }
}

/// Relational evaluator and solver for full TLA+ expressions, `Init`, and `Next` actions.
public struct TLCEvaluator: Sendable {
    public let module: TLAModule
    public let config: TLCConfig
    private let definitions: [String: TLAOperatorDef]
    private let constants: [String: TLAValue]
    private let operatorOverrides: [String: String]
    private let stateVarSet: Set<String>
    private let maxDepth = 96

    public init(module: TLAModule, config: TLCConfig = TLCConfig()) throws {
        self.module = module
        self.config = config
        self.stateVarSet = Set(module.variables)

        var defs: [String: TLAOperatorDef] = [:]
        for def in module.definitions {
            defs[def.name] = def
        }
        self.definitions = defs

        var constMap: [String: TLAValue] = [:]
        var overrides: [String: String] = [:]
        for (name, assignment) in config.constants {
            switch assignment {
            case .value(let v): constMap[name] = v
            case .operatorOverride(let target): overrides[name] = target
            }
        }
        for c in module.constants {
            if constMap[c] == nil && overrides[c] == nil && defs[c] == nil {
                throw TLCError.missingConstant(c)
            }
        }
        self.constants = constMap
        self.operatorOverrides = overrides
    }

    public struct EvalContext {
        public var current: TLAState
        public var next: TLAState?
        public var locals: [String: TLAValue]
        public var localOps: [String: TLAOperatorDef]
        public var atValue: TLAValue?

        public init(
            current: TLAState = TLAState(),
            next: TLAState? = nil,
            locals: [String: TLAValue] = [:],
            localOps: [String: TLAOperatorDef] = [:],
            atValue: TLAValue? = nil
        ) {
            self.current = current
            self.next = next
            self.locals = locals
            self.localOps = localOps
            self.atValue = atValue
        }
    }

    // MARK: - Operator Lookup

    public func lookupOperator(_ name: String, localOps: [String: TLAOperatorDef]) -> TLAOperatorDef? {
        if let local = localOps[name] { return local }
        if let overrideName = operatorOverrides[name], let def = definitions[overrideName] {
            return def
        }
        return definitions[name]
    }

    // MARK: - Init Solver

    /// Enumerates all distinct initial states satisfying the `Init` predicate.
    public func solveInit(_ initExpr: TLAExpr) throws -> [TLAState] {
        let partials = try solveInitExpr(initExpr, partial: TLAState(), locals: [:], localOps: [:], depth: 0)
        var unique: [TLAState] = []
        var seen = Set<TLAState>()
        for state in partials {
            for v in module.variables {
                if state[v] == nil {
                    throw TLCError.unassignedVariable(v, context: "Init")
                }
            }
            if seen.insert(state).inserted {
                unique.append(state)
            }
        }
        return unique
    }

    private func solveInitExpr(
        _ expr: TLAExpr,
        partial: TLAState,
        locals: [String: TLAValue],
        localOps: [String: TLAOperatorDef],
        depth: Int
    ) throws -> [TLAState] {
        if depth > maxDepth { throw TLCError.recursionLimitExceeded("Init") }

        switch expr {
        case .binary(.and, let lhs, let rhs):
            let leftStates = try solveInitExpr(lhs, partial: partial, locals: locals, localOps: localOps, depth: depth + 1)
            var out: [TLAState] = []
            for st in leftStates {
                out.append(contentsOf: try solveInitExpr(rhs, partial: st, locals: locals, localOps: localOps, depth: depth + 1))
            }
            return out

        case .binary(.or, let lhs, let rhs):
            let l = try solveInitExpr(lhs, partial: partial, locals: locals, localOps: localOps, depth: depth + 1)
            let r = try solveInitExpr(rhs, partial: partial, locals: locals, localOps: localOps, depth: depth + 1)
            return l + r

        case .binary(.eq, .identifier(let v), let rhs) where stateVarSet.contains(v) && locals[v] == nil:
            let val = try evalExpr(rhs, ctx: EvalContext(current: partial, locals: locals, localOps: localOps), depth: depth + 1)
            if let existing = partial[v] {
                return tlaEquals(existing, val) ? [partial] : []
            }
            var updated = partial
            updated[v] = val
            return [updated]

        case .binary(.in, .identifier(let v), let rhs) where stateVarSet.contains(v) && locals[v] == nil:
            if let existing = partial[v] {
                let ok = try evalMembership(existing, inExpr: rhs, ctx: EvalContext(current: partial, locals: locals, localOps: localOps), depth: depth + 1)
                return ok ? [partial] : []
            }
            let domain = try evalFiniteSet(rhs, ctx: EvalContext(current: partial, locals: locals, localOps: localOps), depth: depth + 1)
            return domain.map { elem in
                var updated = partial
                updated[v] = elem
                return updated
            }

        case .quantifier(.exists, let bounds, let body):
            let envList = try expandBounds(bounds, ctx: EvalContext(current: partial, locals: locals, localOps: localOps), depth: depth + 1)
            var out: [TLAState] = []
            for env in envList {
                out.append(contentsOf: try solveInitExpr(body, partial: partial, locals: env, localOps: localOps, depth: depth + 1))
            }
            return out

        case .ifThenElse(let cond, let thenExpr, let elseExpr):
            let flag = try evalBool(cond, ctx: EvalContext(current: partial, locals: locals, localOps: localOps), depth: depth + 1, context: "IF in Init")
            return try solveInitExpr(flag ? thenExpr : elseExpr, partial: partial, locals: locals, localOps: localOps, depth: depth + 1)

        case .letIn(let defs, let body):
            var nextOps = localOps
            for d in defs { nextOps[d.name] = d }
            return try solveInitExpr(body, partial: partial, locals: locals, localOps: nextOps, depth: depth + 1)

        case .identifier(let name):
            if let def = lookupOperator(name, localOps: localOps), def.params.isEmpty {
                return try solveInitExpr(def.body, partial: partial, locals: locals, localOps: localOps, depth: depth + 1)
            }
            let ok = try evalBool(expr, ctx: EvalContext(current: partial, locals: locals, localOps: localOps), depth: depth + 1, context: "Init")
            return ok ? [partial] : []

        case .call(let name, let args):
            if let def = lookupOperator(name, localOps: localOps) {
                guard def.params.count == args.count else {
                    throw TLCError.arityMismatch(name: name, expected: def.params.count, got: args.count)
                }
                var callLocals = locals
                let ctx = EvalContext(current: partial, locals: locals, localOps: localOps)
                for (p, a) in zip(def.params, args) {
                    callLocals[p] = try evalExpr(a, ctx: ctx, depth: depth + 1)
                }
                return try solveInitExpr(def.body, partial: partial, locals: callLocals, localOps: localOps, depth: depth + 1)
            }
            let ok = try evalBool(expr, ctx: EvalContext(current: partial, locals: locals, localOps: localOps), depth: depth + 1, context: "Init")
            return ok ? [partial] : []

        default:
            let ok = try evalBool(expr, ctx: EvalContext(current: partial, locals: locals, localOps: localOps), depth: depth + 1, context: "Init")
            return ok ? [partial] : []
        }
    }

    // MARK: - Next Relation Solver

    /// Enumerates all labeled next-state transitions satisfying `actionExpr` from `current`.
    public func solveNext(
        _ actionExpr: TLAExpr,
        from current: TLAState,
        defaultLabel: String = "Next",
        initialLocals: [String: TLAValue] = [:]
    ) throws -> [TLCLabeledStep] {
        let partials = try solveActionExpr(
            actionExpr,
            current: current,
            nextPartial: TLAState(),
            locals: initialLocals,
            localOps: [:],
            label: defaultLabel,
            depth: 0
        )

        var results: [TLCLabeledStep] = []
        for (lbl, st) in partials {
            for v in module.variables {
                if st[v] == nil {
                    throw TLCError.unassignedVariable(v, context: "action '\(lbl)'")
                }
            }
            results.append(TLCLabeledStep(actionLabel: lbl, nextState: st))
        }
        return results
    }

    /// Returns `true` if `actionExpr` produces at least one transition from `current` to `target`.
    public func transitionSatisfies(_ actionExpr: TLAExpr, from current: TLAState, to target: TLAState) throws -> Bool {
        let steps = try solveNext(actionExpr, from: current)
        return steps.contains { $0.nextState == target }
    }

    private func solveActionExpr(
        _ expr: TLAExpr,
        current: TLAState,
        nextPartial: TLAState,
        locals: [String: TLAValue],
        localOps: [String: TLAOperatorDef],
        label: String,
        depth: Int
    ) throws -> [(String, TLAState)] {
        if depth > maxDepth { throw TLCError.recursionLimitExceeded(label) }

        switch expr {
        case .binary(.and, let lhs, let rhs):
            let leftSteps = try solveActionExpr(lhs, current: current, nextPartial: nextPartial, locals: locals, localOps: localOps, label: label, depth: depth + 1)
            var out: [(String, TLAState)] = []
            for (lbl, st) in leftSteps {
                out.append(contentsOf: try solveActionExpr(rhs, current: current, nextPartial: st, locals: locals, localOps: localOps, label: lbl, depth: depth + 1))
            }
            return out

        case .binary(.or, let lhs, let rhs):
            let l = try solveActionExpr(lhs, current: current, nextPartial: nextPartial, locals: locals, localOps: localOps, label: label, depth: depth + 1)
            let r = try solveActionExpr(rhs, current: current, nextPartial: nextPartial, locals: locals, localOps: localOps, label: label, depth: depth + 1)
            return l + r

        case .binary(.eq, .primedIdentifier(let v), let rhs):
            let val = try evalExpr(rhs, ctx: EvalContext(current: current, next: nextPartial, locals: locals, localOps: localOps), depth: depth + 1)
            if let existing = nextPartial[v] {
                return tlaEquals(existing, val) ? [(label, nextPartial)] : []
            }
            var updated = nextPartial
            updated[v] = val
            return [(label, updated)]

        case .binary(.in, .primedIdentifier(let v), let rhs):
            if let existing = nextPartial[v] {
                let ok = try evalMembership(existing, inExpr: rhs, ctx: EvalContext(current: current, next: nextPartial, locals: locals, localOps: localOps), depth: depth + 1)
                return ok ? [(label, nextPartial)] : []
            }
            let domain = try evalFiniteSet(rhs, ctx: EvalContext(current: current, next: nextPartial, locals: locals, localOps: localOps), depth: depth + 1)
            return domain.map { elem in
                var updated = nextPartial
                updated[v] = elem
                return (label, updated)
            }

        case .unchanged(let target):
            let varNames = try collectUnchangedVarNames(target, localOps: localOps)
            var updated = nextPartial
            for v in varNames {
                guard let oldVal = current[v] else {
                    throw TLCError.undefinedIdentifier(v)
                }
                if let existing = updated[v] {
                    if !tlaEquals(existing, oldVal) { return [] }
                } else {
                    updated[v] = oldVal
                }
            }
            return [(label, updated)]

        case .stutterAction(let action, let vars):
            let active = try solveActionExpr(action, current: current, nextPartial: nextPartial, locals: locals, localOps: localOps, label: label, depth: depth + 1)
            let stutter = try solveActionExpr(.unchanged(vars), current: current, nextPartial: nextPartial, locals: locals, localOps: localOps, label: "Stuttering", depth: depth + 1)
            return active + stutter

        case .angleAction(let action, let vars):
            let active = try solveActionExpr(action, current: current, nextPartial: nextPartial, locals: locals, localOps: localOps, label: label, depth: depth + 1)
            let varNames = try collectUnchangedVarNames(vars, localOps: localOps)
            return active.filter { _, nextSt in
                varNames.contains { v in
                    guard let oldVal = current[v], let newVal = nextSt[v] else { return true }
                    return !tlaEquals(oldVal, newVal)
                }
            }

        case .quantifier(.exists, let bounds, let body):
            let ctx = EvalContext(current: current, next: nextPartial, locals: locals, localOps: localOps)
            let envList = try expandBounds(bounds, ctx: ctx, depth: depth + 1)
            var out: [(String, TLAState)] = []
            for env in envList {
                out.append(contentsOf: try solveActionExpr(body, current: current, nextPartial: nextPartial, locals: env, localOps: localOps, label: label, depth: depth + 1))
            }
            return out

        case .ifThenElse(let cond, let thenExpr, let elseExpr):
            let ctx = EvalContext(current: current, next: nextPartial, locals: locals, localOps: localOps)
            let flag = try evalBool(cond, ctx: ctx, depth: depth + 1, context: "IF in action")
            return try solveActionExpr(flag ? thenExpr : elseExpr, current: current, nextPartial: nextPartial, locals: locals, localOps: localOps, label: label, depth: depth + 1)

        case .caseExpr(let arms, let other):
            let ctx = EvalContext(current: current, next: nextPartial, locals: locals, localOps: localOps)
            for arm in arms {
                if try evalBool(arm.condition, ctx: ctx, depth: depth + 1, context: "CASE arm") {
                    return try solveActionExpr(arm.body, current: current, nextPartial: nextPartial, locals: locals, localOps: localOps, label: label, depth: depth + 1)
                }
            }
            if let other {
                return try solveActionExpr(other, current: current, nextPartial: nextPartial, locals: locals, localOps: localOps, label: label, depth: depth + 1)
            }
            throw TLCError.caseNoMatch

        case .letIn(let defs, let body):
            var nextOps = localOps
            for d in defs { nextOps[d.name] = d }
            return try solveActionExpr(body, current: current, nextPartial: nextPartial, locals: locals, localOps: nextOps, label: label, depth: depth + 1)

        case .identifier(let name):
            if let def = lookupOperator(name, localOps: localOps), def.params.isEmpty {
                let nextLabel = (label == "Next" || label == "Spec") ? name : label
                return try solveActionExpr(def.body, current: current, nextPartial: nextPartial, locals: locals, localOps: localOps, label: nextLabel, depth: depth + 1)
            }
            let ok = try evalBool(expr, ctx: EvalContext(current: current, next: nextPartial, locals: locals, localOps: localOps), depth: depth + 1, context: "action '\(label)'")
            return ok ? [(label, nextPartial)] : []

        case .call(let name, let args):
            if let def = lookupOperator(name, localOps: localOps) {
                guard def.params.count == args.count else {
                    throw TLCError.arityMismatch(name: name, expected: def.params.count, got: args.count)
                }
                let ctx = EvalContext(current: current, next: nextPartial, locals: locals, localOps: localOps)
                var callLocals = locals
                var argStrings: [String] = []
                for (p, a) in zip(def.params, args) {
                    let v = try evalExpr(a, ctx: ctx, depth: depth + 1)
                    callLocals[p] = v
                    argStrings.append(v.description)
                }
                let callLabel = (label == "Next" || label == "Spec")
                    ? "\(name)(\(argStrings.joined(separator: ", ")))"
                    : label
                return try solveActionExpr(def.body, current: current, nextPartial: nextPartial, locals: callLocals, localOps: localOps, label: callLabel, depth: depth + 1)
            }
            let ok = try evalBool(expr, ctx: EvalContext(current: current, next: nextPartial, locals: locals, localOps: localOps), depth: depth + 1, context: "action '\(label)'")
            return ok ? [(label, nextPartial)] : []

        default:
            let ok = try evalBool(expr, ctx: EvalContext(current: current, next: nextPartial, locals: locals, localOps: localOps), depth: depth + 1, context: "action '\(label)'")
            return ok ? [(label, nextPartial)] : []
        }
    }

    public func collectUnchangedVarNames(_ expr: TLAExpr, localOps: [String: TLAOperatorDef] = [:]) throws -> [String] {
        switch expr {
        case .identifier(let name):
            if stateVarSet.contains(name) {
                return [name]
            }
            if let def = lookupOperator(name, localOps: localOps), def.params.isEmpty {
                return try collectUnchangedVarNames(def.body, localOps: localOps)
            }
            throw TLCError.undefinedIdentifier(name)
        case .tuple(let items):
            var names: [String] = []
            for item in items {
                names.append(contentsOf: try collectUnchangedVarNames(item, localOps: localOps))
            }
            return names
        default:
            throw TLCError.invalidSpecification("UNCHANGED/subscript target must be a variable or tuple of variables")
        }
    }

    // MARK: - Expression Evaluator

    public func evalBool(_ expr: TLAExpr, ctx: EvalContext, depth: Int = 0, context: String = "predicate") throws -> Bool {
        let v = try evalExpr(expr, ctx: ctx, depth: depth)
        guard case .bool(let b) = v else {
            throw TLCError.typeMismatch(expected: "BOOLEAN", got: v, context: context)
        }
        return b
    }

    public func evalExpr(_ expr: TLAExpr, ctx: EvalContext, depth: Int = 0) throws -> TLAValue {
        if depth > maxDepth {
            throw TLCError.recursionLimitExceeded("expression")
        }

        switch expr {
        case .intLit(let n):
            return .int(n)

        case .boolLit(let b):
            return .bool(b)

        case .stringLit(let s):
            return .string(s)

        case .atValue:
            guard let v = ctx.atValue else {
                throw TLCError.undefinedIdentifier("@")
            }
            return v

        case .identifier(let name):
            if let v = ctx.locals[name] { return v }
            if let v = ctx.current[name] { return v }
            if let v = constants[name] { return v }
            if let def = lookupOperator(name, localOps: ctx.localOps), def.params.isEmpty {
                return try evalExpr(def.body, ctx: ctx, depth: depth + 1)
            }
            // Built-in constants from standard modules
            if name == "EmptyBag" { return .function([]) }
            throw TLCError.undefinedIdentifier(name)

        case .primedIdentifier(let name):
            if let next = ctx.next, let v = next[name] {
                return v
            }
            throw TLCError.unassignedVariable("\(name)'", context: "expression")

        case .unary(let op, let inner):
            return try evalUnary(op, inner, ctx: ctx, depth: depth + 1)

        case .binary(let op, let lhs, let rhs):
            return try evalBinary(op, lhs, rhs, ctx: ctx, depth: depth + 1)

        case .call(let name, let args):
            return try evalCall(name, args: args, ctx: ctx, depth: depth + 1)

        case .funcApply(let fnExpr, let argExprs):
            let fnVal = try evalExpr(fnExpr, ctx: ctx, depth: depth + 1)
            let key: TLAValue
            if argExprs.count == 1 {
                key = try evalExpr(argExprs[0], ctx: ctx, depth: depth + 1)
            } else {
                let vals = try argExprs.map { try evalExpr($0, ctx: ctx, depth: depth + 1) }
                key = .tuple(vals)
            }
            guard let result = fnVal.applying(key) else {
                throw TLCError.domainError(key: key, target: fnVal)
            }
            return result

        case .fieldAccess(let baseExpr, let field):
            let base = try evalExpr(baseExpr, ctx: ctx, depth: depth + 1)
            guard let result = base.applying(.string(field)) else {
                throw TLCError.domainError(key: .string(field), target: base)
            }
            return result

        case .setEnum(let items):
            let vals = try items.map { try evalExpr($0, ctx: ctx, depth: depth + 1) }
            return TLAValue.makeSet(vals)

        case .setFilter(let pat, let domainExpr, let predExpr):
            let domain = try evalFiniteSet(domainExpr, ctx: ctx, depth: depth + 1)
            var kept: [TLAValue] = []
            for elem in domain {
                var inner = ctx
                try bindPattern(pat, value: elem, into: &inner.locals)
                if try evalBool(predExpr, ctx: inner, depth: depth + 1, context: "set filter") {
                    kept.append(elem)
                }
            }
            return TLAValue.makeSet(kept)

        case .setMap(let bodyExpr, let bounds):
            let envs = try expandBounds(bounds, ctx: ctx, depth: depth + 1)
            var results: [TLAValue] = []
            for env in envs {
                var inner = ctx
                inner.locals = env
                results.append(try evalExpr(bodyExpr, ctx: inner, depth: depth + 1))
            }
            return TLAValue.makeSet(results)

        case .tuple(let items):
            let vals = try items.map { try evalExpr($0, ctx: ctx, depth: depth + 1) }
            return .tuple(vals)

        case .funcConstruct(let bounds, let bodyExpr):
            return try evalFuncConstruct(bounds, bodyExpr: bodyExpr, ctx: ctx, depth: depth + 1)

        case .funcSet(let domExpr, let codExpr):
            let dom = try evalFiniteSet(domExpr, ctx: ctx, depth: depth + 1)
            let cod = try evalFiniteSet(codExpr, ctx: ctx, depth: depth + 1)
            return evalFuncSet(domain: dom, codomain: cod)

        case .recordLit(let fields):
            let pairs = try fields.map { (field: $0.field, val: try evalExpr($0.value, ctx: ctx, depth: depth + 1)) }
            return TLAValue.makeRecord(pairs)

        case .recordSet(let fields):
            return try evalRecordSet(fields, ctx: ctx, depth: depth + 1)

        case .except(let baseExpr, let updates):
            var currentVal = try evalExpr(baseExpr, ctx: ctx, depth: depth + 1)
            for update in updates {
                currentVal = try applyExceptUpdate(currentVal, path: update.path, valueExpr: update.value, ctx: ctx, depth: depth + 1)
            }
            return currentVal

        case .quantifier(let kind, let bounds, let bodyExpr):
            let envs = try expandBounds(bounds, ctx: ctx, depth: depth + 1)
            switch kind {
            case .forall:
                for env in envs {
                    var inner = ctx
                    inner.locals = env
                    if !(try evalBool(bodyExpr, ctx: inner, depth: depth + 1, context: "\\A body")) {
                        return .bool(false)
                    }
                }
                return .bool(true)
            case .exists:
                for env in envs {
                    var inner = ctx
                    inner.locals = env
                    if try evalBool(bodyExpr, ctx: inner, depth: depth + 1, context: "\\E body") {
                        return .bool(true)
                    }
                }
                return .bool(false)
            }

        case .choose(let pat, let domainExpr, let predExpr):
            let domain = try evalFiniteSet(domainExpr, ctx: ctx, depth: depth + 1)
            for elem in domain {
                var inner = ctx
                try bindPattern(pat, value: elem, into: &inner.locals)
                if try evalBool(predExpr, ctx: inner, depth: depth + 1, context: "CHOOSE predicate") {
                    return elem
                }
            }
            throw TLCError.chooseUnsatisfied

        case .ifThenElse(let cond, let thenExpr, let elseExpr):
            let flag = try evalBool(cond, ctx: ctx, depth: depth + 1, context: "IF condition")
            return try evalExpr(flag ? thenExpr : elseExpr, ctx: ctx, depth: depth + 1)

        case .caseExpr(let arms, let other):
            for arm in arms {
                if try evalBool(arm.condition, ctx: ctx, depth: depth + 1, context: "CASE arm") {
                    return try evalExpr(arm.body, ctx: ctx, depth: depth + 1)
                }
            }
            if let other {
                return try evalExpr(other, ctx: ctx, depth: depth + 1)
            }
            throw TLCError.caseNoMatch

        case .letIn(let defs, let body):
            var inner = ctx
            for d in defs { inner.localOps[d.name] = d }
            return try evalExpr(body, ctx: inner, depth: depth + 1)

        case .unchanged(let target):
            guard let next = ctx.next else {
                throw TLCError.invalidSpecification("UNCHANGED evaluated outside action context")
            }
            let vars = try collectUnchangedVarNames(target, localOps: ctx.localOps)
            for v in vars {
                guard let a = ctx.current[v], let b = next[v] else { return .bool(false) }
                if !tlaEquals(a, b) { return .bool(false) }
            }
            return .bool(true)

        case .lambda, .stutterAction, .angleAction, .fairness:
            throw TLCError.invalidSpecification("Temporal/higher-order expression cannot be evaluated as a state value")
        }
    }

    // MARK: - Unary & Binary Operators

    private func evalUnary(_ op: TLAUnaryOp, _ inner: TLAExpr, ctx: EvalContext, depth: Int) throws -> TLAValue {
        switch op {
        case .not:
            return .bool(!(try evalBool(inner, ctx: ctx, depth: depth, context: "~")))
        case .negate:
            let v = try evalExpr(inner, ctx: ctx, depth: depth)
            guard case .int(let n) = v else {
                throw TLCError.typeMismatch(expected: "Int", got: v, context: "unary '-'")
            }
            return .int(-n)
        case .domain:
            let v = try evalExpr(inner, ctx: ctx, depth: depth)
            guard let dom = v.domain else {
                throw TLCError.typeMismatch(expected: "Function or Tuple", got: v, context: "DOMAIN")
            }
            return dom
        case .subset:
            let elems = try evalFiniteSet(inner, ctx: ctx, depth: depth)
            // Powerset
            var power: [[TLAValue]] = [[]]
            for el in elems {
                let added = power.map { $0 + [el] }
                power.append(contentsOf: added)
            }
            return TLAValue.makeSet(power.map { TLAValue.makeSet($0) })
        case .union:
            let outer = try evalFiniteSet(inner, ctx: ctx, depth: depth)
            var all: [TLAValue] = []
            for subset in outer {
                guard case .set(let items) = subset else {
                    throw TLCError.typeMismatch(expected: "Set of Sets", got: subset, context: "UNION")
                }
                all.append(contentsOf: items)
            }
            return TLAValue.makeSet(all)
        case .enabled:
            let steps = try solveNext(inner, from: ctx.current)
            return .bool(!steps.isEmpty)
        case .prime:
            guard let next = ctx.next else {
                throw TLCError.invalidSpecification("Primed expression evaluated outside action context")
            }
            var primedCtx = ctx
            primedCtx.current = next
            primedCtx.next = nil
            return try evalExpr(inner, ctx: primedCtx, depth: depth)
        case .always, .eventually:
            throw TLCError.invalidSpecification("Temporal operator '\(op.rawValue)' must be checked as a PROPERTY")
        }
    }

    private func evalBinary(_ op: TLABinaryOp, _ lhsExpr: TLAExpr, _ rhsExpr: TLAExpr, ctx: EvalContext, depth: Int) throws -> TLAValue {
        // Short-circuit logical operators
        switch op {
        case .and:
            let l = try evalBool(lhsExpr, ctx: ctx, depth: depth, context: "/\\")
            if !l { return .bool(false) }
            return .bool(try evalBool(rhsExpr, ctx: ctx, depth: depth, context: "/\\"))
        case .or:
            let l = try evalBool(lhsExpr, ctx: ctx, depth: depth, context: "\\/")
            if l { return .bool(true) }
            return .bool(try evalBool(rhsExpr, ctx: ctx, depth: depth, context: "\\/"))
        case .implies:
            let l = try evalBool(lhsExpr, ctx: ctx, depth: depth, context: "=>")
            if !l { return .bool(true) }
            return .bool(try evalBool(rhsExpr, ctx: ctx, depth: depth, context: "=>"))
        case .equiv:
            let l = try evalBool(lhsExpr, ctx: ctx, depth: depth, context: "<=>")
            let r = try evalBool(rhsExpr, ctx: ctx, depth: depth, context: "<=>")
            return .bool(l == r)
        case .in:
            let lv = try evalExpr(lhsExpr, ctx: ctx, depth: depth)
            return .bool(try evalMembership(lv, inExpr: rhsExpr, ctx: ctx, depth: depth))
        case .notIn:
            let lv = try evalExpr(lhsExpr, ctx: ctx, depth: depth)
            return .bool(!(try evalMembership(lv, inExpr: rhsExpr, ctx: ctx, depth: depth)))
        case .leadsTo:
            throw TLCError.invalidSpecification("Temporal operator '~>' must be checked as a PROPERTY")
        default:
            break
        }

        let lhs = try evalExpr(lhsExpr, ctx: ctx, depth: depth)
        let rhs = try evalExpr(rhsExpr, ctx: ctx, depth: depth)

        switch op {
        case .eq: return .bool(tlaEquals(lhs, rhs))
        case .neq: return .bool(!tlaEquals(lhs, rhs))

        case .lt:
            let (a, b) = try expectInts(lhs, rhs, "<"); return .bool(a < b)
        case .lte:
            let (a, b) = try expectInts(lhs, rhs, "<="); return .bool(a <= b)
        case .gt:
            let (a, b) = try expectInts(lhs, rhs, ">"); return .bool(a > b)
        case .gte:
            let (a, b) = try expectInts(lhs, rhs, ">="); return .bool(a >= b)

        case .add:
            let (a, b) = try expectInts(lhs, rhs, "+"); return .int(a + b)
        case .sub:
            let (a, b) = try expectInts(lhs, rhs, "-"); return .int(a - b)
        case .mul:
            let (a, b) = try expectInts(lhs, rhs, "*"); return .int(a * b)
        case .intDiv:
            // TLA+ integer division is floor division (matches TLC!)
            let (a, b) = try expectInts(lhs, rhs, "\\div")
            guard b != 0 else { throw TLCError.divisionByZero }
            return .int(floorDiv(a, b))
        case .mod:
            // TLA+ modulo satisfies `a = b * (a \div b) + (a % b)` with `0 <= a % b < b` for b > 0
            let (a, b) = try expectInts(lhs, rhs, "%")
            guard b > 0 else { throw TLCError.divisionByZero }
            return .int(a - b * floorDiv(a, b))
        case .power:
            let (a, b) = try expectInts(lhs, rhs, "^")
            guard b >= 0 else {
                throw TLCError.typeMismatch(expected: "Non-negative exponent", got: rhs, context: "^")
            }
            var res = 1
            for _ in 0..<b { res *= a }
            return .int(res)

        case .dotDot:
            let (a, b) = try expectInts(lhs, rhs, "..")
            if a > b { return .set([]) }
            return .set((a...b).map { .int($0) })

        case .subseteq:
            let a = try expectSet(lhs, "\\subseteq")
            let b = Set(try expectSet(rhs, "\\subseteq"))
            return .bool(a.allSatisfy { b.contains($0) })

        case .union:
            let a = try expectSet(lhs, "\\cup")
            let b = try expectSet(rhs, "\\cup")
            return TLAValue.makeSet(a + b)

        case .intersect:
            let a = try expectSet(lhs, "\\cap")
            let b = Set(try expectSet(rhs, "\\cap"))
            return TLAValue.makeSet(a.filter { b.contains($0) })

        case .setDiff:
            let a = try expectSet(lhs, "\\")
            let b = Set(try expectSet(rhs, "\\"))
            return TLAValue.makeSet(a.filter { !b.contains($0) })

        case .cartesian:
            let a = try expectSet(lhs, "\\X")
            let b = try expectSet(rhs, "\\X")
            var pairs: [TLAValue] = []
            for x in a {
                for y in b {
                    pairs.append(.tuple([x, y]))
                }
            }
            return TLAValue.makeSet(pairs)

        case .concat:
            guard case .tuple(let a) = lhs else {
                throw TLCError.typeMismatch(expected: "Sequence", got: lhs, context: "\\o")
            }
            guard case .tuple(let b) = rhs else {
                throw TLCError.typeMismatch(expected: "Sequence", got: rhs, context: "\\o")
            }
            return .tuple(a + b)

        case .mapTo:
            // TLC `k :> v` produces singleton function `[k |-> v]`
            return TLAValue.makeFunction([(lhs, rhs)])

        case .merge:
            // TLC `f @@ g`: entries in `f` take precedence over entries in `g`
            guard let fEntries = lhs.asFunctionEntries(), let gEntries = rhs.asFunctionEntries() else {
                throw TLCError.typeMismatch(expected: "Function", got: lhs, context: "@@")
            }
            var dict: [TLAValue: TLAValue] = [:]
            for e in gEntries { dict[e.key] = e.value }
            for e in fEntries { dict[e.key] = e.value }
            return TLAValue.makeFunction(dict.map { ($0.key, $0.value) })

        default:
            fatalError("Unhandled operator \(op)")
        }
    }

    // MARK: - Membership (supports infinite built-in sets: Nat, Int, STRING, Seq(S), [S -> T], [a: S])

    private func evalMembership(_ elem: TLAValue, inExpr: TLAExpr, ctx: EvalContext, depth: Int) throws -> Bool {
        switch inExpr {
        case .identifier("Nat"):
            if case .int(let n) = elem { return n >= 0 }
            return false
        case .identifier("Int"):
            if case .int = elem { return true }
            return false
        case .identifier("STRING"):
            if case .string = elem { return true }
            return false
        case .call("Seq", let args) where args.count == 1:
            guard case .tuple(let items) = elem else { return false }
            for item in items {
                if !(try evalMembership(item, inExpr: args[0], ctx: ctx, depth: depth + 1)) {
                    return false
                }
            }
            return true
        case .unary(.subset, let inner):
            guard case .set(let subItems) = elem else { return false }
            for item in subItems {
                if !(try evalMembership(item, inExpr: inner, ctx: ctx, depth: depth + 1)) {
                    return false
                }
            }
            return true
        case .funcSet(let domExpr, let codExpr):
            guard let entries = elem.asFunctionEntries() else { return false }
            let domSet = try evalFiniteSet(domExpr, ctx: ctx, depth: depth + 1)
            let actualDom = TLAValue.makeSet(entries.map(\.key))
            if !tlaEquals(actualDom, TLAValue.makeSet(domSet)) { return false }
            for entry in entries {
                if !(try evalMembership(entry.value, inExpr: codExpr, ctx: ctx, depth: depth + 1)) {
                    return false
                }
            }
            return true
        case .recordSet(let fields):
            guard let entries = elem.asFunctionEntries(), entries.count == fields.count else { return false }
            for (field, domExpr) in fields {
                guard let val = elem.applying(.string(field)) else { return false }
                if !(try evalMembership(val, inExpr: domExpr, ctx: ctx, depth: depth + 1)) {
                    return false
                }
            }
            return true
        default:
            let setElems = try evalFiniteSet(inExpr, ctx: ctx, depth: depth + 1)
            return setElems.contains { tlaEquals($0, elem) }
        }
    }

    // MARK: - Operator Calls & Standard Modules (Sequences, FiniteSets, TLC, Bags)

    private func evalCall(_ name: String, args: [TLAExpr], ctx: EvalContext, depth: Int) throws -> TLAValue {
        // Check user/local operator definitions first
        if let def = lookupOperator(name, localOps: ctx.localOps) {
            guard def.params.count == args.count else {
                throw TLCError.arityMismatch(name: name, expected: def.params.count, got: args.count)
            }
            var inner = ctx
            for (p, a) in zip(def.params, args) {
                inner.locals[p] = try evalExpr(a, ctx: ctx, depth: depth + 1)
            }
            return try evalExpr(def.body, ctx: inner, depth: depth + 1)
        }

        // Higher-order standard module calls (take predicate/comparator operator as argument)
        if name == "SelectSeq" {
            guard args.count == 2 else { throw TLCError.arityMismatch(name: name, expected: 2, got: args.count) }
            let seqVal = try evalExpr(args[0], ctx: ctx, depth: depth + 1)
            guard case .tuple(let items) = seqVal else {
                throw TLCError.typeMismatch(expected: "Sequence", got: seqVal, context: "SelectSeq")
            }
            var kept: [TLAValue] = []
            for item in items {
                let ok = try applyPredicateArg(args[1], to: [item], ctx: ctx, depth: depth + 1)
                if ok { kept.append(item) }
            }
            return .tuple(kept)
        }

        if name == "SortSeq" {
            guard args.count == 2 else { throw TLCError.arityMismatch(name: name, expected: 2, got: args.count) }
            let seqVal = try evalExpr(args[0], ctx: ctx, depth: depth + 1)
            guard case .tuple(var items) = seqVal else {
                throw TLCError.typeMismatch(expected: "Sequence", got: seqVal, context: "SortSeq")
            }
            // Insertion sort with TLA+ comparator (safe throwing sort)
            for i in 1..<items.count {
                let key = items[i]
                var j = i - 1
                while j >= 0, try applyPredicateArg(args[1], to: [key, items[j]], ctx: ctx, depth: depth + 1) {
                    items[j + 1] = items[j]
                    j -= 1
                }
                items[j + 1] = key
            }
            return .tuple(items)
        }

        let vals = try args.map { try evalExpr($0, ctx: ctx, depth: depth + 1) }

        switch name {
        // FiniteSets
        case "Cardinality":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            let s = try expectSet(vals[0], "Cardinality")
            return .int(s.count)
        case "IsFiniteSet":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            _ = try expectSet(vals[0], "IsFiniteSet")
            return .bool(true)

        // Sequences
        case "Len":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            guard case .tuple(let xs) = vals[0] else {
                throw TLCError.typeMismatch(expected: "Sequence", got: vals[0], context: "Len")
            }
            return .int(xs.count)
        case "Head":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            guard case .tuple(let xs) = vals[0], let first = xs.first else {
                throw TLCError.domainError(key: .int(1), target: vals[0])
            }
            return first
        case "Tail":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            guard case .tuple(let xs) = vals[0], !xs.isEmpty else {
                throw TLCError.domainError(key: .int(1), target: vals[0])
            }
            return .tuple(Array(xs.dropFirst()))
        case "Append":
            guard vals.count == 2 else { throw TLCError.arityMismatch(name: name, expected: 2, got: vals.count) }
            guard case .tuple(let xs) = vals[0] else {
                throw TLCError.typeMismatch(expected: "Sequence", got: vals[0], context: "Append")
            }
            return .tuple(xs + [vals[1]])
        case "SubSeq":
            guard vals.count == 3 else { throw TLCError.arityMismatch(name: name, expected: 3, got: vals.count) }
            guard case .tuple(let xs) = vals[0] else {
                throw TLCError.typeMismatch(expected: "Sequence", got: vals[0], context: "SubSeq")
            }
            let (m, n) = try expectInts(vals[1], vals[2], "SubSeq")
            if m > n { return .tuple([]) }
            guard m >= 1 && n <= xs.count else {
                throw TLCError.domainError(key: .int(m < 1 ? m : n), target: vals[0])
            }
            return .tuple(Array(xs[(m - 1)..<n]))

        // TLC Module
        case "Print":
            guard vals.count == 2 else { throw TLCError.arityMismatch(name: name, expected: 2, got: vals.count) }
            return vals[1]
        case "PrintT":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            return .bool(true)
        case "Assert":
            guard vals.count == 2 else { throw TLCError.arityMismatch(name: name, expected: 2, got: vals.count) }
            guard case .bool(let ok) = vals[0] else {
                throw TLCError.typeMismatch(expected: "BOOLEAN", got: vals[0], context: "Assert")
            }
            if !ok { throw TLCError.assertionFailed(vals[1].description) }
            return .bool(true)
        case "ToString":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            return .string(vals[0].description)
        case "Permutations":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            let s = try expectSet(vals[0], "Permutations")
            return evalPermutations(s)

        // Bags Module
        case "IsABag":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            guard let entries = vals[0].asFunctionEntries() else { return .bool(false) }
            let ok = entries.allSatisfy {
                if case .int(let n) = $0.value { return n > 0 }
                return false
            }
            return .bool(ok)
        case "BagToSet":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            guard let dom = vals[0].domain else {
                throw TLCError.typeMismatch(expected: "Bag", got: vals[0], context: "BagToSet")
            }
            return dom
        case "SetToBag":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            let s = try expectSet(vals[0], "SetToBag")
            return TLAValue.makeFunction(s.map { ($0, .int(1)) })
        case "BagIn":
            guard vals.count == 2 else { throw TLCError.arityMismatch(name: name, expected: 2, got: vals.count) }
            return .bool(vals[1].applying(vals[0]) != nil)
        case "CopiesIn":
            guard vals.count == 2 else { throw TLCError.arityMismatch(name: name, expected: 2, got: vals.count) }
            if let count = vals[1].applying(vals[0]) { return count }
            return .int(0)
        case "BagCardinality":
            guard vals.count == 1 else { throw TLCError.arityMismatch(name: name, expected: 1, got: vals.count) }
            guard let entries = vals[0].asFunctionEntries() else {
                throw TLCError.typeMismatch(expected: "Bag", got: vals[0], context: "BagCardinality")
            }
            var total = 0
            for e in entries {
                guard case .int(let c) = e.value else {
                    throw TLCError.typeMismatch(expected: "Int", got: e.value, context: "BagCardinality")
                }
                total += c
            }
            return .int(total)
        case "BagAdd":
            guard vals.count == 2 else { throw TLCError.arityMismatch(name: name, expected: 2, got: vals.count) }
            guard let e1 = vals[0].asFunctionEntries(), let e2 = vals[1].asFunctionEntries() else {
                throw TLCError.typeMismatch(expected: "Bag", got: vals[0], context: "BagAdd")
            }
            var counts: [TLAValue: Int] = [:]
            for e in e1 { if case .int(let c) = e.value { counts[e.key, default: 0] += c } }
            for e in e2 { if case .int(let c) = e.value { counts[e.key, default: 0] += c } }
            return TLAValue.makeFunction(counts.filter { $0.value > 0 }.map { ($0.key, .int($0.value)) })
        case "BagSub":
            guard vals.count == 2 else { throw TLCError.arityMismatch(name: name, expected: 2, got: vals.count) }
            guard let e1 = vals[0].asFunctionEntries(), let e2 = vals[1].asFunctionEntries() else {
                throw TLCError.typeMismatch(expected: "Bag", got: vals[0], context: "BagSub")
            }
            var counts: [TLAValue: Int] = [:]
            for e in e1 { if case .int(let c) = e.value { counts[e.key, default: 0] += c } }
            for e in e2 { if case .int(let c) = e.value { counts[e.key, default: 0] -= c } }
            return TLAValue.makeFunction(counts.filter { $0.value > 0 }.map { ($0.key, .int($0.value)) })

        default:
            throw TLCError.undefinedIdentifier(name)
        }
    }

    private func applyPredicateArg(_ predExpr: TLAExpr, to values: [TLAValue], ctx: EvalContext, depth: Int) throws -> Bool {
        switch predExpr {
        case .lambda(let params, let body):
            guard params.count == values.count else {
                throw TLCError.arityMismatch(name: "LAMBDA", expected: params.count, got: values.count)
            }
            var inner = ctx
            for (p, v) in zip(params, values) { inner.locals[p] = v }
            return try evalBool(body, ctx: inner, depth: depth + 1)
        case .identifier(let opName):
            guard let def = lookupOperator(opName, localOps: ctx.localOps) else {
                throw TLCError.undefinedIdentifier(opName)
            }
            guard def.params.count == values.count else {
                throw TLCError.arityMismatch(name: opName, expected: def.params.count, got: values.count)
            }
            var inner = ctx
            for (p, v) in zip(def.params, values) { inner.locals[p] = v }
            return try evalBool(def.body, ctx: inner, depth: depth + 1)
        default:
            throw TLCError.invalidSpecification("Expected operator or LAMBDA as higher-order argument")
        }
    }

    // MARK: - Helpers (Bounds, Functions, EXCEPT, Permutations)

    private func evalFiniteSet(_ expr: TLAExpr, ctx: EvalContext, depth: Int) throws -> [TLAValue] {
        if case .identifier(let name) = expr, (name == "Nat" || name == "Int" || name == "STRING") {
            throw TLCError.nonFiniteSet(name)
        }
        let val = try evalExpr(expr, ctx: ctx, depth: depth)
        return try expectSet(val, "finite set")
    }

    private func bindPattern(_ pattern: TLABoundPattern, value: TLAValue, into locals: inout [String: TLAValue]) throws {
        switch pattern {
        case .single(let name):
            locals[name] = value
        case .tuple(let names):
            guard case .tuple(let items) = value, items.count == names.count else {
                throw TLCError.typeMismatch(expected: "Tuple of length \(names.count)", got: value, context: "tuple destructuring")
            }
            for (n, v) in zip(names, items) {
                locals[n] = v
            }
        }
    }

    private func expandBounds(_ bounds: [TLABound], ctx: EvalContext, depth: Int) throws -> [[String: TLAValue]] {
        var envs: [[String: TLAValue]] = [ctx.locals]
        for bound in bounds {
            for pat in bound.patterns {
                var nextEnvs: [[String: TLAValue]] = []
                for env in envs {
                    var innerCtx = ctx
                    innerCtx.locals = env
                    let domain = try evalFiniteSet(bound.domain, ctx: innerCtx, depth: depth + 1)
                    for elem in domain {
                        var extended = env
                        try bindPattern(pat, value: elem, into: &extended)
                        nextEnvs.append(extended)
                    }
                }
                envs = nextEnvs
            }
        }
        return envs
    }

    private func evalFuncConstruct(_ bounds: [TLABound], bodyExpr: TLAExpr, ctx: EvalContext, depth: Int) throws -> TLAValue {
        // Count total bound variables to know if domain keys are scalars or tuples
        let totalPatterns = bounds.reduce(0) { $0 + $1.patterns.count }
        var pairs: [(TLAValue, TLAValue)] = []

        func recurse(boundIdx: Int, patIdx: Int, keys: [TLAValue], env: [String: TLAValue]) throws {
            if boundIdx == bounds.count {
                let keyVal: TLAValue = totalPatterns == 1 ? keys[0] : .tuple(keys)
                var innerCtx = ctx
                innerCtx.locals = env
                let val = try evalExpr(bodyExpr, ctx: innerCtx, depth: depth + 1)
                pairs.append((keyVal, val))
                return
            }
            let bound = bounds[boundIdx]
            let pat = bound.patterns[patIdx]
            var innerCtx = ctx
            innerCtx.locals = env
            let domain = try evalFiniteSet(bound.domain, ctx: innerCtx, depth: depth + 1)
            let nextPat = patIdx + 1 < bound.patterns.count ? patIdx + 1 : 0
            let nextBound = nextPat == 0 ? boundIdx + 1 : boundIdx

            for elem in domain {
                var extended = env
                try bindPattern(pat, value: elem, into: &extended)
                try recurse(boundIdx: nextBound, patIdx: nextPat, keys: keys + [elem], env: extended)
            }
        }

        try recurse(boundIdx: 0, patIdx: 0, keys: [], env: ctx.locals)
        return TLAValue.makeFunction(pairs)
    }

    private func evalFuncSet(domain: [TLAValue], codomain: [TLAValue]) -> TLAValue {
        if domain.isEmpty {
            return .set([.function([])])
        }
        var partial: [[(TLAValue, TLAValue)]] = [[]]
        for k in domain {
            var next: [[(TLAValue, TLAValue)]] = []
            for p in partial {
                for v in codomain {
                    next.append(p + [(k, v)])
                }
            }
            partial = next
        }
        return TLAValue.makeSet(partial.map { TLAValue.makeFunction($0) })
    }

    private func evalRecordSet(_ fields: [(field: String, domain: TLAExpr)], ctx: EvalContext, depth: Int) throws -> TLAValue {
        var partial: [[(String, TLAValue)]] = [[]]
        for (field, domExpr) in fields {
            let dom = try evalFiniteSet(domExpr, ctx: ctx, depth: depth + 1)
            var next: [[(String, TLAValue)]] = []
            for p in partial {
                for v in dom {
                    next.append(p + [(field, v)])
                }
            }
            partial = next
        }
        return TLAValue.makeSet(partial.map { TLAValue.makeRecord($0) })
    }

    private func applyExceptUpdate(
        _ target: TLAValue,
        path: [TLAExceptPathSegment],
        valueExpr: TLAExpr,
        ctx: EvalContext,
        depth: Int
    ) throws -> TLAValue {
        guard let first = path.first else {
            var inner = ctx
            inner.atValue = target
            return try evalExpr(valueExpr, ctx: inner, depth: depth + 1)
        }

        let key: TLAValue
        switch first {
        case .field(let f):
            key = .string(f)
        case .index(let exprs):
            if exprs.count == 1 {
                key = try evalExpr(exprs[0], ctx: ctx, depth: depth + 1)
            } else {
                key = .tuple(try exprs.map { try evalExpr($0, ctx: ctx, depth: depth + 1) })
            }
        }

        // TLC semantics: EXCEPT on key outside DOMAIN leaves function unchanged!
        guard let oldSub = target.applying(key) else {
            return target
        }

        let newSub = try applyExceptUpdate(oldSub, path: Array(path.dropFirst()), valueExpr: valueExpr, ctx: ctx, depth: depth + 1)
        guard let updated = target.updating(key: key, to: newSub) else {
            return target
        }
        return updated
    }

    private func evalPermutations(_ elements: [TLAValue]) -> TLAValue {
        var perms: [[TLAValue]] = []
        var arr = elements
        func heap(_ n: Int) {
            if n <= 1 {
                perms.append(arr)
                return
            }
            for i in 0..<n {
                heap(n - 1)
                if n % 2 == 0 {
                    arr.swapAt(i, n - 1)
                } else {
                    arr.swapAt(0, n - 1)
                }
            }
        }
        heap(arr.count)
        let funcs = perms.map { perm in
            TLAValue.makeFunction(zip(elements, perm).map { ($0, $1) })
        }
        return TLAValue.makeSet(funcs)
    }

    // MARK: - Canonical TLA+ Equality & Helpers

    public func tlaEquals(_ a: TLAValue, _ b: TLAValue) -> Bool {
        if a == b { return true }
        // In TLA+, a tuple `<<v1, v2>>` equals the function `[1 :> v1 @@ 2 :> v2]`
        switch (a, b) {
        case (.tuple(let xs), .function(let entries)), (.function(let entries), .tuple(let xs)):
            guard xs.count == entries.count else { return false }
            for (idx, val) in xs.enumerated() {
                if entries[idx].key != .int(idx + 1) || !tlaEquals(entries[idx].value, val) {
                    return false
                }
            }
            return true
        default:
            return false
        }
    }

    private func expectInts(_ a: TLAValue, _ b: TLAValue, _ context: String) throws -> (Int, Int) {
        guard case .int(let x) = a else {
            throw TLCError.typeMismatch(expected: "Int", got: a, context: context)
        }
        guard case .int(let y) = b else {
            throw TLCError.typeMismatch(expected: "Int", got: b, context: context)
        }
        return (x, y)
    }

    private func expectSet(_ a: TLAValue, _ context: String) throws -> [TLAValue] {
        guard case .set(let items) = a else {
            throw TLCError.typeMismatch(expected: "Set", got: a, context: context)
        }
        return items
    }

    private func floorDiv(_ a: Int, _ b: Int) -> Int {
        let q = a / b
        let r = a % b
        if r != 0 && ((r < 0) != (b < 0)) {
            return q - 1
        }
        return q
    }
}
