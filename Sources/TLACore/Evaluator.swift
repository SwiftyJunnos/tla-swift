import Foundation

public enum EvalError: Error, Equatable, Sendable, CustomStringConvertible {
    case undefinedIdentifier(String)
    case typeMismatch(expected: String, got: Value, context: String)
    case divisionByZero
    case indexOutOfBounds(index: Int, count: Int)
    case missingField(field: String, record: Value)
    case unknownFunction(String)
    case arityMismatch(function: String, expected: Int, got: Int)
    case nonFiniteDomain(Value)
    case invalidAssignmentTarget(String)
    case recursionLimitExceeded(String)

    public var description: String {
        switch self {
        case .undefinedIdentifier(let name):
            return "Undefined identifier '\(name)'"
        case .typeMismatch(let expected, let got, let context):
            return "Type mismatch in \(context): expected \(expected), got \(got)"
        case .divisionByZero:
            return "Division by zero"
        case .indexOutOfBounds(let index, let count):
            return "Index \(index) out of bounds for sequence of length \(count)"
        case .missingField(let field, let record):
            return "Field '\(field)' not found in \(record)"
        case .unknownFunction(let name):
            return "Unknown function or method '\(name)'"
        case .arityMismatch(let fn, let expected, let got):
            return "Function '\(fn)' expected \(expected) argument(s), got \(got)"
        case .nonFiniteDomain(let value):
            return "Expected a finite set or sequence domain, got \(value)"
        case .invalidAssignmentTarget(let detail):
            return "Invalid assignment target: \(detail)"
        case .recursionLimitExceeded(let fn):
            return "Recursion limit exceeded while evaluating '\(fn)'"
        }
    }
}

public struct ActionStepResult: Equatable, Hashable, Sendable {
    public let actionName: String
    public let bindings: [(name: String, value: Value)]
    public let nextState: State

    public var displayLabel: String {
        if bindings.isEmpty {
            return actionName
        }
        let args = bindings.map { "\($0.name): \($0.value)" }.joined(separator: ", ")
        return "\(actionName)(\(args))"
    }

    public static func == (lhs: ActionStepResult, rhs: ActionStepResult) -> Bool {
        lhs.actionName == rhs.actionName
            && lhs.nextState == rhs.nextState
            && lhs.bindings.count == rhs.bindings.count
            && zip(lhs.bindings, rhs.bindings).allSatisfy { $0.name == $1.name && $0.value == $1.value }
    }

    public func hash(into hasher: inout Hasher) {
        hasher.combine(actionName)
        for b in bindings {
            hasher.combine(b.name)
            hasher.combine(b.value)
        }
        hasher.combine(nextState)
    }
}

/// Pure, deterministic evaluator for Spec IR expressions and actions.
public struct Evaluator: Sendable {
    private let constants: [String: Value]
    private let enumCases: [String: Set<String>]
    private let enumDomains: [String: Value]
    private let helpers: [String: HelperFunc]
    private let maxCallDepth = 64

    public init(spec: Spec) throws {
        var enumCasesMap: [String: Set<String>] = [:]
        var enumDomainsMap: [String: Value] = [:]
        for e in spec.enums {
            enumCasesMap[e.name] = Set(e.cases)
            enumDomainsMap[e.name] = Value.makeSet(e.cases.map { .string($0) })
        }
        self.enumCases = enumCasesMap
        self.enumDomains = enumDomainsMap

        var helperMap: [String: HelperFunc] = [:]
        for h in spec.helpers {
            helperMap[h.name] = h
        }
        self.helpers = helperMap

        // Evaluate constants in declaration order
        var constMap: [String: Value] = [:]
        var tempEvaluator = Evaluator(
            constants: [:],
            enumCases: enumCasesMap,
            enumDomains: enumDomainsMap,
            helpers: helperMap
        )
        for c in spec.constants {
            let val = try tempEvaluator.evalExpr(c.value, state: State(), locals: constMap, depth: 0)
            constMap[c.name] = val
            tempEvaluator = Evaluator(
                constants: constMap,
                enumCases: enumCasesMap,
                enumDomains: enumDomainsMap,
                helpers: helperMap
            )
        }
        self.constants = constMap
    }

    private init(
        constants: [String: Value],
        enumCases: [String: Set<String>],
        enumDomains: [String: Value],
        helpers: [String: HelperFunc]
    ) {
        self.constants = constants
        self.enumCases = enumCases
        self.enumDomains = enumDomains
        self.helpers = helpers
    }

    public func evaluateInitialState(for spec: Spec) throws -> State {
        var state = State()
        for variable in spec.variables {
            let val = try evalExpr(variable.initial, state: state, locals: [:], depth: 0)
            state[variable.name] = val
        }
        return state
    }

    public func evaluateInvariant(_ invariant: Invariant, state: State) throws -> Bool {
        let value = try evalExpr(invariant.body, state: state, locals: [:], depth: 0)
        guard case .bool(let flag) = value else {
            throw EvalError.typeMismatch(expected: "Bool", got: value, context: "invariant '\(invariant.name)'")
        }
        return flag
    }

    public func executeAction(_ action: Action, from state: State) throws -> [ActionStepResult] {
        var results: [ActionStepResult] = []
        try bindParamsAndExecute(
            action: action,
            paramIndex: 0,
            bindings: [],
            locals: [:],
            state: state,
            results: &results
        )
        return results
    }

    private func bindParamsAndExecute(
        action: Action,
        paramIndex: Int,
        bindings: [(name: String, value: Value)],
        locals: [String: Value],
        state: State,
        results: inout [ActionStepResult]
    ) throws {
        if paramIndex == action.params.count {
            let outcomes = try execStmts(action.body, state: state, locals: locals)
            for outcome in outcomes {
                results.append(ActionStepResult(
                    actionName: action.name,
                    bindings: bindings + outcome.extraBindings,
                    nextState: outcome.state
                ))
            }
            return
        }

        let param = action.params[paramIndex]
        let domainVal = try evalExpr(param.domain, state: state, locals: locals, depth: 0)
        let elements = try extractDomainElements(domainVal)
        for element in elements {
            var nextLocals = locals
            nextLocals[param.name] = element
            try bindParamsAndExecute(
                action: action,
                paramIndex: paramIndex + 1,
                bindings: bindings + [(param.name, element)],
                locals: nextLocals,
                state: state,
                results: &results
            )
        }
    }

    private struct BranchOutcome {
        var state: State
        var locals: [String: Value]
        var extraBindings: [(name: String, value: Value)]
        var returnedEarly: Bool
    }

    private func execStmts(
        _ stmts: [Stmt],
        state: State,
        locals: [String: Value]
    ) throws -> [BranchOutcome] {
        var branches = [BranchOutcome(state: state, locals: locals, extraBindings: [], returnedEarly: false)]

        for stmt in stmts {
            var nextBranches: [BranchOutcome] = []
            for branch in branches {
                if branch.returnedEarly {
                    nextBranches.append(branch)
                    continue
                }
                let produced = try execStmt(stmt, branch: branch)
                nextBranches.append(contentsOf: produced)
            }
            branches = nextBranches
            if branches.isEmpty {
                break
            }
        }
        return branches
    }

    private func execStmt(_ stmt: Stmt, branch: BranchOutcome) throws -> [BranchOutcome] {
        switch stmt {
        case .guardStmt(let condition):
            let val = try evalExpr(condition, state: branch.state, locals: branch.locals, depth: 0)
            guard case .bool(let ok) = val else {
                throw EvalError.typeMismatch(expected: "Bool", got: val, context: "guard condition")
            }
            return ok ? [branch] : []

        case .returnEarly:
            var done = branch
            done.returnedEarly = true
            return [done]

        case .localLet(let name, let expr):
            let val = try evalExpr(expr, state: branch.state, locals: branch.locals, depth: 0)
            var next = branch
            next.locals[name] = val
            return [next]

        case .assign(let target, let expr):
            let newVal = try evalExpr(expr, state: branch.state, locals: branch.locals, depth: 0)
            var next = branch
            try assignLValue(target, newValue: newVal, state: &next.state, locals: &next.locals)
            return [next]

        case .ifStmt(let condition, let thenBranch, let elseBranch):
            let val = try evalExpr(condition, state: branch.state, locals: branch.locals, depth: 0)
            guard case .bool(let flag) = val else {
                throw EvalError.typeMismatch(expected: "Bool", got: val, context: "if condition")
            }
            let chosen = flag ? thenBranch : elseBranch
            let subOutcomes = try execStmts(chosen, state: branch.state, locals: branch.locals)
            return subOutcomes.map { sub in
                BranchOutcome(
                    state: sub.state,
                    locals: branch.locals, // block scope does not leak inner lets
                    extraBindings: branch.extraBindings + sub.extraBindings,
                    returnedEarly: sub.returnedEarly
                )
            }

        case .nondetChoose(let variable, let domainExpr, let body):
            let domainVal = try evalExpr(domainExpr, state: branch.state, locals: branch.locals, depth: 0)
            let elements = try extractDomainElements(domainVal)
            var all: [BranchOutcome] = []
            for element in elements {
                var innerLocals = branch.locals
                innerLocals[variable] = element
                let subOutcomes = try execStmts(body, state: branch.state, locals: innerLocals)
                for sub in subOutcomes {
                    all.append(BranchOutcome(
                        state: sub.state,
                        locals: branch.locals,
                        extraBindings: branch.extraBindings + [(variable, element)] + sub.extraBindings,
                        returnedEarly: sub.returnedEarly
                    ))
                }
            }
            return all

        case .forEach(let variable, let iterableExpr, let body):
            let iterVal = try evalExpr(iterableExpr, state: branch.state, locals: branch.locals, depth: 0)
            let elements = try extractDomainElements(iterVal)
            var currentBranches = [branch]
            for element in elements {
                var stepped: [BranchOutcome] = []
                for current in currentBranches {
                    if current.returnedEarly {
                        stepped.append(current)
                        continue
                    }
                    var innerLocals = current.locals
                    innerLocals[variable] = element
                    let subOutcomes = try execStmts(body, state: current.state, locals: innerLocals)
                    for sub in subOutcomes {
                        stepped.append(BranchOutcome(
                            state: sub.state,
                            locals: current.locals,
                            extraBindings: current.extraBindings + sub.extraBindings,
                            returnedEarly: sub.returnedEarly
                        ))
                    }
                }
                currentBranches = stepped
                if currentBranches.isEmpty { break }
            }
            return currentBranches
        }
    }

    private func assignLValue(
        _ target: LValue,
        newValue: Value,
        state: inout State,
        locals: inout [String: Value]
    ) throws {
        let root = target.rootVariable
        let isLocal = locals[root] != nil
        let isStateVar = state[root] != nil
        guard isLocal || isStateVar else {
            throw EvalError.undefinedIdentifier(root)
        }

        let currentRoot = isLocal ? locals[root]! : state[root]!
        let updatedRoot = try updateNestedValue(
            current: currentRoot,
            lvalue: target,
            newValue: newValue,
            state: state,
            locals: locals
        )

        if isLocal {
            locals[root] = updatedRoot
        } else {
            state[root] = updatedRoot
        }
    }

    private func updateNestedValue(
        current: Value,
        lvalue: LValue,
        newValue: Value,
        state: State,
        locals: [String: Value]
    ) throws -> Value {
        switch lvalue {
        case .variable:
            return newValue

        case .member(let base, let field):
            let baseVal = try evalLValueRead(base, state: state, locals: locals)
            guard case .record(var dict) = baseVal else {
                throw EvalError.typeMismatch(expected: "Record", got: baseVal, context: "member assignment '.\(field)'")
            }
            dict[field] = newValue
            return try updateNestedValue(current: current, lvalue: base, newValue: .record(dict), state: state, locals: locals)

        case .subscriptIndex(let base, let indexExpr):
            let baseVal = try evalLValueRead(base, state: state, locals: locals)
            let idxVal = try evalExpr(indexExpr, state: state, locals: locals, depth: 0)
            let updatedBase: Value
            switch baseVal {
            case .sequence(var arr):
                guard case .int(let idx) = idxVal else {
                    throw EvalError.typeMismatch(expected: "Int", got: idxVal, context: "sequence subscript")
                }
                guard idx >= 0 && idx < arr.count else {
                    throw EvalError.indexOutOfBounds(index: idx, count: arr.count)
                }
                arr[idx] = newValue
                updatedBase = .sequence(arr)
            case .record(var dict):
                let key = try recordKey(from: idxVal)
                if case .null = newValue {
                    dict.removeValue(forKey: key)
                } else {
                    dict[key] = newValue
                }
                updatedBase = .record(dict)
            default:
                throw EvalError.typeMismatch(expected: "Sequence or Record", got: baseVal, context: "subscript assignment")
            }
            return try updateNestedValue(current: current, lvalue: base, newValue: updatedBase, state: state, locals: locals)
        }
    }

    private func evalLValueRead(_ lvalue: LValue, state: State, locals: [String: Value]) throws -> Value {
        switch lvalue {
        case .variable(let name):
            if let v = locals[name] { return v }
            if let v = state[name] { return v }
            throw EvalError.undefinedIdentifier(name)
        case .member(let base, let field):
            let baseVal = try evalLValueRead(base, state: state, locals: locals)
            guard case .record(let dict) = baseVal else {
                throw EvalError.typeMismatch(expected: "Record", got: baseVal, context: "member access '.\(field)'")
            }
            guard let fieldVal = dict[field] else {
                throw EvalError.missingField(field: field, record: baseVal)
            }
            return fieldVal
        case .subscriptIndex(let base, let indexExpr):
            let baseVal = try evalLValueRead(base, state: state, locals: locals)
            let idxVal = try evalExpr(indexExpr, state: state, locals: locals, depth: 0)
            return try applySubscript(baseVal, idxVal)
        }
    }

    public func evalExpr(
        _ expr: Expr,
        state: State,
        locals: [String: Value] = [:],
        depth: Int = 0
    ) throws -> Value {
        if depth > maxCallDepth {
            throw EvalError.recursionLimitExceeded("expression")
        }

        switch expr {
        case .literal(let v):
            return v

        case .variable(let name):
            if let v = locals[name] { return v }
            if let v = state[name] { return v }
            if let v = constants[name] { return v }
            if let domain = enumDomains[name] { return domain }
            throw EvalError.undefinedIdentifier(name)

        case .unary(let op, let inner):
            let val = try evalExpr(inner, state: state, locals: locals, depth: depth + 1)
            switch op {
            case .not:
                guard case .bool(let b) = val else {
                    throw EvalError.typeMismatch(expected: "Bool", got: val, context: "unary '!'")
                }
                return .bool(!b)
            case .negate:
                guard case .int(let n) = val else {
                    throw EvalError.typeMismatch(expected: "Int", got: val, context: "unary '-'")
                }
                return .int(-n)
            }

        case .binary(let op, let lhsExpr, let rhsExpr):
            // Short-circuit boolean operators
            if op == .and {
                let lhs = try evalExpr(lhsExpr, state: state, locals: locals, depth: depth + 1)
                guard case .bool(let b) = lhs else {
                    throw EvalError.typeMismatch(expected: "Bool", got: lhs, context: "binary '&&'")
                }
                if !b { return .bool(false) }
                let rhs = try evalExpr(rhsExpr, state: state, locals: locals, depth: depth + 1)
                guard case .bool(let r) = rhs else {
                    throw EvalError.typeMismatch(expected: "Bool", got: rhs, context: "binary '&&'")
                }
                return .bool(r)
            }
            if op == .or {
                let lhs = try evalExpr(lhsExpr, state: state, locals: locals, depth: depth + 1)
                guard case .bool(let b) = lhs else {
                    throw EvalError.typeMismatch(expected: "Bool", got: lhs, context: "binary '||'")
                }
                if b { return .bool(true) }
                let rhs = try evalExpr(rhsExpr, state: state, locals: locals, depth: depth + 1)
                guard case .bool(let r) = rhs else {
                    throw EvalError.typeMismatch(expected: "Bool", got: rhs, context: "binary '||'")
                }
                return .bool(r)
            }
            if op == .implies {
                let lhs = try evalExpr(lhsExpr, state: state, locals: locals, depth: depth + 1)
                guard case .bool(let b) = lhs else {
                    throw EvalError.typeMismatch(expected: "Bool", got: lhs, context: "binary '=>'")
                }
                if !b { return .bool(true) }
                let rhs = try evalExpr(rhsExpr, state: state, locals: locals, depth: depth + 1)
                guard case .bool(let r) = rhs else {
                    throw EvalError.typeMismatch(expected: "Bool", got: rhs, context: "binary '=>'")
                }
                return .bool(r)
            }

            let lhs = try evalExpr(lhsExpr, state: state, locals: locals, depth: depth + 1)
            let rhs = try evalExpr(rhsExpr, state: state, locals: locals, depth: depth + 1)
            return try applyBinary(op, lhs, rhs)

        case .ternary(let condExpr, let thenExpr, let elseExpr):
            let cond = try evalExpr(condExpr, state: state, locals: locals, depth: depth + 1)
            guard case .bool(let b) = cond else {
                throw EvalError.typeMismatch(expected: "Bool", got: cond, context: "ternary condition")
            }
            return try evalExpr(b ? thenExpr : elseExpr, state: state, locals: locals, depth: depth + 1)

        case .setLiteral(let exprs):
            let vals = try exprs.map { try evalExpr($0, state: state, locals: locals, depth: depth + 1) }
            return Value.makeSet(vals)

        case .seqLiteral(let exprs):
            let vals = try exprs.map { try evalExpr($0, state: state, locals: locals, depth: depth + 1) }
            return .sequence(vals)

        case .recordLiteral(let pairs):
            var dict: [String: Value] = [:]
            for (k, vExpr) in pairs {
                dict[k] = try evalExpr(vExpr, state: state, locals: locals, depth: depth + 1)
            }
            return .record(dict)

        case .memberAccess(let baseExpr, let member):
            // Check enum case access: Phase.idle or Phase.allCases
            if case .variable(let enumName) = baseExpr, let cases = enumCases[enumName] {
                if member == "allCases", let domain = enumDomains[enumName] {
                    return domain
                }
                if cases.contains(member) {
                    return .string(member)
                }
            }
            let base = try evalExpr(baseExpr, state: state, locals: locals, depth: depth + 1)
            return try applyMemberAccess(base, member)

        case .subscriptAccess(let baseExpr, let idxExpr):
            let base = try evalExpr(baseExpr, state: state, locals: locals, depth: depth + 1)
            let idx = try evalExpr(idxExpr, state: state, locals: locals, depth: depth + 1)
            return try applySubscript(base, idx)

        case .call(let name, let argExprs):
            let args = try argExprs.map { try evalExpr($0, state: state, locals: locals, depth: depth + 1) }
            return try applyFunctionCall(name: name, args: args, state: state, depth: depth + 1)

        case .methodCall(let targetExpr, let name, let argExprs):
            let target = try evalExpr(targetExpr, state: state, locals: locals, depth: depth + 1)
            let args = try argExprs.map { try evalExpr($0, state: state, locals: locals, depth: depth + 1) }
            return try applyMethodCall(target: target, name: name, args: args)

        case .quantifier(let kind, let variable, let domainExpr, let bodyExpr):
            let domainVal = try evalExpr(domainExpr, state: state, locals: locals, depth: depth + 1)
            let elements = try extractDomainElements(domainVal)
            switch kind {
            case .forall:
                for el in elements {
                    var inner = locals
                    inner[variable] = el
                    let res = try evalExpr(bodyExpr, state: state, locals: inner, depth: depth + 1)
                    guard case .bool(let ok) = res else {
                        throw EvalError.typeMismatch(expected: "Bool", got: res, context: "forall body")
                    }
                    if !ok { return .bool(false) }
                }
                return .bool(true)
            case .exists:
                for el in elements {
                    var inner = locals
                    inner[variable] = el
                    let res = try evalExpr(bodyExpr, state: state, locals: inner, depth: depth + 1)
                    guard case .bool(let ok) = res else {
                        throw EvalError.typeMismatch(expected: "Bool", got: res, context: "exists body")
                    }
                    if ok { return .bool(true) }
                }
                return .bool(false)
            }
        }
    }

    private func applyBinary(_ op: BinaryOp, _ lhs: Value, _ rhs: Value) throws -> Value {
        switch op {
        case .eq:
            return .bool(lhs == rhs)
        case .neq:
            return .bool(lhs != rhs)

        case .add:
            switch (lhs, rhs) {
            case (.int(let a), .int(let b)): return .int(a + b)
            case (.string(let a), .string(let b)): return .string(a + b)
            case (.sequence(let a), .sequence(let b)): return .sequence(a + b)
            default:
                throw EvalError.typeMismatch(expected: "Int, String, or Sequence", got: lhs, context: "binary '+'")
            }
        case .sub:
            let (a, b) = try expectInts(lhs, rhs, context: "binary '-'")
            return .int(a - b)
        case .mul:
            let (a, b) = try expectInts(lhs, rhs, context: "binary '*'")
            return .int(a * b)
        case .div:
            let (a, b) = try expectInts(lhs, rhs, context: "binary '/'")
            guard b != 0 else { throw EvalError.divisionByZero }
            return .int(a / b)
        case .mod:
            let (a, b) = try expectInts(lhs, rhs, context: "binary '%'")
            guard b != 0 else { throw EvalError.divisionByZero }
            return .int(a % b)

        case .lt:
            let (a, b) = try expectInts(lhs, rhs, context: "binary '<'")
            return .bool(a < b)
        case .lte:
            let (a, b) = try expectInts(lhs, rhs, context: "binary '<='")
            return .bool(a <= b)
        case .gt:
            let (a, b) = try expectInts(lhs, rhs, context: "binary '>'")
            return .bool(a > b)
        case .gte:
            let (a, b) = try expectInts(lhs, rhs, context: "binary '>='")
            return .bool(a >= b)

        case .in:
            let elements = try extractDomainElements(rhs)
            return .bool(elements.contains(lhs))
        case .notIn:
            let elements = try extractDomainElements(rhs)
            return .bool(!elements.contains(lhs))
        case .union:
            let a = try extractDomainElements(lhs)
            let b = try extractDomainElements(rhs)
            return Value.makeSet(a + b)
        case .intersect:
            let a = Set(try extractDomainElements(lhs))
            let b = Set(try extractDomainElements(rhs))
            return Value.makeSet(a.intersection(b))
        case .setDiff:
            let a = Set(try extractDomainElements(lhs))
            let b = Set(try extractDomainElements(rhs))
            return Value.makeSet(a.subtracting(b))

        case .rangeClosed:
            let (a, b) = try expectInts(lhs, rhs, context: "range '...'")
            guard a <= b else { return .set([]) }
            return Value.makeSet((a...b).map { .int($0) })
        case .rangeHalfOpen:
            let (a, b) = try expectInts(lhs, rhs, context: "range '..<'")
            guard a < b else { return .set([]) }
            return Value.makeSet((a..<b).map { .int($0) })

        case .and, .or, .implies:
            fatalError("Short-circuit operators handled before applyBinary")
        }
    }

    private func applyMemberAccess(_ base: Value, _ member: String) throws -> Value {
        switch (base, member) {
        case (.sequence(let xs), "count"): return .int(xs.count)
        case (.sequence(let xs), "isEmpty"): return .bool(xs.isEmpty)
        case (.sequence(let xs), "first"): return xs.first ?? .null
        case (.sequence(let xs), "last"): return xs.last ?? .null
        case (.set(let xs), "count"): return .int(xs.count)
        case (.set(let xs), "isEmpty"): return .bool(xs.isEmpty)
        case (.record(let dict), "count"): return .int(dict.count)
        case (.record(let dict), "isEmpty"): return .bool(dict.isEmpty)
        case (.record(let dict), "keys"): return Value.makeSet(dict.keys.map { .string($0) })
        case (.record(let dict), "values"): return .sequence(dict.sorted { $0.key < $1.key }.map(\.value))
        case (.record(let dict), _):
            if let v = dict[member] { return v }
            throw EvalError.missingField(field: member, record: base)
        default:
            throw EvalError.missingField(field: member, record: base)
        }
    }

    private func applySubscript(_ base: Value, _ idx: Value) throws -> Value {
        switch base {
        case .sequence(let arr):
            guard case .int(let i) = idx else {
                throw EvalError.typeMismatch(expected: "Int", got: idx, context: "sequence subscript")
            }
            guard i >= 0 && i < arr.count else {
                throw EvalError.indexOutOfBounds(index: i, count: arr.count)
            }
            return arr[i]
        case .record(let dict):
            let key = try recordKey(from: idx)
            return dict[key] ?? .null
        default:
            throw EvalError.typeMismatch(expected: "Sequence or Record", got: base, context: "subscript")
        }
    }

    private func applyFunctionCall(
        name: String,
        args: [Value],
        state: State,
        depth: Int
    ) throws -> Value {
        if let helper = helpers[name] {
            guard helper.params.count == args.count else {
                throw EvalError.arityMismatch(function: name, expected: helper.params.count, got: args.count)
            }
            var innerLocals: [String: Value] = [:]
            for (p, v) in zip(helper.params, args) {
                innerLocals[p] = v
            }
            return try evalExpr(helper.body, state: state, locals: innerLocals, depth: depth + 1)
        }

        switch name {
        case "min":
            guard args.count == 2 else { throw EvalError.arityMismatch(function: "min", expected: 2, got: args.count) }
            let (a, b) = try expectInts(args[0], args[1], context: "min")
            return .int(Swift.min(a, b))
        case "max":
            guard args.count == 2 else { throw EvalError.arityMismatch(function: "max", expected: 2, got: args.count) }
            let (a, b) = try expectInts(args[0], args[1], context: "max")
            return .int(Swift.max(a, b))
        case "abs":
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "abs", expected: 1, got: args.count) }
            guard case .int(let a) = args[0] else {
                throw EvalError.typeMismatch(expected: "Int", got: args[0], context: "abs")
            }
            return .int(Swift.abs(a))
        case "Set":
            if args.isEmpty { return .set([]) }
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "Set", expected: 1, got: args.count) }
            let els = try extractDomainElements(args[0])
            return Value.makeSet(els)
        case "sum":
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "sum", expected: 1, got: args.count) }
            let els = try extractDomainElements(args[0])
            var total = 0
            for el in els {
                guard case .int(let n) = el else {
                    throw EvalError.typeMismatch(expected: "Int", got: el, context: "sum")
                }
                total += n
            }
            return .int(total)
        default:
            throw EvalError.unknownFunction(name)
        }
    }

    private func applyMethodCall(target: Value, name: String, args: [Value]) throws -> Value {
        switch (target, name) {
        case (.set(let items), "contains"):
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "contains", expected: 1, got: args.count) }
            return .bool(items.contains(args[0]))
        case (.sequence(let items), "contains"):
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "contains", expected: 1, got: args.count) }
            return .bool(items.contains(args[0]))
        case (.set(let items), "union"):
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "union", expected: 1, got: args.count) }
            let other = try extractDomainElements(args[0])
            return Value.makeSet(items + other)
        case (.set(let items), "intersection"):
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "intersection", expected: 1, got: args.count) }
            let other = Set(try extractDomainElements(args[0]))
            return Value.makeSet(items.filter { other.contains($0) })
        case (.set(let items), "subtracting"):
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "subtracting", expected: 1, got: args.count) }
            let other = Set(try extractDomainElements(args[0]))
            return Value.makeSet(items.filter { !other.contains($0) })
        case (.set(let items), "inserting"):
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "inserting", expected: 1, got: args.count) }
            return Value.makeSet(items + [args[0]])
        case (.set(let items), "removing"):
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "removing", expected: 1, got: args.count) }
            return Value.makeSet(items.filter { $0 != args[0] })
        case (.sequence(let items), "appending"):
            guard args.count == 1 else { throw EvalError.arityMismatch(function: "appending", expected: 1, got: args.count) }
            return .sequence(items + [args[0]])
        case (.sequence(let items), "droppingFirst"):
            guard args.isEmpty else { throw EvalError.arityMismatch(function: "droppingFirst", expected: 0, got: args.count) }
            return .sequence(Array(items.dropFirst()))
        case (.sequence(let items), "droppingLast"):
            guard args.isEmpty else { throw EvalError.arityMismatch(function: "droppingLast", expected: 0, got: args.count) }
            return .sequence(Array(items.dropLast()))
        default:
            throw EvalError.unknownFunction(name)
        }
    }

    private func extractDomainElements(_ value: Value) throws -> [Value] {
        switch value {
        case .set(let items): return items
        case .sequence(let items): return items
        case .record(let dict): return dict.keys.sorted().map { .string($0) }
        default:
            throw EvalError.nonFiniteDomain(value)
        }
    }

    private func recordKey(from value: Value) throws -> String {
        switch value {
        case .string(let s): return s
        case .int(let n): return String(n)
        default:
            throw EvalError.typeMismatch(expected: "String or Int key", got: value, context: "record subscript")
        }
    }

    private func expectInts(_ a: Value, _ b: Value, context: String) throws -> (Int, Int) {
        guard case .int(let x) = a else {
            throw EvalError.typeMismatch(expected: "Int", got: a, context: context)
        }
        guard case .int(let y) = b else {
            throw EvalError.typeMismatch(expected: "Int", got: b, context: context)
        }
        return (x, y)
    }
}
