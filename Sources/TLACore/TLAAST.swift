import Foundation

/// Complete TLA+ AST produced by `TLASANY` and executed by `TLCEngine`.

public enum TLAUnaryOp: String, Equatable, Hashable, Sendable {
    case not = "~"
    case negate = "-"
    case domain = "DOMAIN"
    case subset = "SUBSET"
    case union = "UNION"
    case enabled = "ENABLED"
    case always = "[]"
    case eventually = "<>"
    case prime = "'"
}

public enum TLABinaryOp: String, Equatable, Hashable, Sendable {
    // Logical
    case and = "/\\"
    case or = "\\/"
    case implies = "=>"
    case equiv = "<=>"

    // Comparison
    case eq = "="
    case neq = "/="
    case lt = "<"
    case lte = "<="
    case gt = ">"
    case gte = ">="

    // Set
    case `in` = "\\in"
    case notIn = "\\notin"
    case subseteq = "\\subseteq"
    case union = "\\cup"
    case intersect = "\\cap"
    case setDiff = "\\"
    case dotDot = ".."
    case cartesian = "\\X"

    // Arithmetic
    case add = "+"
    case sub = "-"
    case mul = "*"
    case intDiv = "\\div"
    case mod = "%"
    case power = "^"

    // Sequence & TLC function operators
    case concat = "\\o"
    case mapTo = ":>"
    case merge = "@@"

    // Temporal
    case leadsTo = "~>"
}

public enum TLAQuantifierKind: String, Equatable, Hashable, Sendable {
    case forall = "\\A"
    case exists = "\\E"
}

public enum TLAFairnessKind: String, Equatable, Hashable, Sendable {
    case weak = "WF"
    case strong = "SF"
}

public enum TLABoundPattern: Equatable, Hashable, Sendable {
    case single(String)
    case tuple([String])
}

public struct TLABound: Equatable, Hashable, Sendable {
    public let patterns: [TLABoundPattern]
    public let domain: TLAExpr

    public init(patterns: [TLABoundPattern], domain: TLAExpr) {
        self.patterns = patterns
        self.domain = domain
    }
}

public enum TLAExceptPathSegment: Equatable, Hashable, Sendable {
    case index([TLAExpr])
    case field(String)
}

public struct TLAExceptUpdate: Equatable, Hashable, Sendable {
    public let path: [TLAExceptPathSegment]
    public let value: TLAExpr

    public init(path: [TLAExceptPathSegment], value: TLAExpr) {
        self.path = path
        self.value = value
    }
}

public struct TLACaseArm: Equatable, Hashable, Sendable {
    public let condition: TLAExpr
    public let body: TLAExpr

    public init(condition: TLAExpr, body: TLAExpr) {
        self.condition = condition
        self.body = body
    }
}

public struct TLAOperatorDef: Equatable, Hashable, Sendable {
    public let name: String
    public let params: [String]
    public let body: TLAExpr
    public let isLocal: Bool
    public let location: SourceLocation?

    public init(
        name: String,
        params: [String] = [],
        body: TLAExpr,
        isLocal: Bool = false,
        location: SourceLocation? = nil
    ) {
        self.name = name
        self.params = params
        self.body = body
        self.isLocal = isLocal
        self.location = location
    }
}

public indirect enum TLAExpr: Equatable, Hashable, Sendable {
    case intLit(Int)
    case boolLit(Bool)
    case stringLit(String)
    case identifier(String)
    case primedIdentifier(String)
    /// `@` inside an `EXCEPT` value expression.
    case atValue

    case unary(TLAUnaryOp, TLAExpr)
    case binary(TLABinaryOp, TLAExpr, TLAExpr)

    /// Operator / function call `Op(a, b)`.
    case call(String, [TLAExpr])
    /// Function application `f[x]` or `f[x, y]`.
    case funcApply(TLAExpr, [TLAExpr])
    /// Record field access `r.field`.
    case fieldAccess(TLAExpr, String)

    /// `{e1, e2, ...}`
    case setEnum([TLAExpr])
    /// `{x \in S : P}`
    case setFilter(TLABoundPattern, TLAExpr, TLAExpr)
    /// `{e : x \in S, y \in T}`
    case setMap(TLAExpr, [TLABound])
    /// `<<e1, e2, ...>>`
    case tuple([TLAExpr])

    /// `[x \in S, y \in T |-> e]`
    case funcConstruct([TLABound], TLAExpr)
    /// `[S -> T]`
    case funcSet(TLAExpr, TLAExpr)
    /// `[a |-> e1, b |-> e2]`
    case recordLit([(field: String, value: TLAExpr)])
    /// `[a : S1, b : S2]`
    case recordSet([(field: String, domain: TLAExpr)])
    /// `[f EXCEPT ![a] = e1, !.b = @ + 1]`
    case except(TLAExpr, [TLAExceptUpdate])

    /// `\A x \in S : P` or `\E x \in S : P`
    case quantifier(TLAQuantifierKind, [TLABound], TLAExpr)
    /// `CHOOSE x \in S : P`
    case choose(TLABoundPattern, TLAExpr, TLAExpr)

    /// `IF c THEN t ELSE e`
    case ifThenElse(TLAExpr, TLAExpr, TLAExpr)
    /// `CASE c1 -> e1 [] c2 -> e2 [] OTHER -> e3`
    case caseExpr([TLACaseArm], other: TLAExpr?)
    /// `LET def1 ... IN body`
    case letIn([TLAOperatorDef], TLAExpr)
    /// `LAMBDA x, y : e`
    case lambda([String], TLAExpr)

    /// `UNCHANGED e` (variable or tuple of variables)
    case unchanged(TLAExpr)
    /// `[A]_v` (stuttering allowed: `A \/ UNCHANGED v`)
    case stutterAction(action: TLAExpr, vars: TLAExpr)
    /// `<<A>>_v` (non-stuttering step: `A /\ (v' /= v)`)
    case angleAction(action: TLAExpr, vars: TLAExpr)
    /// `WF_v(A)` or `SF_v(A)`
    case fairness(TLAFairnessKind, vars: TLAExpr, action: TLAExpr)

    public static func == (lhs: TLAExpr, rhs: TLAExpr) -> Bool {
        switch (lhs, rhs) {
        case (.intLit(let a), .intLit(let b)): return a == b
        case (.boolLit(let a), .boolLit(let b)): return a == b
        case (.stringLit(let a), .stringLit(let b)): return a == b
        case (.identifier(let a), .identifier(let b)): return a == b
        case (.primedIdentifier(let a), .primedIdentifier(let b)): return a == b
        case (.atValue, .atValue): return true
        case (.unary(let oa, let ea), .unary(let ob, let eb)): return oa == ob && ea == eb
        case (.binary(let oa, let la, let ra), .binary(let ob, let lb, let rb)):
            return oa == ob && la == lb && ra == rb
        case (.call(let na, let aa), .call(let nb, let ab)): return na == nb && aa == ab
        case (.funcApply(let fa, let aa), .funcApply(let fb, let ab)): return fa == fb && aa == ab
        case (.fieldAccess(let ea, let fa), .fieldAccess(let eb, let fb)): return ea == eb && fa == fb
        case (.setEnum(let a), .setEnum(let b)): return a == b
        case (.setFilter(let pa, let da, let ba), .setFilter(let pb, let db, let bb)):
            return pa == pb && da == db && ba == bb
        case (.setMap(let ea, let ba), .setMap(let eb, let bb)): return ea == eb && ba == bb
        case (.tuple(let a), .tuple(let b)): return a == b
        case (.funcConstruct(let ba, let ea), .funcConstruct(let bb, let eb)): return ba == bb && ea == eb
        case (.funcSet(let da, let ca), .funcSet(let db, let cb)): return da == db && ca == cb
        case (.recordLit(let a), .recordLit(let b)):
            guard a.count == b.count else { return false }
            return zip(a, b).allSatisfy { $0.field == $1.field && $0.value == $1.value }
        case (.recordSet(let a), .recordSet(let b)):
            guard a.count == b.count else { return false }
            return zip(a, b).allSatisfy { $0.field == $1.field && $0.domain == $1.domain }
        case (.except(let fa, let ua), .except(let fb, let ub)): return fa == fb && ua == ub
        case (.quantifier(let ka, let ba, let ea), .quantifier(let kb, let bb, let eb)):
            return ka == kb && ba == bb && ea == eb
        case (.choose(let pa, let da, let ba), .choose(let pb, let db, let bb)):
            return pa == pb && da == db && ba == bb
        case (.ifThenElse(let ca, let ta, let ea), .ifThenElse(let cb, let tb, let eb)):
            return ca == cb && ta == tb && ea == eb
        case (.caseExpr(let aa, let oa), .caseExpr(let ab, let ob)): return aa == ab && oa == ob
        case (.letIn(let da, let ba), .letIn(let db, let bb)): return da == db && ba == bb
        case (.lambda(let pa, let ba), .lambda(let pb, let bb)): return pa == pb && ba == bb
        case (.unchanged(let a), .unchanged(let b)): return a == b
        case (.stutterAction(let aa, let va), .stutterAction(let ab, let vb)): return aa == ab && va == vb
        case (.angleAction(let aa, let va), .angleAction(let ab, let vb)): return aa == ab && va == vb
        case (.fairness(let ka, let va, let aa), .fairness(let kb, let vb, let ab)):
            return ka == kb && va == vb && aa == ab
        default:
            return false
        }
    }

    public func hash(into hasher: inout Hasher) {
        switch self {
        case .intLit(let v): hasher.combine(0); hasher.combine(v)
        case .boolLit(let v): hasher.combine(1); hasher.combine(v)
        case .stringLit(let v): hasher.combine(2); hasher.combine(v)
        case .identifier(let v): hasher.combine(3); hasher.combine(v)
        case .primedIdentifier(let v): hasher.combine(4); hasher.combine(v)
        case .atValue: hasher.combine(5)
        case .unary(let o, let e): hasher.combine(6); hasher.combine(o); hasher.combine(e)
        case .binary(let o, let l, let r): hasher.combine(7); hasher.combine(o); hasher.combine(l); hasher.combine(r)
        case .call(let n, let a): hasher.combine(8); hasher.combine(n); hasher.combine(a)
        case .funcApply(let f, let a): hasher.combine(9); hasher.combine(f); hasher.combine(a)
        case .fieldAccess(let e, let f): hasher.combine(10); hasher.combine(e); hasher.combine(f)
        case .setEnum(let xs): hasher.combine(11); hasher.combine(xs)
        case .setFilter(let p, let d, let b): hasher.combine(12); hasher.combine(p); hasher.combine(d); hasher.combine(b)
        case .setMap(let e, let b): hasher.combine(13); hasher.combine(e); hasher.combine(b)
        case .tuple(let xs): hasher.combine(14); hasher.combine(xs)
        case .funcConstruct(let b, let e): hasher.combine(15); hasher.combine(b); hasher.combine(e)
        case .funcSet(let d, let c): hasher.combine(16); hasher.combine(d); hasher.combine(c)
        case .recordLit(let ps):
            hasher.combine(17)
            for p in ps { hasher.combine(p.field); hasher.combine(p.value) }
        case .recordSet(let ps):
            hasher.combine(18)
            for p in ps { hasher.combine(p.field); hasher.combine(p.domain) }
        case .except(let f, let u): hasher.combine(19); hasher.combine(f); hasher.combine(u)
        case .quantifier(let k, let b, let e): hasher.combine(20); hasher.combine(k); hasher.combine(b); hasher.combine(e)
        case .choose(let p, let d, let b): hasher.combine(21); hasher.combine(p); hasher.combine(d); hasher.combine(b)
        case .ifThenElse(let c, let t, let e): hasher.combine(22); hasher.combine(c); hasher.combine(t); hasher.combine(e)
        case .caseExpr(let a, let o): hasher.combine(23); hasher.combine(a); hasher.combine(o)
        case .letIn(let d, let b): hasher.combine(24); hasher.combine(d); hasher.combine(b)
        case .lambda(let p, let b): hasher.combine(25); hasher.combine(p); hasher.combine(b)
        case .unchanged(let e): hasher.combine(26); hasher.combine(e)
        case .stutterAction(let a, let v): hasher.combine(27); hasher.combine(a); hasher.combine(v)
        case .angleAction(let a, let v): hasher.combine(28); hasher.combine(a); hasher.combine(v)
        case .fairness(let k, let v, let a): hasher.combine(29); hasher.combine(k); hasher.combine(v); hasher.combine(a)
        }
    }
}

public struct TLAModule: Equatable, Hashable, Sendable {
    public let name: String
    public let extends: [String]
    public let constants: [String]
    public let variables: [String]
    public let definitions: [TLAOperatorDef]
    public let assumptions: [TLAExpr]

    public init(
        name: String,
        extends: [String] = [],
        constants: [String] = [],
        variables: [String] = [],
        definitions: [TLAOperatorDef] = [],
        assumptions: [TLAExpr] = []
    ) {
        self.name = name
        self.extends = extends
        self.constants = constants
        self.variables = variables
        self.definitions = definitions
        self.assumptions = assumptions
    }

    public func definition(named name: String) -> TLAOperatorDef? {
        definitions.first { $0.name == name }
    }
}

/// Parsed TLC `.cfg` configuration file.
public struct TLCConfig: Equatable, Sendable {
    public enum ConstantAssignment: Equatable, Sendable {
        case value(TLAValue)
        case operatorOverride(String)
    }

    public var specification: String?
    public var initName: String?
    public var nextName: String?
    public var invariants: [String]
    public var properties: [String]
    public var constants: [String: ConstantAssignment]
    public var constraints: [String]
    public var actionConstraints: [String]
    public var checkDeadlock: Bool?

    public init(
        specification: String? = nil,
        initName: String? = nil,
        nextName: String? = nil,
        invariants: [String] = [],
        properties: [String] = [],
        constants: [String: ConstantAssignment] = [:],
        constraints: [String] = [],
        actionConstraints: [String] = [],
        checkDeadlock: Bool? = nil
    ) {
        self.specification = specification
        self.initName = initName
        self.nextName = nextName
        self.invariants = invariants
        self.properties = properties
        self.constants = constants
        self.constraints = constraints
        self.actionConstraints = actionConstraints
        self.checkDeadlock = checkDeadlock
    }
}
