import Foundation

public enum UnaryOp: String, Equatable, Hashable, Sendable {
    case not = "!"
    case negate = "-"
}

public enum BinaryOp: String, Equatable, Hashable, Sendable {
    case add = "+"
    case sub = "-"
    case mul = "*"
    case div = "/"
    case mod = "%"

    case eq = "=="
    case neq = "!="
    case lt = "<"
    case lte = "<="
    case gt = ">"
    case gte = ">="

    case and = "&&"
    case or = "||"
    case implies = "=>"

    case `in` = "in"
    case notIn = "notIn"
    case union = "union"
    case intersect = "intersect"
    case setDiff = "setDiff"
    case rangeClosed = "..."
    case rangeHalfOpen = "..<"
}

public enum QuantifierKind: String, Equatable, Hashable, Sendable {
    case forall
    case exists
}

public indirect enum Expr: Equatable, Hashable, Sendable {
    case literal(Value)
    case variable(String)
    case unary(UnaryOp, Expr)
    case binary(BinaryOp, Expr, Expr)
    case ternary(condition: Expr, thenExpr: Expr, elseExpr: Expr)
    case setLiteral([Expr])
    case seqLiteral([Expr])
    case recordLiteral([(key: String, value: Expr)])
    case memberAccess(Expr, String)
    case subscriptAccess(Expr, Expr)
    case call(name: String, args: [Expr])
    case methodCall(target: Expr, name: String, args: [Expr])
    case quantifier(QuantifierKind, variable: String, domain: Expr, body: Expr)

    public static func == (lhs: Expr, rhs: Expr) -> Bool {
        switch (lhs, rhs) {
        case (.literal(let a), .literal(let b)): return a == b
        case (.variable(let a), .variable(let b)): return a == b
        case (.unary(let oa, let ea), .unary(let ob, let eb)): return oa == ob && ea == eb
        case (.binary(let oa, let la, let ra), .binary(let ob, let lb, let rb)):
            return oa == ob && la == lb && ra == rb
        case (.ternary(let ca, let ta, let ea), .ternary(let cb, let tb, let eb)):
            return ca == cb && ta == tb && ea == eb
        case (.setLiteral(let a), .setLiteral(let b)): return a == b
        case (.seqLiteral(let a), .seqLiteral(let b)): return a == b
        case (.recordLiteral(let a), .recordLiteral(let b)):
            guard a.count == b.count else { return false }
            return zip(a, b).allSatisfy { $0.key == $1.key && $0.value == $1.value }
        case (.memberAccess(let ea, let ma), .memberAccess(let eb, let mb)):
            return ea == eb && ma == mb
        case (.subscriptAccess(let ea, let ia), .subscriptAccess(let eb, let ib)):
            return ea == eb && ia == ib
        case (.call(let na, let aa), .call(let nb, let ab)):
            return na == nb && aa == ab
        case (.methodCall(let ta, let na, let aa), .methodCall(let tb, let nb, let ab)):
            return ta == tb && na == nb && aa == ab
        case (.quantifier(let ka, let va, let da, let ba), .quantifier(let kb, let vb, let db, let bb)):
            return ka == kb && va == vb && da == db && ba == bb
        default:
            return false
        }
    }

    public func hash(into hasher: inout Hasher) {
        switch self {
        case .literal(let v):
            hasher.combine(0); hasher.combine(v)
        case .variable(let n):
            hasher.combine(1); hasher.combine(n)
        case .unary(let op, let e):
            hasher.combine(2); hasher.combine(op); hasher.combine(e)
        case .binary(let op, let l, let r):
            hasher.combine(3); hasher.combine(op); hasher.combine(l); hasher.combine(r)
        case .ternary(let c, let t, let e):
            hasher.combine(4); hasher.combine(c); hasher.combine(t); hasher.combine(e)
        case .setLiteral(let xs):
            hasher.combine(5); hasher.combine(xs)
        case .seqLiteral(let xs):
            hasher.combine(6); hasher.combine(xs)
        case .recordLiteral(let pairs):
            hasher.combine(7)
            for p in pairs {
                hasher.combine(p.key); hasher.combine(p.value)
            }
        case .memberAccess(let e, let m):
            hasher.combine(8); hasher.combine(e); hasher.combine(m)
        case .subscriptAccess(let e, let i):
            hasher.combine(9); hasher.combine(e); hasher.combine(i)
        case .call(let n, let args):
            hasher.combine(10); hasher.combine(n); hasher.combine(args)
        case .methodCall(let t, let n, let args):
            hasher.combine(11); hasher.combine(t); hasher.combine(n); hasher.combine(args)
        case .quantifier(let k, let v, let d, let b):
            hasher.combine(12); hasher.combine(k); hasher.combine(v); hasher.combine(d); hasher.combine(b)
        }
    }
}

public indirect enum LValue: Equatable, Hashable, Sendable {
    case variable(String)
    case member(LValue, String)
    case subscriptIndex(LValue, Expr)

    public var rootVariable: String {
        switch self {
        case .variable(let name): return name
        case .member(let base, _): return base.rootVariable
        case .subscriptIndex(let base, _): return base.rootVariable
        }
    }
}

public indirect enum Stmt: Equatable, Hashable, Sendable {
    case assign(target: LValue, value: Expr)
    /// Enabling predicate: when false, the action is disabled (produces no successor state).
    case guardStmt(condition: Expr)
    case ifStmt(condition: Expr, thenBranch: [Stmt], elseBranch: [Stmt])
    case localLet(name: String, value: Expr)
    case nondetChoose(variable: String, domain: Expr, body: [Stmt])
    case forEach(variable: String, iterable: Expr, body: [Stmt])
    case returnEarly
}

public struct EnumDecl: Equatable, Hashable, Sendable {
    public let name: String
    public let cases: [String]
    public let location: SourceLocation?

    public init(name: String, cases: [String], location: SourceLocation? = nil) {
        self.name = name
        self.cases = cases
        self.location = location
    }
}

public struct ConstantDecl: Equatable, Hashable, Sendable {
    public let name: String
    public let value: Expr
    public let location: SourceLocation?

    public init(name: String, value: Expr, location: SourceLocation? = nil) {
        self.name = name
        self.value = value
        self.location = location
    }
}

public struct StateVar: Equatable, Hashable, Sendable {
    public let name: String
    public let initial: Expr
    public let location: SourceLocation?

    public init(name: String, initial: Expr, location: SourceLocation? = nil) {
        self.name = name
        self.initial = initial
        self.location = location
    }
}

public struct HelperFunc: Equatable, Hashable, Sendable {
    public let name: String
    public let params: [String]
    public let body: Expr
    public let location: SourceLocation?

    public init(name: String, params: [String], body: Expr, location: SourceLocation? = nil) {
        self.name = name
        self.params = params
        self.body = body
        self.location = location
    }
}

public struct ActionParam: Equatable, Hashable, Sendable {
    public let name: String
    public let domain: Expr

    public init(name: String, domain: Expr) {
        self.name = name
        self.domain = domain
    }
}

public struct Action: Equatable, Hashable, Sendable {
    public let name: String
    public let params: [ActionParam]
    public let body: [Stmt]
    public let isFair: Bool
    public let location: SourceLocation?

    public init(name: String, params: [ActionParam] = [], body: [Stmt], isFair: Bool = false, location: SourceLocation? = nil) {
        self.name = name
        self.params = params
        self.body = body
        self.isFair = isFair
        self.location = location
    }
}

public enum TemporalKind: String, Equatable, Hashable, Sendable {
    case eventually          // <>P
    case alwaysEventually    // []<>P
    case eventuallyAlways    // <>[]P
}

public struct TemporalProperty: Equatable, Hashable, Sendable {
    public let name: String
    public let kind: TemporalKind
    public let body: Expr
    public let location: SourceLocation?

    public init(name: String, kind: TemporalKind, body: Expr, location: SourceLocation? = nil) {
        self.name = name
        self.kind = kind
        self.body = body
        self.location = location
    }
}

public struct Invariant: Equatable, Hashable, Sendable {
    public let name: String
    public let body: Expr
    public let location: SourceLocation?

    public init(name: String, body: Expr, location: SourceLocation? = nil) {
        self.name = name
        self.body = body
        self.location = location
    }
}

public struct Spec: Equatable, Hashable, Sendable {
    public let moduleName: String
    public let enums: [EnumDecl]
    public let constants: [ConstantDecl]
    public let variables: [StateVar]
    public let helpers: [HelperFunc]
    public let actions: [Action]
    public let invariants: [Invariant]
    public let properties: [TemporalProperty]

    public init(
        moduleName: String,
        enums: [EnumDecl] = [],
        constants: [ConstantDecl] = [],
        variables: [StateVar],
        helpers: [HelperFunc] = [],
        actions: [Action],
        invariants: [Invariant] = [],
        properties: [TemporalProperty] = []
    ) {
        self.moduleName = moduleName
        self.enums = enums
        self.constants = constants
        self.variables = variables
        self.helpers = helpers
        self.actions = actions
        self.invariants = invariants
        self.properties = properties
    }
}
