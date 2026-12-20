import Foundation

public struct EmittedTLA: Equatable, Sendable {
    public let moduleName: String
    public let tlaSource: String
    public let cfgSource: String

    public init(moduleName: String, tlaSource: String, cfgSource: String) {
        self.moduleName = moduleName
        self.tlaSource = tlaSource
        self.cfgSource = cfgSource
    }
}

/// Emits human-readable, TLC-compatible TLA+ (`.tla`) and config (`.cfg`) files from a `Spec`.
public struct TLAEmitter: Sendable {
    public init() {}

    public func emit(_ spec: Spec) -> EmittedTLA {
        var lines: [String] = []
        let headerBar = String(repeating: "-", count: 4)
        lines.append("\(headerBar) MODULE \(spec.moduleName) \(headerBar)")
        lines.append("EXTENDS Integers, Sequences, FiniteSets, TLC")
        lines.append("")

        // Enums as finite string sets
        for e in spec.enums {
            let cases = e.cases.map { "\"\($0)\"" }.joined(separator: ", ")
            lines.append("\(e.name) == {\(cases)}")
        }
        if !spec.enums.isEmpty {
            lines.append("")
        }

        // Constants
        let enumNames = Set(spec.enums.map(\.name))
        for c in spec.constants {
            lines.append("\(c.name) == \(emitExpr(c.value, env: [:], enumNames: enumNames))")
        }
        if !spec.constants.isEmpty {
            lines.append("")
        }

        // Variables
        let varNames = spec.variables.map(\.name)
        if !varNames.isEmpty {
            lines.append("VARIABLES \(varNames.joined(separator: ", "))")
            lines.append("vars == <<\(varNames.joined(separator: ", "))>>")
            lines.append("")
        }

        // Helper functions
        for h in spec.helpers {
            let params = h.params.isEmpty ? "" : "(\(h.params.joined(separator: ", ")))"
            lines.append("\(h.name)\(params) == \(emitExpr(h.body, env: [:], enumNames: enumNames))")
        }
        if !spec.helpers.isEmpty {
            lines.append("")
        }

        // Init
        lines.append("Init ==")
        if spec.variables.isEmpty {
            lines.append("    TRUE")
        } else {
            for v in spec.variables {
                lines.append("    /\\ \(v.name) = \(emitExpr(v.initial, env: [:], enumNames: enumNames))")
            }
        }
        lines.append("")

        // Actions
        for action in spec.actions {
            let bodyTLA = emitActionBody(action, allVars: varNames, enumNames: enumNames)
            lines.append("\(action.name) ==")
            for bodyLine in bodyTLA.split(separator: "\n", omittingEmptySubsequences: false) {
                lines.append("    \(bodyLine)")
            }
            lines.append("")
        }

        // Next
        lines.append("Next ==")
        if spec.actions.isEmpty {
            lines.append("    FALSE")
        } else {
            for action in spec.actions {
                lines.append("    \\/ \(action.name)")
            }
        }
        lines.append("")
        let fairActions = spec.actions.filter(\.isFair)
        if fairActions.isEmpty {
            lines.append("Spec == Init /\\ [][Next]_vars")
        } else {
            let fairnessParts = fairActions.map { "WF_vars(\($0.name))" }.joined(separator: " /\\ ")
            lines.append("Spec == Init /\\ [][Next]_vars /\\ \(fairnessParts)")
        }
        lines.append("")

        // Invariants
        for inv in spec.invariants {
            lines.append("\(inv.name) == \(emitExpr(inv.body, env: [:], enumNames: enumNames))")
        }
        if !spec.invariants.isEmpty {
            lines.append("")
        }

        // Temporal liveness properties
        for prop in spec.properties {
            let bodyStr = emitExpr(prop.body, env: [:], enumNames: enumNames)
            let prefix: String
            switch prop.kind {
            case .eventually: prefix = "<>"
            case .alwaysEventually: prefix = "[]<>"
            case .eventuallyAlways: prefix = "<>[]"
            }
            lines.append("\(prop.name) == \(prefix)(\(bodyStr))")
        }
        if !spec.properties.isEmpty {
            lines.append("")
        }

        lines.append(String(repeating: "=", count: 40))

        // CFG
        var cfgLines: [String] = []
        if !fairActions.isEmpty || !spec.properties.isEmpty {
            cfgLines.append("SPECIFICATION Spec")
        } else {
            cfgLines.append("INIT Init")
            cfgLines.append("NEXT Next")
        }
        for inv in spec.invariants {
            cfgLines.append("INVARIANT \(inv.name)")
        }
        for prop in spec.properties {
            cfgLines.append("PROPERTY \(prop.name)")
        }

        return EmittedTLA(
            moduleName: spec.moduleName,
            tlaSource: lines.joined(separator: "\n") + "\n",
            cfgSource: cfgLines.joined(separator: "\n") + "\n"
        )
    }

    private func emitActionBody(_ action: Action, allVars: [String], enumNames: Set<String>) -> String {
        let core = emitStmtList(
            action.body,
            currentStateExprs: [:],
            locals: [:],
            allVars: allVars,
            enumNames: enumNames
        )

        var wrapped = core
        for param in action.params.reversed() {
            let dom = emitDomainExpr(param.domain, env: [:], enumNames: enumNames)
            wrapped = "\\E \(param.name) \\in \(dom) :\n\(indent(wrapped))"
        }
        return wrapped
    }

    /// Symbolically threads variable assignments through sequential statements to emit primed TLA+ predicates.
    private func emitStmtList(
        _ stmts: [Stmt],
        currentStateExprs: [String: String],
        locals: [String: String],
        allVars: [String],
        enumNames: Set<String>
    ) -> String {
        var stateExprs = currentStateExprs
        var localEnv = locals
        var conjuncts: [String] = []

        func combinedEnv() -> [String: String] {
            var env = stateExprs
            for (k, v) in localEnv {
                env[k] = v
            }
            return env
        }

        for (idx, stmt) in stmts.enumerated() {
            let remaining = Array(stmts.dropFirst(idx + 1))
            switch stmt {
            case .guardStmt(let cond):
                conjuncts.append(emitExpr(cond, env: combinedEnv(), enumNames: enumNames))

            case .localLet(let name, let val):
                localEnv[name] = emitExpr(val, env: combinedEnv(), enumNames: enumNames)

            case .assign(let target, let val):
                let rhs = emitExpr(val, env: combinedEnv(), enumNames: enumNames)
                let root = target.rootVariable
                let updatedExpr = applyLValueUpdate(
                    target: target,
                    baseExpr: combinedEnv()[root] ?? root,
                    rhs: rhs,
                    env: combinedEnv(),
                    enumNames: enumNames
                )
                if localEnv[root] != nil {
                    localEnv[root] = updatedExpr
                } else {
                    stateExprs[root] = updatedExpr
                }

            case .returnEarly:
                break

            case .ifStmt(let cond, let thenBranch, let elseBranch):
                let condStr = emitExpr(cond, env: combinedEnv(), enumNames: enumNames)
                let thenTLA = emitStmtList(
                    thenBranch + remaining,
                    currentStateExprs: stateExprs,
                    locals: localEnv,
                    allVars: allVars,
                    enumNames: enumNames
                )
                let elseTLA = emitStmtList(
                    elseBranch + remaining,
                    currentStateExprs: stateExprs,
                    locals: localEnv,
                    allVars: allVars,
                    enumNames: enumNames
                )
                let branchExpr = "IF \(condStr)\nTHEN\n\(indent(thenTLA))\nELSE\n\(indent(elseTLA))"
                conjuncts.append(branchExpr)
                return formatConjuncts(conjuncts)

            case .nondetChoose(let variable, let domain, let body):
                let domStr = emitDomainExpr(domain, env: combinedEnv(), enumNames: enumNames)
                let innerTLA = emitStmtList(
                    body + remaining,
                    currentStateExprs: stateExprs,
                    locals: localEnv,
                    allVars: allVars,
                    enumNames: enumNames
                )
                conjuncts.append("\\E \(variable) \\in \(domStr) :\n\(indent(innerTLA))")
                return formatConjuncts(conjuncts)

            case .forEach(let variable, let iterable, _):
                let iterStr = emitExpr(iterable, env: combinedEnv(), enumNames: enumNames)
                conjuncts.append("\\* for \(variable) in \(iterStr)")
            }
        }

        var unchanged: [String] = []
        for v in allVars {
            if let nextExpr = stateExprs[v] {
                conjuncts.append("\(v)' = \(nextExpr)")
            } else {
                unchanged.append(v)
            }
        }
        if !unchanged.isEmpty {
            if unchanged.count == 1 {
                conjuncts.append("UNCHANGED \(unchanged[0])")
            } else {
                conjuncts.append("UNCHANGED <<\(unchanged.joined(separator: ", "))>>")
            }
        }

        return formatConjuncts(conjuncts)
    }

    private func applyLValueUpdate(
        target: LValue,
        baseExpr: String,
        rhs: String,
        env: [String: String],
        enumNames: Set<String>
    ) -> String {
        switch target {
        case .variable:
            return rhs
        case .member(_, let field):
            return "[\(baseExpr) EXCEPT !.\(field) = \(rhs)]"
        case .subscriptIndex(_, let idxExpr):
            let idx = emitExpr(idxExpr, env: env, enumNames: enumNames)
            return "[\(baseExpr) EXCEPT ![\(idx)] = \(rhs)]"
        }
    }

    private func formatConjuncts(_ parts: [String]) -> String {
        if parts.isEmpty { return "TRUE" }
        if parts.count == 1 { return parts[0] }
        return parts.map { part -> String in
            let sub = part.split(separator: "\n", omittingEmptySubsequences: false)
            if sub.count == 1 {
                return "/\\ \(part)"
            }
            let first = "/\\ \(sub[0])"
            let rest = sub.dropFirst().map { "   \($0)" }.joined(separator: "\n")
            return "\(first)\n\(rest)"
        }.joined(separator: "\n")
    }

    private func indent(_ text: String, spaces: Int = 4) -> String {
        let prefix = String(repeating: " ", count: spaces)
        return text
            .split(separator: "\n", omittingEmptySubsequences: false)
            .map { "\(prefix)\($0)" }
            .joined(separator: "\n")
    }

    public func emitExpr(_ expr: Expr, env: [String: String], enumNames: Set<String>) -> String {
        switch expr {
        case .literal(let v):
            return emitValue(v)

        case .variable(let name):
            return env[name] ?? name

        case .unary(let op, let inner):
            let s = emitExpr(inner, env: env, enumNames: enumNames)
            switch op {
            case .not: return "~(\(s))"
            case .negate: return "-(\(s))"
            }

        case .binary(let op, let lhs, let rhs):
            let l = emitExpr(lhs, env: env, enumNames: enumNames)
            let r = emitExpr(rhs, env: env, enumNames: enumNames)
            switch op {
            case .add: return "(\(l) + \(r))"
            case .sub: return "(\(l) - \(r))"
            case .mul: return "(\(l) * \(r))"
            case .div: return "(\(l) \\div \(r))"
            case .mod: return "(\(l) % \(r))"
            case .eq: return "(\(l) = \(r))"
            case .neq: return "(\(l) /= \(r))"
            case .lt: return "(\(l) < \(r))"
            case .lte: return "(\(l) <= \(r))"
            case .gt: return "(\(l) > \(r))"
            case .gte: return "(\(l) >= \(r))"
            case .and: return "(\(l) /\\ \(r))"
            case .or: return "(\(l) \\/ \(r))"
            case .implies: return "(\(l) => \(r))"
            case .in: return "(\(l) \\in \(r))"
            case .notIn: return "(\(l) \\notin \(r))"
            case .union: return "(\(l) \\cup \(r))"
            case .intersect: return "(\(l) \\cap \(r))"
            case .setDiff: return "(\(l) \\ \(r))"
            case .rangeClosed: return "(\(l)..\(r))"
            case .rangeHalfOpen: return "(\(l)..(\(r) - 1))"
            }

        case .ternary(let cond, let t, let e):
            let c = emitExpr(cond, env: env, enumNames: enumNames)
            let ts = emitExpr(t, env: env, enumNames: enumNames)
            let es = emitExpr(e, env: env, enumNames: enumNames)
            return "(IF \(c) THEN \(ts) ELSE \(es))"

        case .setLiteral(let xs):
            return "{\(xs.map { emitExpr($0, env: env, enumNames: enumNames) }.joined(separator: ", "))}"

        case .seqLiteral(let xs):
            return "<<\(xs.map { emitExpr($0, env: env, enumNames: enumNames) }.joined(separator: ", "))>>"

        case .recordLiteral(let pairs):
            let inner = pairs.map { "\($0.key) |-> \(emitExpr($0.value, env: env, enumNames: enumNames))" }
                .joined(separator: ", ")
            return "[\(inner)]"

        case .memberAccess(let base, let member):
            if case .variable(let name) = base, enumNames.contains(name) {
                if member == "allCases" { return name }
                return "\"\(member)\""
            }
            let b = emitExpr(base, env: env, enumNames: enumNames)
            switch member {
            case "count": return "Cardinality(\(b))"
            case "isEmpty": return "(\(b) = {})"
            case "first": return "Head(\(b))"
            case "keys": return "DOMAIN \(b)"
            default: return "\(b).\(member)"
            }

        case .subscriptAccess(let base, let idx):
            let b = emitExpr(base, env: env, enumNames: enumNames)
            let i = emitExpr(idx, env: env, enumNames: enumNames)
            return "\(b)[\(i)]"

        case .call(let name, let args):
            let emitted = args.map { emitExpr($0, env: env, enumNames: enumNames) }
            switch name {
            case "Set":
                return emitted.first ?? "{}"
            case "min" where emitted.count == 2:
                return "(IF \(emitted[0]) < \(emitted[1]) THEN \(emitted[0]) ELSE \(emitted[1]))"
            case "max" where emitted.count == 2:
                return "(IF \(emitted[0]) > \(emitted[1]) THEN \(emitted[0]) ELSE \(emitted[1]))"
            case "abs" where emitted.count == 1:
                return "(IF \(emitted[0]) < 0 THEN -(\(emitted[0])) ELSE \(emitted[0]))"
            default:
                return "\(name)(\(emitted.joined(separator: ", ")))"
            }

        case .methodCall(let target, let name, let args):
            let t = emitExpr(target, env: env, enumNames: enumNames)
            let emitted = args.map { emitExpr($0, env: env, enumNames: enumNames) }
            switch name {
            case "contains" where emitted.count == 1:
                return "(\(emitted[0]) \\in \(t))"
            case "union" where emitted.count == 1:
                return "(\(t) \\cup \(emitted[0]))"
            case "intersection" where emitted.count == 1:
                return "(\(t) \\cap \(emitted[0]))"
            case "subtracting" where emitted.count == 1:
                return "(\(t) \\ \(emitted[0]))"
            case "inserting" where emitted.count == 1:
                return "(\(t) \\cup {\(emitted[0])})"
            case "removing" where emitted.count == 1:
                return "(\(t) \\ {\(emitted[0])})"
            case "appending" where emitted.count == 1:
                return "Append(\(t), \(emitted[0]))"
            case "droppingFirst" where emitted.isEmpty:
                return "Tail(\(t))"
            default:
                return "\(name)(\(([t] + emitted).joined(separator: ", ")))"
            }

        case .quantifier(let kind, let variable, let domain, let body):
            let q = kind == .forall ? "\\A" : "\\E"
            let d = emitDomainExpr(domain, env: env, enumNames: enumNames)
            let b = emitExpr(body, env: env, enumNames: enumNames)
            return "(\(q) \(variable) \\in \(d) : \(b))"
        }
    }

    private func emitDomainExpr(_ expr: Expr, env: [String: String], enumNames: Set<String>) -> String {
        if case .seqLiteral(let xs) = expr {
            return "{\(xs.map { emitExpr($0, env: env, enumNames: enumNames) }.joined(separator: ", "))}"
        }
        return emitExpr(expr, env: env, enumNames: enumNames)
    }

    private func emitValue(_ value: Value) -> String {
        switch value {
        case .int(let n): return String(n)
        case .bool(let b): return b ? "TRUE" : "FALSE"
        case .string(let s): return "\"\(s)\""
        case .null: return "\"nil\""
        case .set(let items):
            return "{\(items.map(emitValue).joined(separator: ", "))}"
        case .sequence(let items):
            return "<<\(items.map(emitValue).joined(separator: ", "))>>"
        case .record(let fields):
            let inner = fields.sorted { $0.key < $1.key }
                .map { "\($0.key) |-> \(emitValue($0.value))" }
                .joined(separator: ", ")
            return "[\(inner)]"
        }
    }
}
