import Foundation
import TLACore

/// Recursive-descent + Pratt parser for TLA+ modules with column-sensitive `/\` and `\/` junction lists.
public struct TLAParser: Sendable {
    public init() {}

    public func parseModule(source: String, fileName: String? = nil) throws -> TLAModule {
        let tokens = try TLALexer(source: source, fileName: fileName).tokenize(moduleMode: true)
        var state = ParserState(tokens: tokens, fileName: fileName)
        return try state.parseModule()
    }

    public func parseExpression(source: String, fileName: String? = nil) throws -> TLAExpr {
        let tokens = try TLALexer(source: source, fileName: fileName).tokenize(moduleMode: false)
        var state = ParserState(tokens: tokens, fileName: fileName)
        let expr = try state.parseExpr(minPrec: 1)
        if state.current.kind != .eof {
            throw state.error("Unexpected token '\(state.current.text)' after expression")
        }
        return expr
    }
}

private struct ParserState {
    let tokens: [TLAToken]
    let fileName: String?
    var pos: Int = 0
    /// Active column boundary for TLA+ aligned junction lists (`/\`, `\/`).
    /// Any token at column <= minColumn terminates the current junction item.
    var minColumnStack: [Int] = [0]

    var minColumn: Int {
        minColumnStack.last ?? 0
    }

    var current: TLAToken {
        pos < tokens.count ? tokens[pos] : tokens.last!
    }

    func peek(_ offset: Int = 1) -> TLAToken {
        let p = pos + offset
        return p < tokens.count ? tokens[p] : tokens.last!
    }

    @discardableResult
    mutating func advance() -> TLAToken {
        let tok = current
        if pos < tokens.count - 1 {
            pos += 1
        }
        return tok
    }

    mutating func expect(_ kind: TLATokenKind, context: String = "") throws -> TLAToken {
        guard current.kind == kind else {
            let suffix = context.isEmpty ? "" : " (\(context))"
            throw error("Expected '\(kind)' but found '\(current.text)'\(suffix)")
        }
        return advance()
    }

    func error(_ message: String, token: TLAToken? = nil) -> SANYError {
        let t = token ?? current
        return SANYError(message, location: t.location(file: fileName))
    }

    // MARK: - Module Structure

    mutating func parseModule() throws -> TLAModule {
        _ = try expect(.kwModule, context: "module header")
        let nameTok = advance()
        guard case .ident(let moduleName) = nameTok.kind else {
            throw error("Expected module name after MODULE", token: nameTok)
        }

        var extends: [String] = []
        var constants: [String] = []
        var variables: [String] = []
        var definitions: [TLAOperatorDef] = []
        var assumptions: [TLAExpr] = []

        while current.kind != .eof {
            switch current.kind {
            case .kwExtends:
                _ = advance()
                extends.append(contentsOf: try parseIdentList())

            case .kwConstants:
                _ = advance()
                constants.append(contentsOf: try parseConstantDeclList())

            case .kwVariables:
                _ = advance()
                variables.append(contentsOf: try parseIdentList())

            case .kwAssume:
                _ = advance()
                // Optional `Name == expr`
                if case .ident = current.kind, peek().kind == .defEq {
                    _ = advance(); _ = advance()
                }
                assumptions.append(try parseExpr(minPrec: 1))

            case .kwTheorem:
                _ = advance()
                // Skip theorem body cleanly until next top-level declaration
                if case .ident = current.kind, peek().kind == .defEq {
                    _ = advance(); _ = advance()
                }
                _ = try parseExpr(minPrec: 1)

            case .kwLocal:
                _ = advance()
                let def = try parseOperatorDef(isLocal: true)
                definitions.append(def)

            case .ident:
                let def = try parseOperatorDef(isLocal: false)
                definitions.append(def)

            default:
                throw error("Unexpected token '\(current.text)' at module top level")
            }
        }

        return TLAModule(
            name: moduleName,
            extends: extends,
            constants: constants,
            variables: variables,
            definitions: definitions,
            assumptions: assumptions
        )
    }

    mutating func parseIdentList() throws -> [String] {
        var names: [String] = []
        while true {
            guard case .ident(let name) = current.kind else {
                throw error("Expected identifier in declaration list")
            }
            names.append(name)
            _ = advance()
            if current.kind == .comma {
                _ = advance()
            } else {
                break
            }
        }
        return names
    }

    mutating func parseConstantDeclList() throws -> [String] {
        var names: [String] = []
        while true {
            guard case .ident(let name) = current.kind else {
                throw error("Expected constant name")
            }
            names.append(name)
            _ = advance()
            // Optional operator arity like `Op(_, _)`
            if current.kind == .lParen {
                _ = advance()
                while current.kind != .rParen && current.kind != .eof {
                    _ = advance()
                }
                _ = try expect(.rParen)
            }
            if current.kind == .comma {
                _ = advance()
            } else {
                break
            }
        }
        return names
    }

    mutating func parseOperatorDef(isLocal: Bool) throws -> TLAOperatorDef {
        let nameTok = advance()
        guard case .ident(let name) = nameTok.kind else {
            throw error("Expected operator name", token: nameTok)
        }
        var params: [String] = []
        if current.kind == .lParen {
            _ = advance()
            if current.kind != .rParen {
                while true {
                    guard case .ident(let p) = current.kind else {
                        throw error("Expected parameter name in operator '\(name)'")
                    }
                    params.append(p)
                    _ = advance()
                    if current.kind == .comma {
                        _ = advance()
                    } else {
                        break
                    }
                }
            }
            _ = try expect(.rParen, context: "operator '\(name)' parameter list")
        }
        _ = try expect(.defEq, context: "operator '\(name)' definition")

        // Reset column barrier for top-level definition body
        minColumnStack.append(0)
        defer { minColumnStack.removeLast() }
        let body = try parseExpr(minPrec: 1)

        return TLAOperatorDef(
            name: name,
            params: params,
            body: body,
            isLocal: isLocal,
            location: nameTok.location(file: fileName)
        )
    }

    // MARK: - Expressions (Pratt + Column-Aware Junction Lists)

    private func infixInfo(_ kind: TLATokenKind) -> (op: TLABinaryOp, prec: Int, rightAssoc: Bool)? {
        switch kind {
        case .leadsTo:     return (.leadsTo, 10, false)
        case .equiv:       return (.equiv, 15, false)
        case .implies:     return (.implies, 15, false)
        case .lor:         return (.or, 20, false)
        case .land:        return (.and, 25, false)
        case .eq:          return (.eq, 35, false)
        case .neq:         return (.neq, 35, false)
        case .lt:          return (.lt, 35, false)
        case .lte:         return (.lte, 35, false)
        case .gt:          return (.gt, 35, false)
        case .gte:         return (.gte, 35, false)
        case .opIn:        return (.in, 35, false)
        case .opNotIn:     return (.notIn, 35, false)
        case .opSubseteq:  return (.subseteq, 35, false)
        case .merge:       return (.merge, 40, false)
        case .mapTo:       return (.mapTo, 42, false)
        case .opCup:       return (.union, 50, false)
        case .opCap:       return (.intersect, 50, false)
        case .opBackslash: return (.setDiff, 50, false)
        case .opDotDot:    return (.dotDot, 55, false)
        case .concat:      return (.concat, 60, false)
        case .plus:        return (.add, 60, false)
        case .minus:       return (.sub, 60, false)
        case .opCartesian: return (.cartesian, 65, false)
        case .star:        return (.mul, 70, false)
        case .div:         return (.intDiv, 70, false)
        case .percent:     return (.mod, 70, false)
        case .caret:       return (.power, 80, true)
        default:           return nil
        }
    }

    mutating func parseExpr(minPrec: Int) throws -> TLAExpr {
        // Bulleted junction list starting at `/\` or `\/`
        if (current.kind == .land || current.kind == .lor) && current.column > minColumn {
            return try parseJunctionList()
        }

        var lhs = try parsePrefix()

        while current.kind != .eof {
            // Respect active junction-list column barrier!
            if current.column <= minColumn {
                break
            }

            // Postfix operators: `'`, `[args]`, `.field`
            if current.kind == .prime {
                _ = advance()
                if case .identifier(let name) = lhs {
                    lhs = .primedIdentifier(name)
                } else {
                    lhs = .unary(.prime, lhs)
                }
                continue
            }

            if current.kind == .lBracket {
                _ = advance()
                var args: [TLAExpr] = []
                minColumnStack.append(0)
                defer { minColumnStack.removeLast() }
                args.append(try parseExpr(minPrec: 1))
                while current.kind == .comma {
                    _ = advance()
                    args.append(try parseExpr(minPrec: 1))
                }
                _ = try expect(.rBracket, context: "function application")
                lhs = .funcApply(lhs, args)
                continue
            }

            if current.kind == .dot {
                _ = advance()
                let fieldTok = advance()
                guard case .ident(let field) = fieldTok.kind else {
                    throw error("Expected field name after '.'", token: fieldTok)
                }
                lhs = .fieldAccess(lhs, field)
                continue
            }

            // Infix binary operators
            guard let (op, prec, rightAssoc) = infixInfo(current.kind) else {
                break
            }
            if prec < minPrec {
                break
            }

            // Check if a next-line `/\` or `\/` is actually starting a sibling bullet at <= minColumn
            // (already handled by the `current.column <= minColumn` check above!)
            _ = advance()
            let nextMinPrec = rightAssoc ? prec : prec + 1
            let rhs = try parseExpr(minPrec: nextMinPrec)
            lhs = .binary(op, lhs, rhs)
        }

        return lhs
    }

    /// Parses TLA+ aligned bulleted conjunction (`/\`) or disjunction (`\/`) lists.
    mutating func parseJunctionList() throws -> TLAExpr {
        let bulletKind = current.kind
        let bulletCol = current.column
        let op: TLABinaryOp = bulletKind == .land ? .and : .or

        var items: [TLAExpr] = []
        while current.kind == bulletKind && current.column == bulletCol {
            _ = advance() // consume bullet
            minColumnStack.append(bulletCol)
            let item = try parseExpr(minPrec: 1)
            minColumnStack.removeLast()
            items.append(item)
        }

        guard let first = items.first else {
            throw error("Empty junction list")
        }
        return items.dropFirst().reduce(first) { .binary(op, $0, $1) }
    }

    mutating func parsePrefix() throws -> TLAExpr {
        switch current.kind {
        case .int(let n):
            _ = advance()
            return .intLit(n)

        case .string(let s):
            _ = advance()
            return .stringLit(s)

        case .kwTrue:
            _ = advance()
            return .boolLit(true)

        case .kwFalse:
            _ = advance()
            return .boolLit(false)

        case .kwBoolean:
            _ = advance()
            return .setEnum([.boolLit(false), .boolLit(true)])

        case .at:
            _ = advance()
            return .atValue

        case .lnot:
            _ = advance()
            return .unary(.not, try parseExpr(minPrec: 30))

        case .minus:
            _ = advance()
            return .unary(.negate, try parseExpr(minPrec: 75))

        case .kwDomain:
            _ = advance()
            return .unary(.domain, try parseExpr(minPrec: 75))

        case .kwSubset:
            _ = advance()
            return .unary(.subset, try parseExpr(minPrec: 55))

        case .kwUnion:
            _ = advance()
            return .unary(.union, try parseExpr(minPrec: 55))

        case .kwEnabled:
            _ = advance()
            return .unary(.enabled, try parseExpr(minPrec: 30))

        case .box:
            _ = advance()
            return .unary(.always, try parseExpr(minPrec: 30))

        case .diamond:
            _ = advance()
            return .unary(.eventually, try parseExpr(minPrec: 30))

        case .kwUnchanged:
            _ = advance()
            let target = try parseUnchangedTarget()
            return .unchanged(target)

        case .kwWf, .kwSf:
            let kind: TLAFairnessKind = current.kind == .kwWf ? .weak : .strong
            _ = advance()
            let vars = try parseSubscriptTarget()
            _ = try expect(.lParen, context: "fairness action")
            minColumnStack.append(0)
            let action = try parseExpr(minPrec: 1)
            minColumnStack.removeLast()
            _ = try expect(.rParen, context: "fairness action")
            return .fairness(kind, vars: vars, action: action)

        case .forall, .exists:
            let qKind: TLAQuantifierKind = current.kind == .forall ? .forall : .exists
            _ = advance()
            let bounds = try parseBoundList()
            _ = try expect(.colon, context: "quantifier body")
            let body = try parseExpr(minPrec: 1)
            return .quantifier(qKind, bounds, body)

        case .kwChoose:
            _ = advance()
            let pat = try parseBoundPattern()
            _ = try expect(.opIn, context: "CHOOSE domain")
            let domain = try parseExpr(minPrec: 36)
            _ = try expect(.colon, context: "CHOOSE predicate")
            let body = try parseExpr(minPrec: 1)
            return .choose(pat, domain, body)

        case .kwIf:
            _ = advance()
            minColumnStack.append(0)
            let cond = try parseExpr(minPrec: 1)
            _ = try expect(.kwThen, context: "IF expression")
            let thenExpr = try parseExpr(minPrec: 1)
            _ = try expect(.kwElse, context: "IF expression")
            minColumnStack.removeLast()
            let elseExpr = try parseExpr(minPrec: 1)
            return .ifThenElse(cond, thenExpr, elseExpr)

        case .kwCase:
            return try parseCaseExpr()

        case .kwLet:
            return try parseLetIn()

        case .kwLambda:
            _ = advance()
            var params: [String] = []
            while true {
                guard case .ident(let p) = current.kind else {
                    throw error("Expected parameter name in LAMBDA")
                }
                params.append(p)
                _ = advance()
                if current.kind == .comma { _ = advance() } else { break }
            }
            _ = try expect(.colon, context: "LAMBDA body")
            let body = try parseExpr(minPrec: 1)
            return .lambda(params, body)

        case .lParen:
            _ = advance()
            minColumnStack.append(0)
            let inner = try parseExpr(minPrec: 1)
            minColumnStack.removeLast()
            _ = try expect(.rParen, context: "parenthesized expression")
            return inner

        case .lBrace:
            return try parseBraceExpr()

        case .lBracket:
            return try parseBracketExpr()

        case .lAngle:
            return try parseAngleExpr()

        case .ident(let name):
            _ = advance()
            if current.kind == .lParen {
                _ = advance()
                var args: [TLAExpr] = []
                minColumnStack.append(0)
                if current.kind != .rParen {
                    args.append(try parseExpr(minPrec: 1))
                    while current.kind == .comma {
                        _ = advance()
                        args.append(try parseExpr(minPrec: 1))
                    }
                }
                minColumnStack.removeLast()
                _ = try expect(.rParen, context: "call to '\(name)'")
                return .call(name, args)
            }
            return .identifier(name)

        default:
            throw error("Unexpected token '\(current.text)' in expression")
        }
    }

    private mutating func parseUnchangedTarget() throws -> TLAExpr {
        if current.kind == .lAngle {
            return try parseAngleExpr()
        }
        if case .ident(let name) = current.kind {
            _ = advance()
            return .identifier(name)
        }
        return try parsePrefix()
    }

    private mutating func parseSubscriptTarget() throws -> TLAExpr {
        if current.kind == .lAngle {
            return try parseAngleExpr()
        }
        if current.kind == .lParen {
            _ = advance()
            minColumnStack.append(0)
            let inner = try parseExpr(minPrec: 1)
            minColumnStack.removeLast()
            _ = try expect(.rParen)
            return inner
        }
        if case .ident(let name) = current.kind {
            _ = advance()
            return .identifier(name)
        }
        throw error("Expected variable or tuple subscript after '_'")
    }

    private mutating func parseCaseExpr() throws -> TLAExpr {
        _ = advance() // consume CASE
        var arms: [TLACaseArm] = []
        var otherExpr: TLAExpr?

        minColumnStack.append(0)
        defer { minColumnStack.removeLast() }

        while true {
            if current.kind == .kwOther {
                _ = advance()
                _ = try expect(.arrow, context: "CASE OTHER arm")
                otherExpr = try parseExpr(minPrec: 1)
                break
            }
            let cond = try parseExpr(minPrec: 1)
            _ = try expect(.arrow, context: "CASE arm")
            let body = try parseExpr(minPrec: 1)
            arms.append(TLACaseArm(condition: cond, body: body))

            if current.kind == .box {
                _ = advance()
            } else {
                break
            }
        }
        return .caseExpr(arms, other: otherExpr)
    }

    private mutating func parseLetIn() throws -> TLAExpr {
        _ = advance() // consume LET
        var defs: [TLAOperatorDef] = []
        while current.kind != .kwIn && current.kind != .eof {
            defs.append(try parseOperatorDef(isLocal: true))
        }
        _ = try expect(.kwIn, context: "LET ... IN")
        let body = try parseExpr(minPrec: 1)
        return .letIn(defs, body)
    }

    private mutating func parseBoundPattern() throws -> TLABoundPattern {
        if current.kind == .lAngle {
            _ = advance()
            var names: [String] = []
            while true {
                guard case .ident(let n) = current.kind else {
                    throw error("Expected identifier in tuple bound pattern")
                }
                names.append(n)
                _ = advance()
                if current.kind == .comma { _ = advance() } else { break }
            }
            _ = try expect(.rAngle, context: "tuple bound pattern")
            return .tuple(names)
        }
        guard case .ident(let name) = current.kind else {
            throw error("Expected bound variable name")
        }
        _ = advance()
        return .single(name)
    }

    private mutating func parseBoundList() throws -> [TLABound] {
        var bounds: [TLABound] = []
        while true {
            var patterns: [TLABoundPattern] = [try parseBoundPattern()]
            while current.kind == .comma && !looksLikeNewBoundAfterComma() {
                _ = advance()
                patterns.append(try parseBoundPattern())
            }
            _ = try expect(.opIn, context: "quantifier/set bound")
            let domain = try parseExpr(minPrec: 36)
            bounds.append(TLABound(patterns: patterns, domain: domain))
            if current.kind == .comma {
                _ = advance()
            } else {
                break
            }
        }
        return bounds
    }

    /// Lookahead helper: distinguishes `x, y \in S` (shared domain) from `x \in S, y \in T`.
    private func looksLikeNewBoundAfterComma() -> Bool {
        // After comma, if we see `\in` before another comma/colon/mapsTo, check if current pattern already ended with `\in`
        // Actually here we haven't seen `\in` yet, so comma ALWAYS joins patterns sharing the upcoming `\in`!
        return false
    }

    private mutating func parseBraceExpr() throws -> TLAExpr {
        _ = advance() // consume `{`
        minColumnStack.append(0)
        defer { minColumnStack.removeLast() }

        if current.kind == .rBrace {
            _ = advance()
            return .setEnum([])
        }

        // Check for set filter `{x \in S : P}` or `{<<x, y>> \in S : P}`
        let savedPos = pos
        if let pat = try? parseBoundPattern(), current.kind == .opIn {
            _ = advance() // consume `\in`
            let domain = try parseExpr(minPrec: 36)
            if current.kind == .colon {
                _ = advance()
                let pred = try parseExpr(minPrec: 1)
                _ = try expect(.rBrace, context: "set filter")
                return .setFilter(pat, domain, pred)
            }
        }
        pos = savedPos

        // Otherwise parse first expression: could be set map `{e : x \in S}` or set enum `{e1, e2}`
        let first = try parseExpr(minPrec: 1)
        if current.kind == .colon {
            _ = advance()
            let bounds = try parseBoundList()
            _ = try expect(.rBrace, context: "set map")
            return .setMap(first, bounds)
        }

        var items: [TLAExpr] = [first]
        while current.kind == .comma {
            _ = advance()
            items.append(try parseExpr(minPrec: 1))
        }
        _ = try expect(.rBrace, context: "set enumeration")
        return .setEnum(items)
    }

    private mutating func parseBracketExpr() throws -> TLAExpr {
        _ = advance() // consume `[`
        minColumnStack.append(0)

        // 1. Record literal: `[a |-> e1, b |-> e2]`
        if case .ident = current.kind, peek().kind == .mapsTo {
            var fields: [(String, TLAExpr)] = []
            while true {
                guard case .ident(let field) = current.kind else {
                    throw error("Expected record field name")
                }
                _ = advance()
                _ = try expect(.mapsTo, context: "record literal")
                let val = try parseExpr(minPrec: 1)
                fields.append((field, val))
                if current.kind == .comma { _ = advance() } else { break }
            }
            minColumnStack.removeLast()
            _ = try expect(.rBracket, context: "record literal")
            return .recordLit(fields)
        }

        // 2. Record set: `[a : S1, b : S2]`
        if case .ident = current.kind, peek().kind == .colon {
            var fields: [(String, TLAExpr)] = []
            while true {
                guard case .ident(let field) = current.kind else {
                    throw error("Expected record set field name")
                }
                _ = advance()
                _ = try expect(.colon, context: "record set")
                let dom = try parseExpr(minPrec: 1)
                fields.append((field, dom))
                if current.kind == .comma { _ = advance() } else { break }
            }
            minColumnStack.removeLast()
            _ = try expect(.rBracket, context: "record set")
            return .recordSet(fields)
        }

        // 3. Function construction: `[x \in S |-> e]` or `[x, y \in S |-> e]`
        let savedPos = pos
        if let bounds = try? parseBoundList(), current.kind == .mapsTo {
            _ = advance() // consume `|->`
            let body = try parseExpr(minPrec: 1)
            minColumnStack.removeLast()
            _ = try expect(.rBracket, context: "function construction")
            return .funcConstruct(bounds, body)
        }
        pos = savedPos

        // 4. Parse leading expression: could be `[f EXCEPT ...]`, `[S -> T]`, or `[A]_v`
        let first = try parseExpr(minPrec: 1)

        if current.kind == .kwExcept {
            _ = advance()
            var updates: [TLAExceptUpdate] = []
            while true {
                _ = try expect(.bang, context: "EXCEPT clause")
                var path: [TLAExceptPathSegment] = []
                while current.kind == .lBracket || current.kind == .dot {
                    if current.kind == .lBracket {
                        _ = advance()
                        var idxs: [TLAExpr] = [try parseExpr(minPrec: 1)]
                        while current.kind == .comma {
                            _ = advance()
                            idxs.append(try parseExpr(minPrec: 1))
                        }
                        _ = try expect(.rBracket, context: "EXCEPT index")
                        path.append(.index(idxs))
                    } else if current.kind == .dot {
                        _ = advance()
                        let fieldTok = advance()
                        guard case .ident(let field) = fieldTok.kind else {
                            throw error("Expected field name after '.' in EXCEPT", token: fieldTok)
                        }
                        path.append(.field(field))
                    }
                }
                _ = try expect(.eq, context: "EXCEPT assignment")
                let val = try parseExpr(minPrec: 1)
                updates.append(TLAExceptUpdate(path: path, value: val))
                if current.kind == .comma { _ = advance() } else { break }
            }
            minColumnStack.removeLast()
            _ = try expect(.rBracket, context: "EXCEPT expression")
            return .except(first, updates)
        }

        if current.kind == .arrow {
            _ = advance()
            let codomain = try parseExpr(minPrec: 1)
            minColumnStack.removeLast()
            _ = try expect(.rBracket, context: "function set [S -> T]")
            return .funcSet(first, codomain)
        }

        minColumnStack.removeLast()
        _ = try expect(.rBracket, context: "bracket expression")

        // 5. Stutter action `[A]_v`
        if current.kind == .underscore {
            _ = advance()
            let vars = try parseSubscriptTarget()
            return .stutterAction(action: first, vars: vars)
        }

        throw error("Unexpected bracket expression '[\(first)]'")
    }

    private mutating func parseAngleExpr() throws -> TLAExpr {
        _ = advance() // consume `<<`
        minColumnStack.append(0)
        var items: [TLAExpr] = []
        if current.kind != .rAngle {
            items.append(try parseExpr(minPrec: 1))
            while current.kind == .comma {
                _ = advance()
                items.append(try parseExpr(minPrec: 1))
            }
        }
        minColumnStack.removeLast()
        _ = try expect(.rAngle, context: "tuple / angle action")

        // Non-stuttering action `<<A>>_v`
        if current.kind == .underscore {
            guard items.count == 1 else {
                throw error("Expected single action inside <<Action>>_vars")
            }
            _ = advance()
            let vars = try parseSubscriptTarget()
            return .angleAction(action: items[0], vars: vars)
        }

        return .tuple(items)
    }
}
