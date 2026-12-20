import Foundation
import SwiftParser
import SwiftSyntax
import TLACore

/// Parses a Swift source file into a `TLACore.Spec`.
///
/// Supports both:
/// 1. Top-level script style (`var count = 0`, `func increment() { ... }`, `func small() -> Bool { ... }`)
/// 2. Struct/Actor/Class spec style (`struct Bank { var alice = 100; mutating func ... }`)
public struct SwiftSpecParser: Sendable {
    public init() {}

    public func parse(source: String, fileName: String = "Spec.swift") throws -> Spec {
        let tree = Parser.parse(source: source)
        let converter = SourceLocationConverter(fileName: fileName, tree: tree)
        let defaultModuleName = deriveModuleName(from: fileName)

        var builder = Builder(fileName: fileName, converter: converter, defaultModuleName: defaultModuleName)
        return try builder.build(from: tree)
    }

    private func deriveModuleName(from fileName: String) -> String {
        let base = URL(fileURLWithPath: fileName).deletingPathExtension().lastPathComponent
        let sanitized = base.unicodeScalars.map { CharacterSet.alphanumerics.contains($0) || $0 == "_" ? Character($0) : "_" }
        let str = String(sanitized)
        guard let first = str.first else { return "Spec" }
        if first.isNumber { return "Spec_\(str)" }
        return str
    }
}

private struct Builder {
    let fileName: String
    let converter: SourceLocationConverter
    let defaultModuleName: String

    var diagnostics: [FrontendDiagnostic] = []
    var enums: [EnumDecl] = []
    var enumCasesByType: [String: Set<String>] = [:]
    var allEnumCaseNames: Set<String> = []
    var constants: [ConstantDecl] = []
    var variables: [StateVar] = []
    var helpers: [HelperFunc] = []
    var actions: [Action] = []
    var invariants: [Invariant] = []
    var properties: [TemporalProperty] = []

    mutating func build(from sourceFile: SourceFileSyntax) throws -> Spec {
        // Check for parser syntax errors first
        for token in sourceFile.tokens(viewMode: .all) {
            if token.presence == .missing {
                recordError("Syntax error: missing '\(token.text)'", at: token)
            }
        }

        // First pass: collect top-level enums so enum cases are known everywhere
        for item in sourceFile.statements {
            if let enumDecl = item.item.as(EnumDeclSyntax.self) {
                collectEnum(enumDecl)
            }
        }

        // Determine if top-level style or primary type (struct/class/actor) style
        let topLevelVars = sourceFile.statements.compactMap { $0.item.as(VariableDeclSyntax.self) }
        let topLevelFuncs = sourceFile.statements.compactMap { $0.item.as(FunctionDeclSyntax.self) }
        let hasTopLevelState = topLevelVars.contains { $0.bindingSpecifier.tokenKind == .keyword(.var) }

        var moduleName = defaultModuleName

        if hasTopLevelState || !topLevelFuncs.isEmpty {
            // Top-level script style
            for item in sourceFile.statements {
                switch item.item {
                case .decl(let decl):
                    handleMemberDecl(decl, allowNestedEnums: false)
                default:
                    break
                }
            }
        } else if let primaryType = findPrimaryTypeDecl(in: sourceFile) {
            moduleName = primaryType.name
            // Also collect any top-level constants
            for item in sourceFile.statements {
                if let varDecl = item.item.as(VariableDeclSyntax.self),
                   varDecl.bindingSpecifier.tokenKind == .keyword(.let) {
                    collectVariableDecl(varDecl)
                }
            }
            // Collect nested enums inside primary type first
            for member in primaryType.members {
                if let enumDecl = member.decl.as(EnumDeclSyntax.self) {
                    collectEnum(enumDecl)
                }
            }
            // Then collect properties and methods
            for member in primaryType.members {
                handleMemberDecl(member.decl, allowNestedEnums: false)
            }
        } else {
            recordError("No state variables, actions, or spec struct found in '\(fileName)'", at: sourceFile)
        }

        if !diagnostics.isEmpty {
            throw FrontendError(diagnostics)
        }

        if variables.isEmpty {
            throw FrontendError("Spec '\(moduleName)' defines no state variables (`var`).")
        }

        return Spec(
            moduleName: moduleName,
            enums: enums,
            constants: constants,
            variables: variables,
            helpers: helpers,
            actions: actions,
            invariants: invariants,
            properties: properties
        )
    }

    private func findPrimaryTypeDecl(in sourceFile: SourceFileSyntax) -> (name: String, members: MemberBlockItemListSyntax)? {
        for item in sourceFile.statements {
            if let s = item.item.as(StructDeclSyntax.self) {
                return (s.name.text, s.memberBlock.members)
            }
            if let c = item.item.as(ClassDeclSyntax.self) {
                return (c.name.text, c.memberBlock.members)
            }
            if let a = item.item.as(ActorDeclSyntax.self) {
                return (a.name.text, a.memberBlock.members)
            }
        }
        return nil
    }

    private mutating func handleMemberDecl(_ decl: DeclSyntax, allowNestedEnums: Bool) {
        if let enumDecl = decl.as(EnumDeclSyntax.self) {
            if allowNestedEnums { collectEnum(enumDecl) }
            return
        }
        if let varDecl = decl.as(VariableDeclSyntax.self) {
            collectVariableDecl(varDecl)
            return
        }
        if let funcDecl = decl.as(FunctionDeclSyntax.self) {
            collectFunctionDecl(funcDecl)
            return
        }
        // Ignore initializers, typealiases, imports, etc.
    }

    private mutating func collectEnum(_ enumDecl: EnumDeclSyntax) {
        let name = enumDecl.name.text
        var cases: [String] = []
        for member in enumDecl.memberBlock.members {
            if let caseDecl = member.decl.as(EnumCaseDeclSyntax.self) {
                for element in caseDecl.elements {
                    cases.append(element.name.text)
                }
            }
        }
        guard !cases.isEmpty else {
            recordError("Enum '\(name)' has no cases", at: enumDecl)
            return
        }
        enums.append(EnumDecl(name: name, cases: cases, location: loc(enumDecl)))
        enumCasesByType[name] = Set(cases)
        allEnumCaseNames.formUnion(cases)
    }

    private mutating func collectVariableDecl(_ varDecl: VariableDeclSyntax) {
        let isVar = varDecl.bindingSpecifier.tokenKind == .keyword(.var)
        let isStatic = varDecl.modifiers.contains { $0.name.tokenKind == .keyword(.static) }

        for binding in varDecl.bindings {
            // Skip computed properties (accessorBlock)
            if binding.accessorBlock != nil {
                continue
            }
            guard let ident = binding.pattern.as(IdentifierPatternSyntax.self) else {
                recordError("Unsupported pattern in variable declaration", at: binding.pattern)
                continue
            }
            let name = ident.identifier.text
            guard let initializer = binding.initializer else {
                recordError("State variable '\(name)' must have an initial value", at: binding)
                continue
            }
            guard let initExpr = convertExpr(initializer.value) else {
                continue
            }
            // `let` or `static let` -> constant; `var` -> state variable
            if !isVar || isStatic {
                constants.append(ConstantDecl(name: name, value: initExpr, location: loc(binding)))
            } else {
                variables.append(StateVar(name: name, initial: initExpr, location: loc(binding)))
            }
        }
    }

    private struct FuncAnnotations {
        var forceAction = false
        var forceInvariant = false
        var isFair = false
        var temporalKind: TemporalKind? = nil
        var domains: [String: Expr] = [:]
    }

    private mutating func parseAnnotations(from trivia: Trivia, node: some SyntaxProtocol) -> FuncAnnotations {
        var result = FuncAnnotations()
        let comments = trivia.compactMap { piece -> String? in
            switch piece {
            case .lineComment(let s), .docLineComment(let s), .blockComment(let s), .docBlockComment(let s):
                return s
            default:
                return nil
            }
        }

        for raw in comments {
            for line in raw.split(separator: "\n") {
                let trimmed = line
                    .trimmingCharacters(in: .whitespaces)
                    .replacingOccurrences(of: "///", with: "")
                    .replacingOccurrences(of: "//", with: "")
                    .replacingOccurrences(of: "/*", with: "")
                    .replacingOccurrences(of: "*/", with: "")
                    .trimmingCharacters(in: .whitespaces)

                if trimmed == "@action" || trimmed.hasPrefix("@action ") {
                    result.forceAction = true
                } else if trimmed == "@fair" || trimmed.hasPrefix("@fair ") {
                    result.isFair = true
                } else if trimmed == "@eventually" || trimmed.hasPrefix("@eventually ") {
                    result.temporalKind = .eventually
                } else if trimmed == "@alwaysEventually" || trimmed.hasPrefix("@alwaysEventually ") {
                    result.temporalKind = .alwaysEventually
                } else if trimmed == "@eventuallyAlways" || trimmed.hasPrefix("@eventuallyAlways ") {
                    result.temporalKind = .eventuallyAlways
                } else if trimmed == "@invariant" || trimmed.hasPrefix("@invariant ") {
                    result.forceInvariant = true
                } else if trimmed.hasPrefix("@domain ") {
                    // Format: @domain paramName in <swift-expr>
                    let rest = trimmed.dropFirst("@domain ".count).trimmingCharacters(in: .whitespaces)
                    if let range = rest.range(of: " in ") {
                        let paramName = String(rest[..<range.lowerBound]).trimmingCharacters(in: .whitespaces)
                        let exprText = String(rest[range.upperBound...]).trimmingCharacters(in: .whitespaces)
                        let parsed = Parser.parse(source: exprText)
                        if let firstStmt = parsed.statements.first,
                           case .expr(let exprSyntax) = firstStmt.item,
                           let expr = convertExpr(exprSyntax) {
                            result.domains[paramName] = expr
                        } else {
                            recordError("Invalid @domain expression '\(exprText)' for parameter '\(paramName)'", at: node)
                        }
                    } else {
                        recordError("Expected '@domain <param> in <expr>', got '\(trimmed)'", at: node)
                    }
                }
            }
        }
        return result
    }

    private mutating func collectFunctionDecl(_ funcDecl: FunctionDeclSyntax) {
        let name = funcDecl.name.text
        guard let body = funcDecl.body else {
            recordError("Function '\(name)' must have a body", at: funcDecl)
            return
        }

        let isPrivate = funcDecl.modifiers.contains {
            $0.name.tokenKind == .keyword(.private) || $0.name.tokenKind == .keyword(.fileprivate)
        }
        let returnTypeName = funcDecl.signature.returnClause?.type.trimmedDescription
        let isVoidReturn = returnTypeName == nil || returnTypeName == "Void" || returnTypeName == "()"
        let isBoolReturn = returnTypeName == "Bool"
        let params = Array(funcDecl.signature.parameterClause.parameters)
        let annotations = parseAnnotations(from: funcDecl.leadingTrivia, node: funcDecl)

        // Classification:
        // 0. Temporal property (@eventually / @alwaysEventually / @eventuallyAlways)
        if let temporalKind = annotations.temporalKind {
            if let expr = extractSingleReturnExpr(from: body, context: "temporal property '\(name)'") {
                properties.append(TemporalProperty(name: name, kind: temporalKind, body: expr, location: loc(funcDecl)))
            }
            return
        }

        // 1. Explicit @invariant or non-private 0-param Bool-returning func -> Invariant
        // 2. Explicit @action or non-private Void-returning func -> Action
        // 3. Otherwise -> Helper function
        if annotations.forceInvariant || (!annotations.forceAction && !isPrivate && isBoolReturn && params.isEmpty) {
            if let expr = extractSingleReturnExpr(from: body, context: "invariant '\(name)'") {
                invariants.append(Invariant(name: name, body: expr, location: loc(funcDecl)))
            }
            return
        }

        if annotations.forceAction || (!isPrivate && isVoidReturn) {
            var actionParams: [ActionParam] = []
            for p in params {
                let paramName = (p.secondName ?? p.firstName).text
                let typeName = p.type.trimmedDescription
                if let explicitDomain = annotations.domains[paramName] {
                    actionParams.append(ActionParam(name: paramName, domain: explicitDomain))
                } else if enumCasesByType[typeName] != nil {
                    actionParams.append(ActionParam(name: paramName, domain: .variable(typeName)))
                } else if typeName == "Bool" {
                    actionParams.append(ActionParam(name: paramName, domain: .setLiteral([.literal(.bool(false)), .literal(.bool(true))])))
                } else {
                    recordError(
                        "Action '\(name)' parameter '\(paramName): \(typeName)' needs a finite domain. Add `// @domain \(paramName) in <expr>` above the function.",
                        at: p
                    )
                }
            }
            let stmts = convertCodeBlock(body)
            actions.append(Action(name: name, params: actionParams, body: stmts, isFair: annotations.isFair, location: loc(funcDecl)))
            return
        }

        // Helper function (pure expression returning a value)
        let paramNames = params.map { ($0.secondName ?? $0.firstName).text }
        if let expr = extractSingleReturnExpr(from: body, context: "helper '\(name)'") {
            helpers.append(HelperFunc(name: name, params: paramNames, body: expr, location: loc(funcDecl)))
        }
    }

    private mutating func extractSingleReturnExpr(from block: CodeBlockSyntax, context: String) -> Expr? {
        let items = Array(block.statements)
        guard !items.isEmpty else {
            recordError("Empty body in \(context)", at: block)
            return nil
        }

        // Support simple `let` bindings followed by a return/expression by substituting?
        // For clean MVP, support single expression or return statement, plus `if/else` returning expr.
        if items.count == 1 {
            return extractExprFromItem(items[0], context: context)
        }

        // If there are leading `let x = ...` declarations and a final return/expr, inline them!
        var bindings: [String: Expr] = [:]
        for item in items.dropLast() {
            if let varDecl = item.item.as(VariableDeclSyntax.self),
               let binding = varDecl.bindings.first,
               let ident = binding.pattern.as(IdentifierPatternSyntax.self),
               let initClause = binding.initializer,
               let val = convertExpr(initClause.value) {
                bindings[ident.identifier.text] = substitute(val, bindings: bindings)
            } else {
                recordError("Expected pure expression or 'let' binding in \(context)", at: item)
                return nil
            }
        }
        guard let lastExpr = extractExprFromItem(items.last!, context: context) else {
            return nil
        }
        return substitute(lastExpr, bindings: bindings)
    }

    private mutating func extractExprFromItem(_ item: CodeBlockItemSyntax, context: String) -> Expr? {
        switch item.item {
        case .expr(let exprSyntax):
            return convertExpr(exprSyntax)
        case .stmt(let stmtSyntax):
            if let ret = stmtSyntax.as(ReturnStmtSyntax.self), let retExpr = ret.expression {
                return convertExpr(retExpr)
            }
            recordError("Expected expression or 'return' in \(context)", at: stmtSyntax)
            return nil
        case .decl:
            recordError("Unexpected declaration at end of \(context)", at: item)
            return nil
        }
    }

    private func substitute(_ expr: Expr, bindings: [String: Expr]) -> Expr {
        guard !bindings.isEmpty else { return expr }
        switch expr {
        case .literal:
            return expr
        case .variable(let name):
            return bindings[name] ?? expr
        case .unary(let op, let e):
            return .unary(op, substitute(e, bindings: bindings))
        case .binary(let op, let l, let r):
            return .binary(op, substitute(l, bindings: bindings), substitute(r, bindings: bindings))
        case .ternary(let c, let t, let e):
            return .ternary(
                condition: substitute(c, bindings: bindings),
                thenExpr: substitute(t, bindings: bindings),
                elseExpr: substitute(e, bindings: bindings)
            )
        case .setLiteral(let xs):
            return .setLiteral(xs.map { substitute($0, bindings: bindings) })
        case .seqLiteral(let xs):
            return .seqLiteral(xs.map { substitute($0, bindings: bindings) })
        case .recordLiteral(let pairs):
            return .recordLiteral(pairs.map { ($0.key, substitute($0.value, bindings: bindings)) })
        case .memberAccess(let e, let m):
            return .memberAccess(substitute(e, bindings: bindings), m)
        case .subscriptAccess(let e, let i):
            return .subscriptAccess(substitute(e, bindings: bindings), substitute(i, bindings: bindings))
        case .call(let n, let args):
            return .call(name: n, args: args.map { substitute($0, bindings: bindings) })
        case .methodCall(let t, let n, let args):
            return .methodCall(
                target: substitute(t, bindings: bindings),
                name: n,
                args: args.map { substitute($0, bindings: bindings) }
            )
        case .quantifier(let k, let v, let d, let b):
            var innerBindings = bindings
            innerBindings.removeValue(forKey: v)
            return .quantifier(k, variable: v, domain: substitute(d, bindings: bindings), body: substitute(b, bindings: innerBindings))
        }
    }

    // MARK: - Statements

    private mutating func convertCodeBlock(_ block: CodeBlockSyntax) -> [Stmt] {
        var result: [Stmt] = []
        for item in block.statements {
            result.append(contentsOf: convertCodeBlockItem(item))
        }
        return result
    }

    private mutating func convertCodeBlockItem(_ item: CodeBlockItemSyntax) -> [Stmt] {
        switch item.item {
        case .decl(let decl):
            if let varDecl = decl.as(VariableDeclSyntax.self) {
                var stmts: [Stmt] = []
                for binding in varDecl.bindings {
                    guard let ident = binding.pattern.as(IdentifierPatternSyntax.self),
                          let initClause = binding.initializer,
                          let val = convertExpr(initClause.value) else {
                        recordError("Local variable declaration must be a simple initialized identifier", at: binding)
                        continue
                    }
                    stmts.append(.localLet(name: ident.identifier.text, value: val))
                }
                return stmts
            }
            recordError("Unsupported declaration inside action body", at: decl)
            return []

        case .stmt(let stmt):
            return convertStmt(stmt)

        case .expr(let expr):
            return convertExprAsStmt(expr)
        }
    }

    private mutating func convertStmt(_ stmt: StmtSyntax) -> [Stmt] {
        if let guardStmt = stmt.as(GuardStmtSyntax.self) {
            guard let cond = convertConditionList(guardStmt.conditions) else { return [] }
            return [.guardStmt(condition: cond)]
        }

        if let ret = stmt.as(ReturnStmtSyntax.self) {
            if ret.expression != nil {
                recordError("Actions should not return values", at: ret)
            }
            return [.returnEarly]
        }

        if let forStmt = stmt.as(ForStmtSyntax.self) {
            guard let ident = forStmt.pattern.as(IdentifierPatternSyntax.self) else {
                recordError("Unsupported pattern in 'for' loop", at: forStmt.pattern)
                return []
            }
            guard let seq = convertExpr(forStmt.sequence) else { return [] }
            let body = convertCodeBlock(forStmt.body)
            return [.forEach(variable: ident.identifier.text, iterable: seq, body: body)]
        }

        if let exprStmt = stmt.as(ExpressionStmtSyntax.self) {
            return convertExprAsStmt(exprStmt.expression)
        }

        recordError("Unsupported statement '\(stmt.trimmedDescription)' in action body", at: stmt)
        return []
    }

    private mutating func convertExprAsStmt(_ expr: ExprSyntax) -> [Stmt] {
        // `if` expression used as statement (SwiftSyntax parses `if` as `IfExprSyntax`)
        if let ifExpr = expr.as(IfExprSyntax.self) {
            return convertIfExprAsStmt(ifExpr)
        }

        // `switch` expression used as statement
        if let switchExpr = expr.as(SwitchExprSyntax.self) {
            return convertSwitchExprAsStmt(switchExpr)
        }

        // Assignment or compound assignment in SequenceExprSyntax
        if let seq = expr.as(SequenceExprSyntax.self) {
            return convertSequenceExprAsStmt(seq)
        }

        // Mutating method calls or `choose(from: domain) { x in ... }`
        if let call = expr.as(FunctionCallExprSyntax.self) {
            if let chooseStmt = tryConvertChooseCall(call) {
                return [chooseStmt]
            }
            if let mutatingStmt = tryConvertMutatingMethodCall(call) {
                return [mutatingStmt]
            }
        }

        recordError("Unsupported expression statement '\(expr.trimmedDescription)' in action body", at: expr)
        return []
    }

    private mutating func convertIfExprAsStmt(_ ifExpr: IfExprSyntax) -> [Stmt] {
        guard let cond = convertConditionList(ifExpr.conditions) else { return [] }
        let thenStmts = convertCodeBlock(ifExpr.body)
        var elseStmts: [Stmt] = []
        if let elseBody = ifExpr.elseBody {
            switch elseBody {
            case .codeBlock(let block):
                elseStmts = convertCodeBlock(block)
            case .ifExpr(let nestedIf):
                elseStmts = convertIfExprAsStmt(nestedIf)
            }
        }
        return [.ifStmt(condition: cond, thenBranch: thenStmts, elseBranch: elseStmts)]
    }

    private mutating func convertSwitchExprAsStmt(_ switchExpr: SwitchExprSyntax) -> [Stmt] {
        guard let subject = convertExpr(switchExpr.subject) else { return [] }
        var cases: [(cond: Expr, body: [Stmt])] = []
        var defaultBody: [Stmt] = []

        for item in switchExpr.cases {
            guard let switchCase = item.as(SwitchCaseSyntax.self) else { continue }
            let stmts = convertCodeBlockStatements(switchCase.statements)
            switch switchCase.label {
            case .default:
                defaultBody = stmts
            case .case(let caseLabel):
                var conds: [Expr] = []
                for caseItem in caseLabel.caseItems {
                    if let exprPat = caseItem.pattern.as(ExpressionPatternSyntax.self),
                       let patExpr = convertExpr(exprPat.expression) {
                        conds.append(.binary(.eq, subject, patExpr))
                    } else {
                        recordError("Unsupported switch case pattern '\(caseItem.pattern.trimmedDescription)'", at: caseItem.pattern)
                    }
                }
                if let first = conds.first {
                    let combined = conds.dropFirst().reduce(first) { .binary(.or, $0, $1) }
                    cases.append((combined, stmts))
                }
            }
        }

        var currentElse = defaultBody
        for c in cases.reversed() {
            currentElse = [.ifStmt(condition: c.cond, thenBranch: c.body, elseBranch: currentElse)]
        }
        return currentElse
    }

    private mutating func convertConditionList(_ conditions: ConditionElementListSyntax) -> Expr? {
        var exprs: [Expr] = []
        for elem in conditions {
            switch elem.condition {
            case .expression(let e):
                if let converted = convertExpr(e) {
                    exprs.append(converted)
                }
            default:
                recordError("Unsupported condition '\(elem.trimmedDescription)' (only boolean expressions are supported)", at: elem)
                return nil
            }
        }
        guard let first = exprs.first else { return nil }
        return exprs.dropFirst().reduce(first) { .binary(.and, $0, $1) }
    }

    private mutating func convertSequenceExprAsStmt(_ seq: SequenceExprSyntax) -> [Stmt] {
        let elements = Array(seq.elements)
        // Find assignment operator (`=`, `+=`, `-=`, `*=`)
        for (idx, elem) in elements.enumerated() {
            if elem.is(AssignmentExprSyntax.self) {
                let lhsSlice = Array(elements[..<idx])
                let rhsSlice = Array(elements[(idx + 1)...])
                guard lhsSlice.count == 1,
                      let lvalue = convertLValue(lhsSlice[0]),
                      let rhsExpr = foldExpressionList(rhsSlice, anchor: seq) else {
                    recordError("Invalid assignment '\(seq.trimmedDescription)'", at: seq)
                    return []
                }
                return [.assign(target: lvalue, value: rhsExpr)]
            }

            if let binOp = elem.as(BinaryOperatorExprSyntax.self) {
                let opText = binOp.operator.text
                let compoundOp: BinaryOp?
                switch opText {
                case "+=": compoundOp = .add
                case "-=": compoundOp = .sub
                case "*=": compoundOp = .mul
                case "/=": compoundOp = .div
                case "%=": compoundOp = .mod
                default: compoundOp = nil
                }
                if let compoundOp {
                    let lhsSlice = Array(elements[..<idx])
                    let rhsSlice = Array(elements[(idx + 1)...])
                    guard lhsSlice.count == 1,
                          let lvalue = convertLValue(lhsSlice[0]),
                          let lhsRead = convertExpr(lhsSlice[0]),
                          let rhsExpr = foldExpressionList(rhsSlice, anchor: seq) else {
                        recordError("Invalid compound assignment '\(seq.trimmedDescription)'", at: seq)
                        return []
                    }
                    return [.assign(target: lvalue, value: .binary(compoundOp, lhsRead, rhsExpr))]
                }
            }
        }

        recordError("Expected an assignment statement, got '\(seq.trimmedDescription)'", at: seq)
        return []
    }

    private mutating func tryConvertChooseCall(_ call: FunctionCallExprSyntax) -> Stmt? {
        guard let callee = call.calledExpression.as(DeclReferenceExprSyntax.self),
              callee.baseName.text == "choose" else {
            return nil
        }
        guard let domainArg = call.arguments.first?.expression,
              let domain = convertExpr(domainArg),
              let closure = call.trailingClosure else {
            recordError("Expected `choose(from: <domain>) { x in ... }`", at: call)
            return nil
        }
        let paramName = extractClosureParamName(closure) ?? "$0"
        let body = convertCodeBlockStatements(closure.statements)
        return .nondetChoose(variable: paramName, domain: domain, body: body)
    }

    private mutating func tryConvertMutatingMethodCall(_ call: FunctionCallExprSyntax) -> Stmt? {
        guard let memberAccess = call.calledExpression.as(MemberAccessExprSyntax.self),
              let baseSyntax = memberAccess.base,
              let lvalue = convertLValue(baseSyntax),
              let baseRead = convertExpr(baseSyntax) else {
            return nil
        }
        let methodName = memberAccess.declName.baseName.text
        let args = call.arguments.compactMap { convertExpr($0.expression) }

        switch methodName {
        case "append" where args.count == 1:
            return .assign(target: lvalue, value: .methodCall(target: baseRead, name: "appending", args: args))
        case "removeFirst" where args.isEmpty:
            return .assign(target: lvalue, value: .methodCall(target: baseRead, name: "droppingFirst", args: []))
        case "removeLast" where args.isEmpty:
            return .assign(target: lvalue, value: .methodCall(target: baseRead, name: "droppingLast", args: []))
        case "insert" where args.count == 1:
            return .assign(target: lvalue, value: .methodCall(target: baseRead, name: "inserting", args: args))
        case "remove" where args.count == 1:
            return .assign(target: lvalue, value: .methodCall(target: baseRead, name: "removing", args: args))
        case "removeAll" where args.isEmpty:
            return .assign(target: lvalue, value: .seqLiteral([]))
        default:
            return nil
        }
    }

    private mutating func convertCodeBlockStatements(_ statements: CodeBlockItemListSyntax) -> [Stmt] {
        var result: [Stmt] = []
        for item in statements {
            result.append(contentsOf: convertCodeBlockItem(item))
        }
        return result
    }

    private mutating func convertLValue(_ expr: ExprSyntax) -> LValue? {
        if let ref = expr.as(DeclReferenceExprSyntax.self) {
            return .variable(ref.baseName.text)
        }
        if let member = expr.as(MemberAccessExprSyntax.self), let base = member.base {
            // Strip `self.`
            if let ref = base.as(DeclReferenceExprSyntax.self), ref.baseName.text == "self" {
                return .variable(member.declName.baseName.text)
            }
            guard let baseLV = convertLValue(base) else { return nil }
            return .member(baseLV, member.declName.baseName.text)
        }
        if let sub = expr.as(SubscriptCallExprSyntax.self),
           let firstArg = sub.arguments.first?.expression,
           let baseLV = convertLValue(sub.calledExpression),
           let idxExpr = convertExpr(firstArg) {
            return .subscriptIndex(baseLV, idxExpr)
        }
        return nil
    }

    // MARK: - Expressions

    private mutating func convertExpr(_ expr: ExprSyntax) -> Expr? {
        if let intLit = expr.as(IntegerLiteralExprSyntax.self) {
            let cleaned = intLit.literal.text.replacingOccurrences(of: "_", with: "")
            guard let val = Int(cleaned) else {
                recordError("Invalid integer literal '\(intLit.literal.text)'", at: intLit)
                return nil
            }
            return .literal(.int(val))
        }

        if let boolLit = expr.as(BooleanLiteralExprSyntax.self) {
            return .literal(.bool(boolLit.literal.tokenKind == .keyword(.true)))
        }

        if expr.is(NilLiteralExprSyntax.self) {
            return .literal(.null)
        }

        if let strLit = expr.as(StringLiteralExprSyntax.self) {
            var text = ""
            for seg in strLit.segments {
                if let stringSeg = seg.as(StringSegmentSyntax.self) {
                    text += stringSeg.content.text
                } else {
                    recordError("String interpolation is not supported in TLA+ specs", at: seg)
                    return nil
                }
            }
            return .literal(.string(text))
        }

        if let ref = expr.as(DeclReferenceExprSyntax.self) {
            return .variable(ref.baseName.text)
        }

        if let paren = expr.as(TupleExprSyntax.self) {
            if paren.elements.count == 1, let inner = paren.elements.first?.expression {
                return convertExpr(inner)
            }
            recordError("Tuples with multiple elements are not supported yet", at: paren)
            return nil
        }

        if let prefix = expr.as(PrefixOperatorExprSyntax.self) {
            guard let inner = convertExpr(prefix.expression) else { return nil }
            switch prefix.operator.text {
            case "!": return .unary(.not, inner)
            case "-": return .unary(.negate, inner)
            default:
                recordError("Unsupported prefix operator '\(prefix.operator.text)'", at: prefix)
                return nil
            }
        }

        if let seq = expr.as(SequenceExprSyntax.self) {
            return foldExpressionList(Array(seq.elements), anchor: seq)
        }

        if let ternary = expr.as(TernaryExprSyntax.self) {
            guard let c = convertExpr(ternary.condition),
                  let t = convertExpr(ternary.thenExpression),
                  let e = convertExpr(ternary.elseExpression) else { return nil }
            return .ternary(condition: c, thenExpr: t, elseExpr: e)
        }

        if let ifExpr = expr.as(IfExprSyntax.self) {
            return convertIfExprAsValue(ifExpr)
        }

        if let array = expr.as(ArrayExprSyntax.self) {
            let elems = array.elements.compactMap { convertExpr($0.expression) }
            return .seqLiteral(elems)
        }

        if let dict = expr.as(DictionaryExprSyntax.self) {
            switch dict.content {
            case .colon:
                return .recordLiteral([])
            case .elements(let list):
                var pairs: [(String, Expr)] = []
                for elem in list {
                    guard let keyExpr = convertExpr(elem.key),
                          let valExpr = convertExpr(elem.value) else { continue }
                    switch keyExpr {
                    case .literal(.string(let k)):
                        pairs.append((k, valExpr))
                    case .literal(.int(let n)):
                        pairs.append((String(n), valExpr))
                    default:
                        recordError("Dictionary keys must be string or integer literals", at: elem.key)
                    }
                }
                return .recordLiteral(pairs)
            }
        }

        if let member = expr.as(MemberAccessExprSyntax.self) {
            let memberName = member.declName.baseName.text
            guard let base = member.base else {
                // Shorthand enum member syntax: `.idle`
                if allEnumCaseNames.contains(memberName) {
                    return .literal(.string(memberName))
                }
                recordError("Unknown implicit member '.\(memberName)' (declare it in an enum)", at: member)
                return nil
            }
            // Strip `self.`
            if let ref = base.as(DeclReferenceExprSyntax.self), ref.baseName.text == "self" {
                return .variable(memberName)
            }
            guard let baseExpr = convertExpr(base) else { return nil }
            return .memberAccess(baseExpr, memberName)
        }

        if let sub = expr.as(SubscriptCallExprSyntax.self) {
            guard let base = convertExpr(sub.calledExpression),
                  let firstArg = sub.arguments.first?.expression,
                  let idx = convertExpr(firstArg) else {
                recordError("Unsupported subscript expression", at: sub)
                return nil
            }
            return .subscriptAccess(base, idx)
        }

        if let call = expr.as(FunctionCallExprSyntax.self) {
            return convertFunctionCallExpr(call)
        }

        recordError("Unsupported expression '\(expr.trimmedDescription)'", at: expr)
        return nil
    }

    private mutating func convertIfExprAsValue(_ ifExpr: IfExprSyntax) -> Expr? {
        guard let cond = convertConditionList(ifExpr.conditions),
              let thenExpr = extractSingleReturnExpr(from: ifExpr.body, context: "'if' expression") else {
            return nil
        }
        guard let elseBody = ifExpr.elseBody else {
            recordError("'if' used as an expression must have an 'else' branch", at: ifExpr)
            return nil
        }
        let elseExpr: Expr?
        switch elseBody {
        case .codeBlock(let block):
            elseExpr = extractSingleReturnExpr(from: block, context: "'else' expression")
        case .ifExpr(let nested):
            elseExpr = convertIfExprAsValue(nested)
        }
        guard let elseExpr else { return nil }
        return .ternary(condition: cond, thenExpr: thenExpr, elseExpr: elseExpr)
    }

    private mutating func convertFunctionCallExpr(_ call: FunctionCallExprSyntax) -> Expr? {
        // Method call: `target.method(...)` including quantifiers `domain.allSatisfy { ... }` / `domain.contains { ... }`
        if let member = call.calledExpression.as(MemberAccessExprSyntax.self),
           let baseSyntax = member.base {
            let methodName = member.declName.baseName.text
            guard let target = convertExpr(baseSyntax) else { return nil }

            if (methodName == "allSatisfy" || methodName == "contains"),
               let closure = call.trailingClosure ?? call.arguments.first?.expression.as(ClosureExprSyntax.self) {
                let paramName = extractClosureParamName(closure) ?? "$0"
                guard let bodyExpr = extractSingleReturnExpr(
                    from: CodeBlockSyntax(statements: closure.statements),
                    context: "'\(methodName)' closure"
                ) else {
                    return nil
                }
                let kind: QuantifierKind = methodName == "allSatisfy" ? .forall : .exists
                return .quantifier(kind, variable: paramName, domain: target, body: bodyExpr)
            }

            let args = call.arguments.compactMap { convertExpr($0.expression) }
            return .methodCall(target: target, name: methodName, args: args)
        }

        // Direct call: `forall(domain) { ... }`, `exists(domain) { ... }`, `Set([...])`, helpers, builtins
        if let ref = call.calledExpression.as(DeclReferenceExprSyntax.self) {
            let name = ref.baseName.text
            if (name == "forall" || name == "exists"),
               let domainArg = call.arguments.first?.expression,
               let domain = convertExpr(domainArg),
               let closure = call.trailingClosure {
                let paramName = extractClosureParamName(closure) ?? "$0"
                guard let bodyExpr = extractSingleReturnExpr(
                    from: CodeBlockSyntax(statements: closure.statements),
                    context: "'\(name)' closure"
                ) else {
                    return nil
                }
                return .quantifier(name == "forall" ? .forall : .exists, variable: paramName, domain: domain, body: bodyExpr)
            }

            // Set([1, 2, 3]) or Set()
            if name == "Set" {
                if call.arguments.isEmpty {
                    return .setLiteral([])
                }
                if call.arguments.count == 1,
                   let arr = call.arguments.first?.expression.as(ArrayExprSyntax.self) {
                    let elems = arr.elements.compactMap { convertExpr($0.expression) }
                    return .setLiteral(elems)
                }
            }

            let args = call.arguments.compactMap { convertExpr($0.expression) }
            return .call(name: name, args: args)
        }

        // Generic Set<Int>() -> GenericSpecializationExprSyntax
        if let spec = call.calledExpression.as(GenericSpecializationExprSyntax.self),
           let ref = spec.expression.as(DeclReferenceExprSyntax.self),
           ref.baseName.text == "Set" {
            if call.arguments.isEmpty {
                return .setLiteral([])
            }
            let args = call.arguments.compactMap { convertExpr($0.expression) }
            return .call(name: "Set", args: args)
        }

        recordError("Unsupported function call '\(call.trimmedDescription)'", at: call)
        return nil
    }

    private func extractClosureParamName(_ closure: ClosureExprSyntax) -> String? {
        guard let sig = closure.signature, let paramClause = sig.parameterClause else {
            return nil
        }
        switch paramClause {
        case .simpleInput(let shorthandList):
            return shorthandList.first?.name.text
        case .parameterClause(let fullClause):
            guard let first = fullClause.parameters.first else { return nil }
            return (first.secondName ?? first.firstName).text
        }
    }

    // MARK: - Operator Precedence Folding for Unfolded SequenceExprSyntax

    private enum FoldToken {
        case expr(Expr)
        case binOp(BinaryOp, precedence: Int)
        case ternary(thenExpr: Expr)
    }

    private func binaryOpInfo(_ opText: String) -> (BinaryOp, Int)? {
        switch opText {
        case "*": return (.mul, 70)
        case "/": return (.div, 70)
        case "%": return (.mod, 70)
        case "+": return (.add, 60)
        case "-": return (.sub, 60)
        case "...": return (.rangeClosed, 50)
        case "..<": return (.rangeHalfOpen, 50)
        case "==": return (.eq, 40)
        case "!=": return (.neq, 40)
        case "<": return (.lt, 40)
        case "<=": return (.lte, 40)
        case ">": return (.gt, 40)
        case ">=": return (.gte, 40)
        case "&&": return (.and, 30)
        case "||": return (.or, 20)
        case "=>": return (.implies, 15)
        default: return nil
        }
    }

    private mutating func foldExpressionList(_ elements: [ExprSyntax], anchor: some SyntaxProtocol) -> Expr? {
        if elements.count == 1 {
            return convertExpr(elements[0])
        }

        // Convert to alternating operands and operators
        var tokens: [FoldToken] = []
        for elem in elements {
            if let binOp = elem.as(BinaryOperatorExprSyntax.self) {
                guard let (op, prec) = binaryOpInfo(binOp.operator.text) else {
                    recordError("Unsupported binary operator '\(binOp.operator.text)'", at: binOp)
                    return nil
                }
                tokens.append(.binOp(op, precedence: prec))
            } else if let ternary = elem.as(UnresolvedTernaryExprSyntax.self) {
                guard let thenExpr = convertExpr(ternary.thenExpression) else { return nil }
                tokens.append(.ternary(thenExpr: thenExpr))
            } else {
                guard let e = convertExpr(elem) else { return nil }
                tokens.append(.expr(e))
            }
        }

        var cursor = 0
        guard let result = parsePrecedence(tokens: tokens, cursor: &cursor, minPrecedence: 1) else {
            recordError("Failed to fold expression '\(anchor.trimmedDescription)'", at: anchor)
            return nil
        }
        return result
    }

    private func parsePrecedence(tokens: [FoldToken], cursor: inout Int, minPrecedence: Int) -> Expr? {
        guard cursor < tokens.count, case .expr(var lhs) = tokens[cursor] else {
            return nil
        }
        cursor += 1

        while cursor < tokens.count {
            switch tokens[cursor] {
            case .binOp(let op, let prec):
                if prec < minPrecedence { return lhs }
                cursor += 1
                guard let rhs = parsePrecedence(tokens: tokens, cursor: &cursor, minPrecedence: prec + 1) else {
                    return nil
                }
                lhs = .binary(op, lhs, rhs)

            case .ternary(let thenExpr):
                let ternaryPrec = 10
                if ternaryPrec < minPrecedence { return lhs }
                cursor += 1
                guard let elseExpr = parsePrecedence(tokens: tokens, cursor: &cursor, minPrecedence: ternaryPrec) else {
                    return nil
                }
                lhs = .ternary(condition: lhs, thenExpr: thenExpr, elseExpr: elseExpr)

            case .expr:
                return lhs
            }
        }
        return lhs
    }

    // MARK: - Helpers

    private func loc(_ node: some SyntaxProtocol) -> TLACore.SourceLocation {
        let converted = converter.location(for: node.positionAfterSkippingLeadingTrivia)
        return TLACore.SourceLocation(file: fileName, line: converted.line, column: converted.column)
    }

    private mutating func recordError(_ message: String, at node: some SyntaxProtocol) {
        diagnostics.append(FrontendDiagnostic(message: message, location: loc(node)))
    }
}
