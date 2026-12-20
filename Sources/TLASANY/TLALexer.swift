import Foundation
import TLACore

public enum TLATokenKind: Equatable, Sendable {
    // Literals & Identifiers
    case int(Int)
    case string(String)
    case ident(String)

    // Keywords
    case kwModule
    case kwExtends
    case kwConstants
    case kwVariables
    case kwAssume
    case kwTheorem
    case kwLocal
    case kwInstance
    case kwWith
    case kwTrue
    case kwFalse
    case kwBoolean
    case kwIf
    case kwThen
    case kwElse
    case kwCase
    case kwOther
    case kwLet
    case kwIn
    case kwLambda
    case kwChoose
    case kwDomain
    case kwSubset
    case kwUnion
    case kwExcept
    case kwUnchanged
    case kwEnabled
    case kwWf // WF_
    case kwSf // SF_

    // Logical & Quantifier operators
    case land       // /\
    case lor        // \/
    case lnot       // ~, \lnot, \neg
    case implies    // =>
    case equiv      // <=>
    case forall     // \A, \forall
    case exists     // \E, \exists

    // Set operators
    case opIn       // \in
    case opNotIn    // \notin
    case opSubseteq // \subseteq
    case opCup      // \cup, \union
    case opCap      // \cap, \intersect
    case opBackslash // \
    case opDotDot   // ..
    case opCartesian // \X, \times

    // Arithmetic & Comparison
    case plus       // +
    case minus      // -
    case star       // *
    case div        // \div
    case percent    // %
    case caret      // ^
    case eq         // =
    case defEq      // ==
    case neq        // /=, #
    case lt         // <
    case lte        // <=, =<, \leq
    case gt         // >
    case gte        // >=, \geq

    // Sequence, Function, Temporal
    case lAngle     // <<
    case rAngle     // >>
    case concat     // \o, \circ
    case mapTo      // :>
    case merge      // @@
    case mapsTo     // |->
    case arrow      // ->
    case leftArrow  // <-
    case box        // []
    case diamond    // <>
    case leadsTo    // ~>
    case prime      // '

    // Delimiters & Punctuation
    case lParen     // (
    case rParen     // )
    case lBracket   // [
    case rBracket   // ]
    case lBrace     // {
    case rBrace     // }
    case comma      // ,
    case colon      // :
    case dot        // .
    case bang       // !
    case at         // @
    case underscore // _

    case eof
}

public struct TLAToken: Equatable, Sendable {
    public let kind: TLATokenKind
    public let text: String
    public let line: Int
    public let column: Int

    public init(kind: TLATokenKind, text: String, line: Int, column: Int) {
        self.kind = kind
        self.text = text
        self.line = line
        self.column = column
    }

    public func location(file: String?) -> SourceLocation {
        SourceLocation(file: file, line: line, column: column)
    }
}

/// Lexer for TLA+ modules with full column tracking for junction-list parsing.
public struct TLALexer: Sendable {
    private let source: [Character]
    private let fileName: String?

    public init(source: String, fileName: String? = nil) {
        self.source = Array(source)
        self.fileName = fileName
    }

    public func tokenize(moduleMode: Bool = true) throws -> [TLAToken] {
        var idx = 0
        var line = 1
        var col = 1
        let n = source.count

        func peek(_ offset: Int = 0) -> Character? {
            let p = idx + offset
            return p < n ? source[p] : nil
        }

        func advance() -> Character {
            let ch = source[idx]
            idx += 1
            if ch == "\n" {
                line += 1
                col = 1
            } else {
                col += 1
            }
            return ch
        }

        func isIdentStart(_ c: Character) -> Bool {
            c.isLetter || c == "_"
        }

        func isIdentCont(_ c: Character) -> Bool {
            c.isLetter || c.isNumber || c == "_"
        }

        func skipLineComment() {
            while let c = peek(), c != "\n" {
                _ = advance()
            }
        }

        func skipBlockComment(startLine: Int, startCol: Int) throws {
            // Already positioned at `(*`
            _ = advance(); _ = advance()
            var depth = 1
            while idx < n && depth > 0 {
                if peek() == "(" && peek(1) == "*" {
                    _ = advance(); _ = advance()
                    depth += 1
                } else if peek() == "*" && peek(1) == ")" {
                    _ = advance(); _ = advance()
                    depth -= 1
                } else {
                    _ = advance()
                }
            }
            if depth > 0 {
                throw SANYError("Unterminated block comment", location: SourceLocation(file: fileName, line: startLine, column: startCol))
            }
        }

        // In module mode, skip everything before `---- MODULE` if a module header exists.
        if moduleMode {
            if let headerStart = findModuleHeaderStart() {
                while idx < headerStart {
                    _ = advance()
                }
            }
        }

        var tokens: [TLAToken] = []

        while idx < n {
            guard let ch = peek() else { break }

            // Whitespace
            if ch.isWhitespace {
                _ = advance()
                continue
            }

            let startLine = line
            let startCol = col

            // Line comment `\*`
            if ch == "\\" && peek(1) == "*" {
                skipLineComment()
                continue
            }

            // Block comment `(* ... *)`
            if ch == "(" && peek(1) == "*" {
                try skipBlockComment(startLine: startLine, startCol: startCol)
                continue
            }

            // Module separator `----` (4+ dashes)
            if ch == "-" && peek(1) == "-" && peek(2) == "-" && peek(3) == "-" {
                while peek() == "-" { _ = advance() }
                continue
            }

            // Module footer `====` (4+ equals)
            if ch == "=" && peek(1) == "=" && peek(2) == "=" && peek(3) == "=" {
                if moduleMode {
                    break
                } else {
                    while peek() == "=" { _ = advance() }
                    continue
                }
            }

            // String literal
            if ch == "\"" {
                _ = advance()
                var str = ""
                var closed = false
                while let c = peek() {
                    if c == "\"" {
                        _ = advance()
                        closed = true
                        break
                    }
                    if c == "\\" {
                        _ = advance()
                        guard let esc = peek() else { break }
                        _ = advance()
                        switch esc {
                        case "n": str.append("\n")
                        case "t": str.append("\t")
                        case "r": str.append("\r")
                        case "\"": str.append("\"")
                        case "\\": str.append("\\")
                        default: str.append(esc)
                        }
                    } else {
                        str.append(advance())
                    }
                }
                if !closed {
                    throw SANYError("Unterminated string literal", location: SourceLocation(file: fileName, line: startLine, column: startCol))
                }
                tokens.append(TLAToken(kind: .string(str), text: "\"\(str)\"", line: startLine, column: startCol))
                continue
            }

            // Integer literal
            if ch.isNumber {
                var numStr = ""
                while let c = peek(), c.isNumber {
                    numStr.append(advance())
                }
                guard let val = Int(numStr) else {
                    throw SANYError("Invalid integer literal '\(numStr)'", location: SourceLocation(file: fileName, line: startLine, column: startCol))
                }
                tokens.append(TLAToken(kind: .int(val), text: numStr, line: startLine, column: startCol))
                continue
            }

            // Backslash operators: `/\`, `\/`, `\in`, `\A`, `\E`, `\div`, `\cup`, etc.
            if ch == "\\" {
                if peek(1) == "/" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .lor, text: "\\/", line: startLine, column: startCol))
                    continue
                }
                if let next = peek(1), next.isLetter {
                    _ = advance()
                    var word = ""
                    while let c = peek(), c.isLetter {
                        word.append(advance())
                    }
                    let text = "\\\(word)"
                    let kind: TLATokenKind
                    switch word {
                    case "A", "forall": kind = .forall
                    case "E", "exists": kind = .exists
                    case "in": kind = .opIn
                    case "notin": kind = .opNotIn
                    case "subseteq": kind = .opSubseteq
                    case "cup", "union": kind = .opCup
                    case "cap", "intersect": kind = .opCap
                    case "div": kind = .div
                    case "o", "circ": kind = .concat
                    case "X", "times": kind = .opCartesian
                    case "lnot", "neg": kind = .lnot
                    case "land": kind = .land
                    case "lor": kind = .lor
                    case "leq": kind = .lte
                    case "geq": kind = .gte
                    case "equiv": kind = .equiv
                    default:
                        throw SANYError("Unknown TLA+ operator '\(text)'", location: SourceLocation(file: fileName, line: startLine, column: startCol))
                    }
                    tokens.append(TLAToken(kind: kind, text: text, line: startLine, column: startCol))
                    continue
                }
                // Bare `\` (set difference)
                _ = advance()
                tokens.append(TLAToken(kind: .opBackslash, text: "\\", line: startLine, column: startCol))
                continue
            }

            // Multi-character punctuation/operators
            switch ch {
            case "/":
                if peek(1) == "\\" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .land, text: "/\\", line: startLine, column: startCol))
                    continue
                }
                if peek(1) == "=" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .neq, text: "/=", line: startLine, column: startCol))
                    continue
                }
            case "=":
                if peek(1) == "=" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .defEq, text: "==", line: startLine, column: startCol))
                    continue
                }
                if peek(1) == ">" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .implies, text: "=>", line: startLine, column: startCol))
                    continue
                }
                if peek(1) == "<" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .lte, text: "=<", line: startLine, column: startCol))
                    continue
                }
                _ = advance()
                tokens.append(TLAToken(kind: .eq, text: "=", line: startLine, column: startCol))
                continue
            case "<":
                if peek(1) == "=" && peek(2) == ">" {
                    _ = advance(); _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .equiv, text: "<=>", line: startLine, column: startCol))
                    continue
                }
                if peek(1) == "<" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .lAngle, text: "<<", line: startLine, column: startCol))
                    continue
                }
                if peek(1) == ">" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .diamond, text: "<>", line: startLine, column: startCol))
                    continue
                }
                if peek(1) == "=" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .lte, text: "<=", line: startLine, column: startCol))
                    continue
                }
                if peek(1) == "-" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .leftArrow, text: "<-", line: startLine, column: startCol))
                    continue
                }
                _ = advance()
                tokens.append(TLAToken(kind: .lt, text: "<", line: startLine, column: startCol))
                continue
            case ">":
                if peek(1) == ">" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .rAngle, text: ">>", line: startLine, column: startCol))
                    continue
                }
                if peek(1) == "=" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .gte, text: ">=", line: startLine, column: startCol))
                    continue
                }
                _ = advance()
                tokens.append(TLAToken(kind: .gt, text: ">", line: startLine, column: startCol))
                continue
            case "~":
                if peek(1) == ">" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .leadsTo, text: "~>", line: startLine, column: startCol))
                    continue
                }
                _ = advance()
                tokens.append(TLAToken(kind: .lnot, text: "~", line: startLine, column: startCol))
                continue
            case "|":
                if peek(1) == "-" && peek(2) == ">" {
                    _ = advance(); _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .mapsTo, text: "|->", line: startLine, column: startCol))
                    continue
                }
            case "-":
                if peek(1) == ">" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .arrow, text: "->", line: startLine, column: startCol))
                    continue
                }
                _ = advance()
                tokens.append(TLAToken(kind: .minus, text: "-", line: startLine, column: startCol))
                continue
            case "[":
                if peek(1) == "]" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .box, text: "[]", line: startLine, column: startCol))
                    continue
                }
                _ = advance()
                tokens.append(TLAToken(kind: .lBracket, text: "[", line: startLine, column: startCol))
                continue
            case "]":
                _ = advance()
                tokens.append(TLAToken(kind: .rBracket, text: "]", line: startLine, column: startCol))
                continue
            case ":":
                if peek(1) == ">" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .mapTo, text: ":>", line: startLine, column: startCol))
                    continue
                }
                _ = advance()
                tokens.append(TLAToken(kind: .colon, text: ":", line: startLine, column: startCol))
                continue
            case "@":
                if peek(1) == "@" {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .merge, text: "@@", line: startLine, column: startCol))
                    continue
                }
                _ = advance()
                tokens.append(TLAToken(kind: .at, text: "@", line: startLine, column: startCol))
                continue
            case ".":
                if peek(1) == "." {
                    _ = advance(); _ = advance()
                    tokens.append(TLAToken(kind: .opDotDot, text: "..", line: startLine, column: startCol))
                    continue
                }
                _ = advance()
                tokens.append(TLAToken(kind: .dot, text: ".", line: startLine, column: startCol))
                continue
            case "#":
                _ = advance()
                tokens.append(TLAToken(kind: .neq, text: "#", line: startLine, column: startCol))
                continue
            case "+":
                _ = advance(); tokens.append(TLAToken(kind: .plus, text: "+", line: startLine, column: startCol)); continue
            case "*":
                _ = advance(); tokens.append(TLAToken(kind: .star, text: "*", line: startLine, column: startCol)); continue
            case "%":
                _ = advance(); tokens.append(TLAToken(kind: .percent, text: "%", line: startLine, column: startCol)); continue
            case "^":
                _ = advance(); tokens.append(TLAToken(kind: .caret, text: "^", line: startLine, column: startCol)); continue
            case "'":
                _ = advance(); tokens.append(TLAToken(kind: .prime, text: "'", line: startLine, column: startCol)); continue
            case "(":
                _ = advance(); tokens.append(TLAToken(kind: .lParen, text: "(", line: startLine, column: startCol)); continue
            case ")":
                _ = advance(); tokens.append(TLAToken(kind: .rParen, text: ")", line: startLine, column: startCol)); continue
            case "{":
                _ = advance(); tokens.append(TLAToken(kind: .lBrace, text: "{", line: startLine, column: startCol)); continue
            case "}":
                _ = advance(); tokens.append(TLAToken(kind: .rBrace, text: "}", line: startLine, column: startCol)); continue
            case ",":
                _ = advance(); tokens.append(TLAToken(kind: .comma, text: ",", line: startLine, column: startCol)); continue
            case "!":
                _ = advance(); tokens.append(TLAToken(kind: .bang, text: "!", line: startLine, column: startCol)); continue
            default:
                break
            }

            // Bare underscore (e.g. `[Next]_vars` or `<<A>>_vars`)
            if ch == "_" {
                _ = advance()
                tokens.append(TLAToken(kind: .underscore, text: "_", line: startLine, column: startCol))
                continue
            }

            // Identifiers, Keywords, WF_ / SF_
            if isIdentStart(ch) {
                // Special case: `WF_` and `SF_` fairness operators followed by subscript
                if (ch == "W" || ch == "S") && peek(1) == "F" && peek(2) == "_" {
                    let prefix = "\(advance())\(advance())\(advance())"
                    let kind: TLATokenKind = prefix == "WF_" ? .kwWf : .kwSf
                    tokens.append(TLAToken(kind: kind, text: prefix, line: startLine, column: startCol))
                    continue
                }

                var ident = ""
                while let c = peek(), isIdentCont(c) {
                    ident.append(advance())
                }
                let kind = keywordOrIdent(ident)
                tokens.append(TLAToken(kind: kind, text: ident, line: startLine, column: startCol))
                continue
            }

            throw SANYError("Unexpected character '\(ch)'", location: SourceLocation(file: fileName, line: startLine, column: startCol))
        }

        tokens.append(TLAToken(kind: .eof, text: "", line: line, column: col))
        return tokens
    }

    private func findModuleHeaderStart() -> Int? {
        // Find `----` followed by optional spaces and `MODULE`
        let n = source.count
        var i = 0
        while i + 3 < n {
            if source[i] == "-" && source[i + 1] == "-" && source[i + 2] == "-" && source[i + 3] == "-" {
                var j = i + 4
                while j < n && source[j] == "-" { j += 1 }
                while j < n && (source[j] == " " || source[j] == "\t") { j += 1 }
                let target = Array("MODULE")
                if j + target.count <= n && Array(source[j..<(j + target.count)]) == target {
                    return i
                }
                i = j
            } else {
                i += 1
            }
        }
        return nil
    }

    private func keywordOrIdent(_ text: String) -> TLATokenKind {
        switch text {
        case "MODULE": return .kwModule
        case "EXTENDS": return .kwExtends
        case "CONSTANT", "CONSTANTS": return .kwConstants
        case "VARIABLE", "VARIABLES": return .kwVariables
        case "ASSUME", "ASSUMPTION", "AXIOM": return .kwAssume
        case "THEOREM", "LEMMA", "PROPOSITION", "COROLLARY": return .kwTheorem
        case "LOCAL": return .kwLocal
        case "INSTANCE": return .kwInstance
        case "WITH": return .kwWith
        case "TRUE": return .kwTrue
        case "FALSE": return .kwFalse
        case "BOOLEAN": return .kwBoolean
        case "IF": return .kwIf
        case "THEN": return .kwThen
        case "ELSE": return .kwElse
        case "CASE": return .kwCase
        case "OTHER": return .kwOther
        case "LET": return .kwLet
        case "IN": return .kwIn
        case "LAMBDA": return .kwLambda
        case "CHOOSE": return .kwChoose
        case "DOMAIN": return .kwDomain
        case "SUBSET": return .kwSubset
        case "UNION": return .kwUnion
        case "EXCEPT": return .kwExcept
        case "UNCHANGED": return .kwUnchanged
        case "ENABLED": return .kwEnabled
        default: return .ident(text)
        }
    }
}
