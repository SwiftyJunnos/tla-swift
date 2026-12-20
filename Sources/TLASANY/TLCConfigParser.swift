import Foundation
import TLACore

/// Parses TLC `.cfg` files (SPECIFICATION, INIT, NEXT, INVARIANT, PROPERTY, CONSTANTS, CHECK_DEADLOCK, etc.).
public struct TLCConfigParser: Sendable {
    public init() {}

    public func parse(source: String, fileName: String? = nil) throws -> TLCConfig {
        let tokens = try TLALexer(source: source, fileName: fileName).tokenize(moduleMode: false)
        var config = TLCConfig()
        var pos = 0

        func current() -> TLAToken {
            pos < tokens.count ? tokens[pos] : tokens.last!
        }

        func peek(_ offset: Int = 1) -> TLAToken {
            let p = pos + offset
            return p < tokens.count ? tokens[p] : tokens.last!
        }

        @discardableResult
        func advance() -> TLAToken {
            let t = current()
            if pos < tokens.count - 1 { pos += 1 }
            return t
        }

        func isSectionKeyword(_ tok: TLAToken) -> Bool {
            guard case .ident(let w) = tok.kind else {
                return tok.kind == .kwConstants || tok.kind == .eof
            }
            switch w {
            case "SPECIFICATION", "INIT", "NEXT",
                 "INVARIANT", "INVARIANTS",
                 "PROPERTY", "PROPERTIES",
                 "CONSTRAINT", "CONSTRAINTS",
                 "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS",
                 "CHECK_DEADLOCK", "SYMMETRY", "VIEW", "ALIAS", "POSTCONDITION":
                return true
            default:
                return false
            }
        }

        func parseValue() throws -> TLAValue {
            let tok = current()
            switch tok.kind {
            case .int(let n):
                _ = advance()
                return .int(n)
            case .minus:
                _ = advance()
                guard case .int(let n) = current().kind else {
                    throw SANYError("Expected integer after '-' in .cfg", location: current().location(file: fileName))
                }
                _ = advance()
                return .int(-n)
            case .kwTrue:
                _ = advance()
                return .bool(true)
            case .kwFalse:
                _ = advance()
                return .bool(false)
            case .string(let s):
                _ = advance()
                return .string(s)
            case .ident(let name):
                _ = advance()
                return .modelValue(name)
            case .lBrace:
                _ = advance()
                var items: [TLAValue] = []
                if current().kind != .rBrace {
                    items.append(try parseValue())
                    while current().kind == .comma {
                        _ = advance()
                        items.append(try parseValue())
                    }
                }
                guard current().kind == .rBrace else {
                    throw SANYError("Expected '}' in .cfg set literal", location: current().location(file: fileName))
                }
                _ = advance()
                return TLAValue.makeSet(items)
            case .lAngle:
                _ = advance()
                var items: [TLAValue] = []
                if current().kind != .rAngle {
                    items.append(try parseValue())
                    while current().kind == .comma {
                        _ = advance()
                        items.append(try parseValue())
                    }
                }
                guard current().kind == .rAngle else {
                    throw SANYError("Expected '>>' in .cfg tuple literal", location: current().location(file: fileName))
                }
                _ = advance()
                return .tuple(items)
            default:
                throw SANYError("Unexpected token '\(tok.text)' in .cfg value", location: tok.location(file: fileName))
            }
        }

        while current().kind != .eof {
            let tok = advance()

            if tok.kind == .kwConstants {
                // Parse one or more `Name = Value` or `Name <- Op` entries
                while !isSectionKeyword(current()) {
                    guard case .ident(let name) = current().kind else {
                        throw SANYError("Expected constant name in .cfg", location: current().location(file: fileName))
                    }
                    _ = advance()
                    if current().kind == .eq {
                        _ = advance()
                        let val = try parseValue()
                        config.constants[name] = .value(val)
                    } else if current().kind == .leftArrow {
                        _ = advance()
                        guard case .ident(let replacement) = current().kind else {
                            throw SANYError("Expected operator name after '<-' in .cfg", location: current().location(file: fileName))
                        }
                        _ = advance()
                        config.constants[name] = .operatorOverride(replacement)
                    } else {
                        // Bare model value declaration `CONSTANT c` -> c = modelValue("c")
                        config.constants[name] = .value(.modelValue(name))
                    }
                }
                continue
            }

            guard case .ident(let keyword) = tok.kind else {
                throw SANYError("Unexpected token '\(tok.text)' in .cfg", location: tok.location(file: fileName))
            }

            switch keyword {
            case "SPECIFICATION":
                guard case .ident(let name) = current().kind else {
                    throw SANYError("Expected specification name after SPECIFICATION", location: current().location(file: fileName))
                }
                config.specification = name
                _ = advance()

            case "INIT":
                guard case .ident(let name) = current().kind else {
                    throw SANYError("Expected init operator name after INIT", location: current().location(file: fileName))
                }
                config.initName = name
                _ = advance()

            case "NEXT":
                guard case .ident(let name) = current().kind else {
                    throw SANYError("Expected next operator name after NEXT", location: current().location(file: fileName))
                }
                config.nextName = name
                _ = advance()

            case "INVARIANT", "INVARIANTS":
                while !isSectionKeyword(current()) {
                    guard case .ident(let name) = current().kind else {
                        throw SANYError("Expected invariant name", location: current().location(file: fileName))
                    }
                    config.invariants.append(name)
                    _ = advance()
                }

            case "PROPERTY", "PROPERTIES":
                while !isSectionKeyword(current()) {
                    guard case .ident(let name) = current().kind else {
                        throw SANYError("Expected property name", location: current().location(file: fileName))
                    }
                    config.properties.append(name)
                    _ = advance()
                }

            case "CONSTRAINT", "CONSTRAINTS":
                while !isSectionKeyword(current()) {
                    guard case .ident(let name) = current().kind else {
                        throw SANYError("Expected constraint name", location: current().location(file: fileName))
                    }
                    config.constraints.append(name)
                    _ = advance()
                }

            case "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS":
                while !isSectionKeyword(current()) {
                    guard case .ident(let name) = current().kind else {
                        throw SANYError("Expected action constraint name", location: current().location(file: fileName))
                    }
                    config.actionConstraints.append(name)
                    _ = advance()
                }

            case "CHECK_DEADLOCK":
                if current().kind == .kwTrue {
                    config.checkDeadlock = true
                    _ = advance()
                } else if current().kind == .kwFalse {
                    config.checkDeadlock = false
                    _ = advance()
                } else {
                    throw SANYError("Expected TRUE or FALSE after CHECK_DEADLOCK", location: current().location(file: fileName))
                }

            case "SYMMETRY", "VIEW", "ALIAS", "POSTCONDITION":
                // Parse and ignore for now
                while !isSectionKeyword(current()) {
                    _ = advance()
                }

            default:
                throw SANYError("Unknown .cfg directive '\(keyword)'", location: tok.location(file: fileName))
            }
        }

        return config
    }
}
