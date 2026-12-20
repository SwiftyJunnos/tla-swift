import Foundation
import TLACore

public struct FrontendDiagnostic: Error, Equatable, Sendable, CustomStringConvertible {
    public let message: String
    public let location: SourceLocation?

    public init(message: String, location: SourceLocation? = nil) {
        self.message = message
        self.location = location
    }

    public var description: String {
        if let location {
            return "\(location): error: \(message)"
        }
        return "error: \(message)"
    }
}

public struct FrontendError: Error, Equatable, Sendable, CustomStringConvertible {
    public let diagnostics: [FrontendDiagnostic]

    public init(_ diagnostics: [FrontendDiagnostic]) {
        self.diagnostics = diagnostics
    }

    public init(_ message: String, location: SourceLocation? = nil) {
        self.diagnostics = [FrontendDiagnostic(message: message, location: location)]
    }

    public var description: String {
        diagnostics.map(\.description).joined(separator: "\n")
    }
}
