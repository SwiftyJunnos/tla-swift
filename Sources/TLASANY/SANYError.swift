import Foundation
import TLACore

public struct SANYError: Error, Equatable, Sendable, CustomStringConvertible {
    public let message: String
    public let location: SourceLocation?

    public init(_ message: String, location: SourceLocation? = nil) {
        self.message = message
        self.location = location
    }

    public var description: String {
        if let location {
            return "\(location): SANY error: \(message)"
        }
        return "SANY error: \(message)"
    }
}
