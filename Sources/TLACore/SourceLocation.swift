import Foundation

public struct SourceLocation: Equatable, Hashable, Sendable, Codable, CustomStringConvertible {
    public let file: String?
    public let line: Int
    public let column: Int

    public init(file: String? = nil, line: Int, column: Int) {
        self.file = file
        self.line = line
        self.column = column
    }

    public var description: String {
        if let file {
            return "\(file):\(line):\(column)"
        }
        return "\(line):\(column)"
    }
}
