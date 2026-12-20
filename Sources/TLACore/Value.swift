import Foundation

/// A canonical, deterministic runtime value in the TLA+ / Swift model checker.
public enum Value: Equatable, Hashable, Sendable, Comparable, CustomStringConvertible {
    case int(Int)
    case bool(Bool)
    case string(String)
    case null
    /// Stored sorted and deduplicated so equality, hashing, and formatting are deterministic.
    case set([Value])
    case sequence([Value])
    case record([String: Value])

    public static func makeSet(_ elements: some Sequence<Value>) -> Value {
        var unique: [Value] = []
        var seen = Set<Value>()
        for element in elements {
            if seen.insert(element).inserted {
                unique.append(element)
            }
        }
        unique.sort()
        return .set(unique)
    }

    private var sortTag: Int {
        switch self {
        case .null: return 0
        case .bool: return 1
        case .int: return 2
        case .string: return 3
        case .sequence: return 4
        case .set: return 5
        case .record: return 6
        }
    }

    public static func < (lhs: Value, rhs: Value) -> Bool {
        if lhs.sortTag != rhs.sortTag {
            return lhs.sortTag < rhs.sortTag
        }
        switch (lhs, rhs) {
        case (.null, .null):
            return false
        case (.bool(let a), .bool(let b)):
            return !a && b
        case (.int(let a), .int(let b)):
            return a < b
        case (.string(let a), .string(let b)):
            return a < b
        case (.sequence(let a), .sequence(let b)), (.set(let a), .set(let b)):
            for (x, y) in zip(a, b) where x != y {
                return x < y
            }
            return a.count < b.count
        case (.record(let a), .record(let b)):
            let aPairs = a.sorted { $0.key < $1.key }
            let bPairs = b.sorted { $0.key < $1.key }
            for ((ak, av), (bk, bv)) in zip(aPairs, bPairs) {
                if ak != bk { return ak < bk }
                if av != bv { return av < bv }
            }
            return aPairs.count < bPairs.count
        default:
            return false
        }
    }

    public var description: String {
        switch self {
        case .int(let v):
            return String(v)
        case .bool(let v):
            return v ? "true" : "false"
        case .string(let s):
            return "\"\(s)\""
        case .null:
            return "nil"
        case .set(let items):
            return "{\(items.map(\.description).joined(separator: ", "))}"
        case .sequence(let items):
            return "[\(items.map(\.description).joined(separator: ", "))]"
        case .record(let fields):
            if fields.isEmpty { return "[:]" }
            let inner = fields
                .sorted { $0.key < $1.key }
                .map { "\($0.key): \($0.value)" }
                .joined(separator: ", ")
            return "[\(inner)]"
        }
    }

    public func toJSONObject() -> Any {
        switch self {
        case .int(let v): return v
        case .bool(let v): return v
        case .string(let s): return s
        case .null: return NSNull()
        case .set(let items): return items.map { $0.toJSONObject() }
        case .sequence(let items): return items.map { $0.toJSONObject() }
        case .record(let fields):
            var dict: [String: Any] = [:]
            for (k, v) in fields {
                dict[k] = v.toJSONObject()
            }
            return dict
        }
    }
}

/// A complete assignment of all state variables in a spec.
public struct State: Equatable, Hashable, Sendable, CustomStringConvertible {
    public var values: [String: Value]

    public init(_ values: [String: Value] = [:]) {
        self.values = values
    }

    public subscript(_ name: String) -> Value? {
        get { values[name] }
        set { values[name] = newValue }
    }

    public var sortedKeys: [String] {
        values.keys.sorted()
    }

    public func changedVariables(from previous: State) -> [(name: String, old: Value?, new: Value?)] {
        let allKeys = Set(values.keys).union(previous.values.keys).sorted()
        return allKeys.compactMap { key in
            let oldVal = previous.values[key]
            let newVal = values[key]
            return oldVal == newVal ? nil : (key, oldVal, newVal)
        }
    }

    public var description: String {
        let pairs = sortedKeys.compactMap { key -> String? in
            guard let val = values[key] else { return nil }
            return "\(key) = \(val)"
        }
        return "{ \(pairs.joined(separator: ", ")) }"
    }
}
