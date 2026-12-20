import Foundation

/// A canonical, deterministic TLA+ runtime value matching TLC semantics.
///
/// Design note:
/// - In TLA+, records (`[a |-> 1]`) are functions whose domain is a set of strings.
/// - Sequences (`<<10, 20>>`) are 1-indexed functions whose domain is `1..n`.
///   We keep `.tuple([TLAValue])` as an optimized representation for sequences while
///   providing unified `domain` / `apply` / `except` helpers across `.tuple` and `.function`.
/// - Sets are stored sorted and deduplicated for deterministic hashing, equality, and output.
public enum TLAValue: Equatable, Hashable, Sendable, Comparable, CustomStringConvertible {
    case int(Int)
    case bool(Bool)
    case string(String)
    /// Uninterpreted TLC model value (e.g. `r1`, `r2` from `CONSTANTS RM = {r1, r2}`).
    case modelValue(String)
    /// Canonical sorted deduplicated set.
    case set([TLAValue])
    /// 1-indexed TLA+ sequence / tuple `<<e1, e2, ...>>`.
    case tuple([TLAValue])
    /// Canonical sorted mapping `[(key, value)]` representing TLA+ functions and records.
    case function([Entry])

    public struct Entry: Equatable, Hashable, Sendable, Comparable {
        public let key: TLAValue
        public let value: TLAValue

        public init(key: TLAValue, value: TLAValue) {
            self.key = key
            self.value = value
        }

        public static func < (lhs: Entry, rhs: Entry) -> Bool {
            if lhs.key != rhs.key { return lhs.key < rhs.key }
            return lhs.value < rhs.value
        }
    }

    public static func makeSet(_ elements: some Sequence<TLAValue>) -> TLAValue {
        var unique: [TLAValue] = []
        var seen = Set<TLAValue>()
        for el in elements {
            if seen.insert(el).inserted {
                unique.append(el)
            }
        }
        unique.sort()
        return .set(unique)
    }

    public static func makeFunction(_ pairs: some Sequence<(TLAValue, TLAValue)>) -> TLAValue {
        var dict: [TLAValue: TLAValue] = [:]
        for (k, v) in pairs {
            dict[k] = v
        }
        let sorted = dict.map { Entry(key: $0.key, value: $0.value) }.sorted { $0.key < $1.key }
        return .function(sorted)
    }

    public static func makeRecord(_ fields: some Sequence<(String, TLAValue)>) -> TLAValue {
        makeFunction(fields.map { (.string($0.0), $0.1) })
    }

    /// Returns `true` if this function has exclusively string keys (a TLA+ record).
    public var isRecord: Bool {
        guard case .function(let entries) = self, !entries.isEmpty else { return false }
        return entries.allSatisfy {
            if case .string = $0.key { return true }
            return false
        }
    }

    /// TLA+ `DOMAIN f` for both functions/records and 1-indexed tuples.
    public var domain: TLAValue? {
        switch self {
        case .function(let entries):
            return TLAValue.makeSet(entries.map(\.key))
        case .tuple(let items):
            if items.isEmpty { return .set([]) }
            return .set((1...items.count).map { .int($0) })
        default:
            return nil
        }
    }

    /// TLA+ function application `f[key]` (1-indexed for tuples).
    public func applying(_ key: TLAValue) -> TLAValue? {
        switch self {
        case .function(let entries):
            // Binary search since entries are sorted by key
            var lo = 0
            var hi = entries.count - 1
            while lo <= hi {
                let mid = (lo + hi) / 2
                let k = entries[mid].key
                if k == key { return entries[mid].value }
                if k < key { lo = mid + 1 } else { hi = mid - 1 }
            }
            return nil
        case .tuple(let items):
            guard case .int(let idx) = key, idx >= 1, idx <= items.count else {
                return nil
            }
            return items[idx - 1]
        default:
            return nil
        }
    }

    /// Returns a new function/tuple with `key` updated to `newValue` (must be in `DOMAIN`).
    public func updating(key: TLAValue, to newValue: TLAValue) -> TLAValue? {
        switch self {
        case .function(var entries):
            for i in entries.indices where entries[i].key == key {
                entries[i] = Entry(key: key, value: newValue)
                return .function(entries)
            }
            return nil
        case .tuple(var items):
            guard case .int(let idx) = key, idx >= 1, idx <= items.count else {
                return nil
            }
            items[idx - 1] = newValue
            return .tuple(items)
        default:
            return nil
        }
    }

    /// Converts `.tuple` to `.function` entries if needed for uniform merging (`@@`).
    public func asFunctionEntries() -> [Entry]? {
        switch self {
        case .function(let entries):
            return entries
        case .tuple(let items):
            return items.enumerated().map { Entry(key: .int($0.offset + 1), value: $0.element) }
        default:
            return nil
        }
    }

    private var sortTag: Int {
        switch self {
        case .bool: return 0
        case .int: return 1
        case .string: return 2
        case .modelValue: return 3
        case .tuple: return 4
        case .set: return 5
        case .function: return 6
        }
    }

    public static func < (lhs: TLAValue, rhs: TLAValue) -> Bool {
        if lhs.sortTag != rhs.sortTag {
            return lhs.sortTag < rhs.sortTag
        }
        switch (lhs, rhs) {
        case (.bool(let a), .bool(let b)):
            return !a && b
        case (.int(let a), .int(let b)):
            return a < b
        case (.string(let a), .string(let b)):
            return a < b
        case (.modelValue(let a), .modelValue(let b)):
            return a < b
        case (.tuple(let a), .tuple(let b)), (.set(let a), .set(let b)):
            for (x, y) in zip(a, b) where x != y {
                return x < y
            }
            return a.count < b.count
        case (.function(let a), .function(let b)):
            for (x, y) in zip(a, b) where x != y {
                return x < y
            }
            return a.count < b.count
        default:
            return false
        }
    }

    public var description: String {
        switch self {
        case .int(let v):
            return String(v)
        case .bool(let v):
            return v ? "TRUE" : "FALSE"
        case .string(let s):
            return "\"\(s)\""
        case .modelValue(let m):
            return m
        case .set(let items):
            return "{\(items.map(\.description).joined(separator: ", "))}"
        case .tuple(let items):
            return "<<\(items.map(\.description).joined(separator: ", "))>>"
        case .function(let entries):
            if entries.isEmpty { return "<<>>" }
            if isRecord {
                let inner = entries.map { entry -> String in
                    if case .string(let field) = entry.key {
                        return "\(field) |-> \(entry.value)"
                    }
                    return "\(entry.key) :> \(entry.value)"
                }.joined(separator: ", ")
                return "[\(inner)]"
            }
            let inner = entries.map { "\($0.key) :> \($0.value)" }.joined(separator: " @@ ")
            return "(\(inner))"
        }
    }

    public func toJSONObject() -> Any {
        switch self {
        case .int(let v): return v
        case .bool(let v): return v
        case .string(let s): return s
        case .modelValue(let m): return m
        case .set(let items): return items.map { $0.toJSONObject() }
        case .tuple(let items): return items.map { $0.toJSONObject() }
        case .function(let entries):
            var dict: [String: Any] = [:]
            for e in entries {
                let keyStr: String
                if case .string(let s) = e.key {
                    keyStr = s
                } else {
                    keyStr = e.key.description
                }
                dict[keyStr] = e.value.toJSONObject()
            }
            return dict
        }
    }
}

/// A complete TLC state mapping variable names to canonical `TLAValue`s.
public struct TLAState: Equatable, Hashable, Sendable, CustomStringConvertible {
    public var values: [String: TLAValue]

    public init(_ values: [String: TLAValue] = [:]) {
        self.values = values
    }

    public subscript(_ name: String) -> TLAValue? {
        get { values[name] }
        set { values[name] = newValue }
    }

    public var sortedKeys: [String] {
        values.keys.sorted()
    }

    public func changedVariables(from previous: TLAState) -> [(name: String, old: TLAValue?, new: TLAValue?)] {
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
        return "/\\ " + pairs.joined(separator: " /\\ ")
    }
}
