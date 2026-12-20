// Two-device concurrent edit race condition (lost update bug).
// Device A and Device B both read the current server version, edit locally,
// and push without optimistic version checks.
// Expected: FAIL — `noLostUpdate` is violated when both commit concurrently!

enum DevicePhase {
    case idle
    case editing
    case committed
}

struct CoupleSyncBug {
    var serverValue = 0
    var serverVersion = 0

    var phaseA: DevicePhase = .idle
    var baseA = 0
    var draftA = 0

    var phaseB: DevicePhase = .idle
    var baseB = 0
    var draftB = 0

    var totalCommittedEdits = 0

    mutating func startEditA() {
        guard phaseA == .idle else { return }
        baseA = serverVersion
        draftA = serverValue + 1
        phaseA = .editing
    }

    mutating func startEditB() {
        guard phaseB == .idle else { return }
        baseB = serverVersion
        draftB = serverValue + 1
        phaseB = .editing
    }

    // Bug: missing `guard baseA == serverVersion else { return }` optimistic lock!
    mutating func commitA() {
        guard phaseA == .editing else { return }
        serverValue = draftA
        serverVersion += 1
        totalCommittedEdits += 1
        phaseA = .committed
    }

    // Bug: missing `guard baseB == serverVersion else { return }` optimistic lock!
    mutating func commitB() {
        guard phaseB == .editing else { return }
        serverValue = draftB
        serverVersion += 1
        totalCommittedEdits += 1
        phaseB = .committed
    }

    func noLostUpdate() -> Bool {
        serverValue == totalCommittedEdits
    }
}
