import SwiftFrontend
import Testing
import TLACore

@Suite("SwiftFrontend Parser & End-to-End Verification")
struct SwiftSpecParserTests {
    @Test("Parses top-level script style and catches invariant violation")
    func topLevelCounter() throws {
        let source = """
        var count = 0

        func increment() {
            count += 1
        }

        func small() -> Bool {
            count < 3
        }
        """

        let spec = try SwiftSpecParser().parse(source: source, fileName: "Counter.swift")
        #expect(spec.moduleName == "Counter")
        #expect(spec.variables.count == 1)
        #expect(spec.actions.count == 1)
        #expect(spec.invariants.count == 1)

        let result = ModelChecker().check(spec)
        guard case .invariantViolation(let inv, let trace, _) = result else {
            Issue.record("Expected violation, got \(result)")
            return
        }
        #expect(inv == "small")
        #expect(trace.count == 4)
    }

    @Test("Parses struct style with @domain, guards, and multiple invariants")
    func structBankTransfer() throws {
        let source = """
        struct BankTransfer {
            var alice = 100
            var bob = 100

            // @domain amount in [25, 50]
            mutating func transferToBob(amount: Int) {
                guard alice >= amount else { return }
                alice -= amount
                bob += amount
            }

            // @domain amount in [25, 50]
            mutating func transferToAlice(amount: Int) {
                guard bob >= amount else { return }
                bob -= amount
                alice += amount
            }

            func totalConserved() -> Bool {
                alice + bob == 200
            }

            func noOverdraft() -> Bool {
                alice >= 0 && bob >= 0
            }
        }
        """

        let spec = try SwiftSpecParser().parse(source: source, fileName: "Bank.swift")
        #expect(spec.moduleName == "BankTransfer")
        let result = ModelChecker().check(spec)
        #expect(result.isPassed)
        #expect(result.stats.distinctStates == 9) // 0, 25, 50, ..., 200

        let emitted = TLAEmitter().emit(spec)
        #expect(emitted.tlaSource.contains("\\E amount \\in {25, 50} :"))
        #expect(emitted.cfgSource.contains("INVARIANT totalConserved"))
        #expect(emitted.cfgSource.contains("INVARIANT noOverdraft"))
    }

    @Test("Catches lost-update bug in CoupleSync and verifies optimistic-lock fix")
    func coupleSyncBugAndFix() throws {
        let buggy = """
        enum Phase { case idle, editing, committed }

        struct CoupleSync {
            var serverValue = 0
            var serverVersion = 0
            var phaseA: Phase = .idle
            var baseA = 0
            var draftA = 0
            var phaseB: Phase = .idle
            var baseB = 0
            var draftB = 0
            var committed = 0

            mutating func startA() {
                guard phaseA == .idle else { return }
                baseA = serverVersion
                draftA = serverValue + 1
                phaseA = .editing
            }

            mutating func startB() {
                guard phaseB == .idle else { return }
                baseB = serverVersion
                draftB = serverValue + 1
                phaseB = .editing
            }

            mutating func commitA() {
                guard phaseA == .editing else { return }
                serverValue = draftA
                serverVersion += 1
                committed += 1
                phaseA = .committed
            }

            mutating func commitB() {
                guard phaseB == .editing else { return }
                serverValue = draftB
                serverVersion += 1
                committed += 1
                phaseB = .committed
            }

            func noLostUpdate() -> Bool {
                serverValue == committed
            }
        }
        """

        let buggySpec = try SwiftSpecParser().parse(source: buggy, fileName: "CoupleSync.swift")
        let buggyResult = ModelChecker().check(buggySpec)
        guard case .invariantViolation(let inv, let trace, _) = buggyResult else {
            Issue.record("Expected lost update violation, got \(buggyResult)")
            return
        }
        #expect(inv == "noLostUpdate")
        #expect(trace.count == 5) // Init + startA + startB + commitA + commitB

        // Now add optimistic version guard (and allow retry on conflict)
        let fixed = buggy
            .replacingOccurrences(
                of: "guard phaseA == .editing else { return }",
                with: "guard phaseA == .editing, baseA == serverVersion else { return }"
            )
            .replacingOccurrences(
                of: "guard phaseB == .editing else { return }",
                with: "guard phaseB == .editing, baseB == serverVersion else { return }"
            )

        let fixedSpec = try SwiftSpecParser().parse(source: fixed, fileName: "CoupleSyncFixed.swift")
        let fixedResult = ModelChecker().check(fixedSpec)
        #expect(fixedResult.isPassed)
    }

    @Test("Respects Swift operator precedence, helpers, quantifiers, and enum parameter domains")
    func precedenceHelpersQuantifiersAndEnums() throws {
        let source = """
        enum Role { case reader, writer }

        struct AccessControl {
            var active: Set<String> = Set()
            var score = 1 + 2 * 3

            mutating func enter(role: Role) {
                guard !active.contains(role) else { return }
                active.insert(role)
            }

            mutating func leave(role: Role) {
                guard active.contains(role) else { return }
                active.remove(role)
            }

            private func expectedScore() -> Int {
                7
            }

            func scoreIsExact() -> Bool {
                score == expectedScore() && Role.allCases.allSatisfy { r in r == .reader || r == .writer }
            }
        }
        """

        let spec = try SwiftSpecParser().parse(source: source, fileName: "AccessControl.swift")
        let result = ModelChecker().check(spec)
        #expect(result.isPassed)
        #expect(result.stats.distinctStates == 4) // 2^2 subsets of {reader, writer}
    }

    @Test("Supports inline choose(from:) nondeterministic branching and array mutations")
    func chooseAndArrayMutations() throws {
        let source = """
        var queue: [Int] = []

        func enqueue() {
            guard queue.count < 2 else { return }
            choose(from: 1...2) { item in
                queue.append(item)
            }
        }

        func dequeue() {
            guard !queue.isEmpty else { return }
            queue.removeFirst()
        }

        func bounded() -> Bool {
            queue.count <= 2 && queue.allSatisfy { $0 >= 1 && $0 <= 2 }
        }
        """

        let spec = try SwiftSpecParser().parse(source: source, fileName: "Queue.swift")
        let result = ModelChecker().check(spec)
        #expect(result.isPassed)
        #expect(result.stats.distinctStates == 7) // [], [1], [2], [1,1], [1,2], [2,1], [2,2]
    }

    @Test("Reports actionable diagnostic when Int parameter lacks @domain")
    func missingDomainDiagnostic() {
        let source = """
        var x = 0

        func add(amount: Int) {
            x += amount
        }
        """

        do {
            _ = try SwiftSpecParser().parse(source: source, fileName: "MissingDomain.swift")
            Issue.record("Expected FrontendError for missing @domain")
        } catch let error as FrontendError {
            #expect(error.description.contains("@domain amount in"))
            #expect(error.diagnostics.first?.location?.line == 3)
        } catch {
            Issue.record("Unexpected error: \(error)")
        }
    }
}
