import Testing
import TLACore

@Suite("TLACore ModelChecker & Emitter")
struct ModelCheckerTests {
    @Test("Counter finds shortest 3-step counterexample")
    func counterViolation() {
        let spec = Spec(
            moduleName: "Counter",
            variables: [StateVar(name: "count", initial: .literal(.int(0)))],
            actions: [
                Action(name: "increment", body: [
                    .assign(target: .variable("count"), value: .binary(.add, .variable("count"), .literal(.int(1))))
                ])
            ],
            invariants: [
                Invariant(name: "small", body: .binary(.lt, .variable("count"), .literal(.int(3))))
            ]
        )

        let result = ModelChecker().check(spec)
        guard case .invariantViolation(let name, let trace, _) = result else {
            Issue.record("Expected invariant violation, got \(result)")
            return
        }
        #expect(name == "small")
        #expect(trace.count == 4) // Init + 3 steps
        #expect(trace.first?.state["count"] == .int(0))
        #expect(trace.last?.state["count"] == .int(3))
        #expect(trace.last?.action == "increment")
    }

    @Test("BFS finds shortest counterexample across parameterized actions")
    func bfsFindsShortestTrace() {
        // Reaching >= 10: incrementBy(1) takes 10 steps, incrementBy(5) takes 2 steps.
        let spec = Spec(
            moduleName: "FastReach",
            variables: [StateVar(name: "x", initial: .literal(.int(0)))],
            actions: [
                Action(
                    name: "add",
                    params: [ActionParam(name: "step", domain: .seqLiteral([.literal(.int(1)), .literal(.int(5))]))],
                    body: [
                        .assign(target: .variable("x"), value: .binary(.add, .variable("x"), .variable("step")))
                    ]
                )
            ],
            invariants: [
                Invariant(name: "belowTen", body: .binary(.lt, .variable("x"), .literal(.int(10))))
            ]
        )

        let result = ModelChecker().check(spec)
        guard case .invariantViolation(_, let trace, _) = result else {
            Issue.record("Expected violation, got \(result)")
            return
        }
        #expect(trace.count == 3) // Init(0) -> add(step: 5)(5) -> add(step: 5)(10)
        #expect(trace[1].action == "add(step: 5)")
        #expect(trace[2].action == "add(step: 5)")
    }

    @Test("Violation on initial state reports 0-step trace")
    func initialStateViolation() {
        let spec = Spec(
            moduleName: "BadInit",
            variables: [StateVar(name: "x", initial: .literal(.int(-1)))],
            actions: [],
            invariants: [Invariant(name: "nonNegative", body: .binary(.gte, .variable("x"), .literal(.int(0))))]
        )

        let result = ModelChecker().check(spec)
        guard case .invariantViolation(let inv, let trace, _) = result else {
            Issue.record("Expected initial violation, got \(result)")
            return
        }
        #expect(inv == "nonNegative")
        #expect(trace.count == 1)
        #expect(trace[0].action == nil)
    }

    @Test("Deadlock detection reports terminal state when enabled")
    func deadlockDetection() {
        let spec = Spec(
            moduleName: "Bounded",
            variables: [StateVar(name: "n", initial: .literal(.int(0)))],
            actions: [
                Action(name: "step", body: [
                    .guardStmt(condition: .binary(.lt, .variable("n"), .literal(.int(2)))),
                    .assign(target: .variable("n"), value: .binary(.add, .variable("n"), .literal(.int(1)))),
                ])
            ],
            invariants: []
        )

        let withoutDeadlock = ModelChecker().check(spec, options: CheckOptions(checkDeadlock: false))
        #expect(withoutDeadlock.isPassed)
        #expect(withoutDeadlock.stats.distinctStates == 3)

        let withDeadlock = ModelChecker().check(spec, options: CheckOptions(checkDeadlock: true))
        guard case .deadlock(let trace, _) = withDeadlock else {
            Issue.record("Expected deadlock, got \(withDeadlock)")
            return
        }
        #expect(trace.last?.state["n"] == .int(2))
    }

    @Test("Limit reached respects maxStates bound")
    func maxStatesBound() {
        let spec = Spec(
            moduleName: "Unbounded",
            variables: [StateVar(name: "n", initial: .literal(.int(0)))],
            actions: [
                Action(name: "inc", body: [
                    .assign(target: .variable("n"), value: .binary(.add, .variable("n"), .literal(.int(1))))
                ])
            ],
            invariants: []
        )

        let result = ModelChecker().check(spec, options: CheckOptions(maxStates: 10, maxDepth: 1000))
        guard case .limitReached(.maxStates(10), let stats) = result else {
            Issue.record("Expected maxStates limit, got \(result)")
            return
        }
        #expect(stats.distinctStates == 10)
    }

    @Test("Sets, records, quantifiers, and nested subscript updates evaluate deterministically")
    func collectionsAndQuantifiers() {
        let spec = Spec(
            moduleName: "Ledger",
            variables: [
                StateVar(name: "balances", initial: .recordLiteral([
                    ("alice", .literal(.int(2))),
                    ("bob", .literal(.int(2))),
                ]))
            ],
            actions: [
                Action(name: "pay", body: [
                    .guardStmt(condition: .binary(.gt, .subscriptAccess(.variable("balances"), .literal(.string("alice"))), .literal(.int(0)))),
                    .assign(
                        target: .subscriptIndex(.variable("balances"), .literal(.string("alice"))),
                        value: .binary(.sub, .subscriptAccess(.variable("balances"), .literal(.string("alice"))), .literal(.int(1)))
                    ),
                    .assign(
                        target: .subscriptIndex(.variable("balances"), .literal(.string("bob"))),
                        value: .binary(.add, .subscriptAccess(.variable("balances"), .literal(.string("bob"))), .literal(.int(1)))
                    ),
                ])
            ],
            invariants: [
                Invariant(
                    name: "allNonNegative",
                    body: .quantifier(
                        .forall,
                        variable: "k",
                        domain: .memberAccess(.variable("balances"), "keys"),
                        body: .binary(.gte, .subscriptAccess(.variable("balances"), .variable("k")), .literal(.int(0)))
                    )
                )
            ]
        )

        let result = ModelChecker().check(spec)
        #expect(result.isPassed)
        #expect(result.stats.distinctStates == 3)
    }

    @Test("TLAEmitter generates TLC-compatible module and cfg")
    func tlaEmitterOutput() {
        let spec = Spec(
            moduleName: "Bank",
            variables: [
                StateVar(name: "alice", initial: .literal(.int(100))),
                StateVar(name: "bob", initial: .literal(.int(100))),
            ],
            actions: [
                Action(
                    name: "transfer",
                    params: [ActionParam(name: "amt", domain: .setLiteral([.literal(.int(10)), .literal(.int(20))]))],
                    body: [
                        .guardStmt(condition: .binary(.gte, .variable("alice"), .variable("amt"))),
                        .assign(target: .variable("alice"), value: .binary(.sub, .variable("alice"), .variable("amt"))),
                        .assign(target: .variable("bob"), value: .binary(.add, .variable("bob"), .variable("amt"))),
                    ]
                )
            ],
            invariants: [
                Invariant(name: "conserved", body: .binary(.eq, .binary(.add, .variable("alice"), .variable("bob")), .literal(.int(200))))
            ]
        )

        let emitted = TLAEmitter().emit(spec)
        #expect(emitted.tlaSource.contains("---- MODULE Bank ----"))
        #expect(emitted.tlaSource.contains("VARIABLES alice, bob"))
        #expect(emitted.tlaSource.contains("\\E amt \\in {10, 20} :"))
        #expect(emitted.tlaSource.contains("alice' = (alice - amt)"))
        #expect(emitted.tlaSource.contains("bob' = (bob + amt)"))
        #expect(emitted.tlaSource.contains("conserved == ((alice + bob) = 200)"))
        #expect(emitted.cfgSource.contains("INIT Init"))
        #expect(emitted.cfgSource.contains("NEXT Next"))
        #expect(emitted.cfgSource.contains("INVARIANT conserved"))
    }
}
