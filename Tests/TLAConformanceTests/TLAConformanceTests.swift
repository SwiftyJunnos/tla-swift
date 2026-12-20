import SwiftFrontend
import Testing
import TLACore
import TLASANY

@Suite("Official TLA+ / TLC Conformance Suite")
struct TLAConformanceTests {

    private func runTLC(
        tla: String,
        cfg: String,
        options: TLCOptions = TLCOptions()
    ) throws -> TLCResult {
        let module = try TLAParser().parseModule(source: tla)
        let config = try TLCConfigParser().parse(source: cfg)
        return TLCEngine().check(module: module, config: config, options: options)
    }

    // MARK: - 1. DieHard (Lamport's classic puzzle)

    @Test("DieHard: 16 reachable states under TypeOK, shortest 6-step solution to big = 4")
    func dieHardConformance() throws {
        let tla = #"""
        ---- MODULE DieHard ----
        EXTENDS Integers
        VARIABLES big, small

        TypeOK == /\ small \in 0..3
                  /\ big \in 0..5

        Init == /\ big = 0
                /\ small = 0

        FillSmall == /\ small' = 3 /\ UNCHANGED big
        FillBig == /\ big' = 5 /\ UNCHANGED small
        EmptySmall == /\ small' = 0 /\ UNCHANGED big
        EmptyBig == /\ big' = 0 /\ UNCHANGED small

        Min(m, n) == IF m < n THEN m ELSE n

        SmallToBig ==
            LET poured == Min(big + small, 5) - big
            IN /\ big' = big + poured
               /\ small' = small - poured

        BigToSmall ==
            LET poured == Min(big + small, 3) - small
            IN /\ big' = big - poured
               /\ small' = small + poured

        Next == \/ FillSmall \/ FillBig \/ EmptySmall \/ EmptyBig \/ SmallToBig \/ BigToSmall
        NotSolved == big /= 4
        ====
        """#

        // Full state space check (TypeOK only): exact TLC count is 16 distinct states
        let full = try runTLC(tla: tla, cfg: "INIT Init\nNEXT Next\nINVARIANT TypeOK\n")
        #expect(full.isPassed)
        #expect(full.stats.distinctStates == 16)

        // Shortest counterexample to NotSolved: exact 6 steps ending at big = 4
        let solved = try runTLC(tla: tla, cfg: "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT NotSolved\n")
        guard case .invariantViolation(let inv, let trace, _) = solved else {
            Issue.record("Expected NotSolved violation, got \(solved)")
            return
        }
        #expect(inv == "NotSolved")
        #expect(trace.count == 7) // Step 0..6 (6 transitions)
        #expect(trace.last?.state["big"] == .int(4))
    }

    // MARK: - 2. HourClock (Multi-initial-state + Liveness with/without WF)

    @Test("HourClock: 12 initial states; []<>(hr = 12) fails without WF and passes with WF")
    func hourClockLiveness() throws {
        let tla = #"""
        ---- MODULE HourClock ----
        EXTENDS Integers
        VARIABLE hr

        HCini == hr \in 1..12
        HCnxt == hr' = IF hr /= 12 THEN hr + 1 ELSE 1

        SpecUnfair == HCini /\ [][HCnxt]_hr
        SpecFair == HCini /\ [][HCnxt]_hr /\ WF_hr(HCnxt)

        ReachesTwelve == []<>(hr = 12)
        ====
        """#

        // Without fairness: stuttering violates []<>(hr = 12)
        let unfair = try runTLC(tla: tla, cfg: "SPECIFICATION SpecUnfair\nINVARIANT HCini\nPROPERTY ReachesTwelve\n")
        guard case .propertyViolation(let prop, let trace, let loopStart, let stats) = unfair else {
            Issue.record("Expected liveness failure without fairness, got \(unfair)")
            return
        }
        #expect(prop == "ReachesTwelve")
        #expect(stats.distinctStates == 12)
        #expect(loopStart != nil)
        #expect(!trace.isEmpty)

        // With weak fairness: passes!
        let fair = try runTLC(tla: tla, cfg: "SPECIFICATION SpecFair\nINVARIANT HCini\nPROPERTY ReachesTwelve\n")
        #expect(fair.isPassed)
        #expect(fair.stats.distinctStates == 12)
    }

    // MARK: - 3. TwoPhase Commit (3 Resource Managers — exact TLC parity: 288 states)

    @Test("TwoPhase Commit (3 RMs): TPTypeOK & TCConsistent pass across exact 288 distinct states")
    func twoPhaseCommit3RMs() throws {
        let tla = #"""
        ---- MODULE TwoPhase ----
        EXTENDS FiniteSets
        CONSTANT RM
        VARIABLES rmState, tmState, tmPrepared, msgs

        Messages ==
            [type : {"Prepared"}, rm : RM] \cup [type : {"Commit", "Abort"}]

        TPTypeOK ==
            /\ rmState \in [RM -> {"working", "prepared", "committed", "aborted"}]
            /\ tmState \in {"init", "committed", "aborted"}
            /\ tmPrepared \subseteq RM
            /\ msgs \subseteq Messages

        TPInit ==
            /\ rmState = [r \in RM |-> "working"]
            /\ tmState = "init"
            /\ tmPrepared = {}
            /\ msgs = {}

        TMRcvPrepared(r) ==
            /\ tmState = "init"
            /\ [type |-> "Prepared", rm |-> r] \in msgs
            /\ tmPrepared' = tmPrepared \cup {r}
            /\ UNCHANGED <<rmState, tmState, msgs>>

        TMCommit ==
            /\ tmState = "init"
            /\ tmPrepared = RM
            /\ tmState' = "committed"
            /\ msgs' = msgs \cup {[type |-> "Commit"]}
            /\ UNCHANGED <<rmState, tmPrepared>>

        TMAbort ==
            /\ tmState = "init"
            /\ tmState' = "aborted"
            /\ msgs' = msgs \cup {[type |-> "Abort"]}
            /\ UNCHANGED <<rmState, tmPrepared>>

        RMPrepare(r) ==
            /\ rmState[r] = "working"
            /\ rmState' = [rmState EXCEPT ![r] = "prepared"]
            /\ msgs' = msgs \cup {[type |-> "Prepared", rm |-> r]}
            /\ UNCHANGED <<tmState, tmPrepared>>

        RMChooseToAbort(r) ==
            /\ rmState[r] = "working"
            /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
            /\ UNCHANGED <<tmState, tmPrepared, msgs>>

        RMRcvCommitMsg(r) ==
            /\ [type |-> "Commit"] \in msgs
            /\ rmState' = [rmState EXCEPT ![r] = "committed"]
            /\ UNCHANGED <<tmState, tmPrepared, msgs>>

        RMRcvAbortMsg(r) ==
            /\ [type |-> "Abort"] \in msgs
            /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
            /\ UNCHANGED <<tmState, tmPrepared, msgs>>

        TPNext ==
            \/ TMCommit
            \/ TMAbort
            \/ \E r \in RM :
                \/ TMRcvPrepared(r)
                \/ RMPrepare(r)
                \/ RMChooseToAbort(r)
                \/ RMRcvCommitMsg(r)
                \/ RMRcvAbortMsg(r)

        TCConsistent ==
            \A r1, r2 \in RM : ~(rmState[r1] = "aborted" /\ rmState[r2] = "committed")
        ====
        """#

        let cfg = """
        INIT TPInit
        NEXT TPNext
        CONSTANT RM = {r1, r2, r3}
        INVARIANT TPTypeOK
        INVARIANT TCConsistent
        CHECK_DEADLOCK FALSE
        """

        let result = try runTLC(tla: tla, cfg: cfg)
        #expect(result.isPassed)
        #expect(result.stats.distinctStates == 288)
    }

    // MARK: - 4. Peterson's Mutual Exclusion (Safety + ~> Starvation-Freedom under Universal WF)

    @Test("Peterson: MutualExclusion passes; StarvationFree (~>) fails without WF and passes with universal WF")
    func petersonMutexAndStarvationFreedom() throws {
        let tla = #"""
        ---- MODULE Peterson ----
        EXTENDS Integers
        VARIABLES flag, turn, pc

        vars == <<flag, turn, pc>>
        Proc == {0, 1}
        Other(i) == 1 - i

        Init ==
            /\ flag = [i \in Proc |-> FALSE]
            /\ turn = 0
            /\ pc = [i \in Proc |-> "idle"]

        SetFlag(i) ==
            /\ pc[i] = "idle"
            /\ flag' = [flag EXCEPT ![i] = TRUE]
            /\ pc' = [pc EXCEPT ![i] = "setTurn"]
            /\ UNCHANGED turn

        SetTurn(i) ==
            /\ pc[i] = "setTurn"
            /\ turn' = Other(i)
            /\ pc' = [pc EXCEPT ![i] = "wait"]
            /\ UNCHANGED flag

        EnterCS(i) ==
            /\ pc[i] = "wait"
            /\ (~flag[Other(i)] \/ turn = i)
            /\ pc' = [pc EXCEPT ![i] = "cs"]
            /\ UNCHANGED <<flag, turn>>

        ExitCS(i) ==
            /\ pc[i] = "cs"
            /\ flag' = [flag EXCEPT ![i] = FALSE]
            /\ pc' = [pc EXCEPT ![i] = "idle"]
            /\ UNCHANGED turn

        ProcStep(i) == SetFlag(i) \/ SetTurn(i) \/ EnterCS(i) \/ ExitCS(i)
        Next == \E i \in Proc : ProcStep(i)

        SpecUnfair == Init /\ [][Next]_vars
        SpecFair == Init /\ [][Next]_vars /\ \A i \in Proc : WF_vars(ProcStep(i))

        MutualExclusion == ~(pc[0] = "cs" /\ pc[1] = "cs")
        StarvationFree == \A i \in Proc : (pc[i] = "wait") ~> (pc[i] = "cs")
        ====
        """#

        let unfair = try runTLC(tla: tla, cfg: "SPECIFICATION SpecUnfair\nINVARIANT MutualExclusion\nPROPERTY StarvationFree\n")
        guard case .propertyViolation(let prop, _, let loopStart, _) = unfair else {
            Issue.record("Expected StarvationFree violation without fairness, got \(unfair)")
            return
        }
        #expect(prop == "StarvationFree")
        #expect(loopStart != nil)

        let fair = try runTLC(tla: tla, cfg: "SPECIFICATION SpecFair\nINVARIANT MutualExclusion\nPROPERTY StarvationFree\n")
        #expect(fair.isPassed)
    }

    // MARK: - 5. Weak Fairness vs Strong Fairness (Emerson-Lei Exactness Test)

    @Test("WF vs SF: intermittently enabled action fails under WF and passes under SF")
    func weakVsStrongFairness() throws {
        let tla = #"""
        ---- MODULE WfVsSf ----
        VARIABLES x, done
        vars == <<x, done>>

        Init == x = 0 /\ done = FALSE

        Flip ==
            /\ ~done
            /\ x' = 1 - x
            /\ UNCHANGED done

        Finish ==
            /\ ~done
            /\ x = 1
            /\ done' = TRUE
            /\ UNCHANGED x

        Next == Flip \/ Finish

        SpecWF == Init /\ [][Next]_vars /\ WF_vars(Flip) /\ WF_vars(Finish)
        SpecSF == Init /\ [][Next]_vars /\ WF_vars(Flip) /\ SF_vars(Finish)

        EventuallyDone == <>(done = TRUE)
        ====
        """#

        // Under WF, Flip can oscillate x = 0 <-> 1 forever so Finish is never continuously enabled
        let wf = try runTLC(tla: tla, cfg: "SPECIFICATION SpecWF\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n")
        guard case .propertyViolation(let prop, _, let loopStart, _) = wf else {
            Issue.record("Expected WF violation, got \(wf)")
            return
        }
        #expect(prop == "EventuallyDone")
        #expect(loopStart != nil)

        // Under SF, Finish is infinitely often enabled along the oscillation, so SF forces Finish to fire!
        let sf = try runTLC(tla: tla, cfg: "SPECIFICATION SpecSF\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n")
        #expect(sf.isPassed)
    }

    // MARK: - 6. Standard Modules & Core TLA+ Operators Conformance

    @Test("Standard modules (Integers, Sequences, FiniteSets, TLC, Bags) & core operators match TLC semantics")
    func standardModulesAndOperators() throws {
        let tla = #"""
        ---- MODULE StdOps ----
        EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
        VARIABLE ok

        IsEven(n) == n % 2 = 0
        LessEq(a, b) == a <= b

        Init == ok = TRUE
        Next == UNCHANGED ok

        MathOK ==
            /\ (-1) \div 2 = -1
            /\ (-1) % 2 = 1
            /\ 2 ^ 5 = 32

        SetsOK ==
            /\ Cardinality(SUBSET {1, 2, 3}) = 8
            /\ UNION {{1, 2}, {2, 3}} = {1, 2, 3}
            /\ {x * 2 : x \in {y \in 1..5 : y % 2 = 0}} = {4, 8}
            /\ Cardinality({1, 2} \X {"a", "b"}) = 4
            /\ (CHOOSE x \in 1..10 : x * x > 20) = 5

        FunctionsAndExceptOK ==
            LET f == [x \in 1..3 |-> x * 10]
                g == [f EXCEPT ![2] = @ + 5]
                r == [a |-> [b |-> 1], c |-> 2]
                r2 == [r EXCEPT !.a.b = @ + 9]
                m == ("k" :> 1) @@ ("k" :> 2 @@ "z" :> 3)
            IN /\ DOMAIN f = 1..3
               /\ g[1] = 10 /\ g[2] = 25 /\ g[3] = 30
               /\ r2.a.b = 10 /\ r2.c = 2
               /\ m["k"] = 1 /\ m["z"] = 3
               /\ Cardinality([{1, 2} -> {0, 1, 2}]) = 9

        SequencesOK ==
            LET s == <<3, 1, 4, 1, 5>>
            IN /\ Len(s) = 5
               /\ Head(s) = 3
               /\ Tail(s) = <<1, 4, 1, 5>>
               /\ Append(<<1, 2>>, 3) = <<1, 2, 3>>
               /\ (<<1, 2>> \o <<3, 4>>) = <<1, 2, 3, 4>>
               /\ SubSeq(s, 2, 4) = <<1, 4, 1>>
               /\ SelectSeq(<<1, 2, 3, 4>>, IsEven) = <<2, 4>>
               /\ SelectSeq(<<1, 2, 3, 4>>, LAMBDA x : x > 2) = <<3, 4>>
               /\ SortSeq(<<3, 1, 2>>, LessEq) = <<1, 2, 3>>
               /\ <<1, 2>> \in Seq(1..3)

        TLCAndBagsOK ==
            LET b1 == SetToBag({"a", "b"})
                b2 == BagAdd(b1, SetToBag({"a"}))
                b3 == BagSub(b2, SetToBag({"b"}))
            IN /\ Cardinality(Permutations({1, 2, 3})) = 6
               /\ IsABag(b2)
               /\ CopiesIn("a", b2) = 2
               /\ CopiesIn("b", b2) = 1
               /\ BagCardinality(b2) = 3
               /\ ~BagIn("b", b3)
               /\ BagCardinality(b3) = 2

        CaseAndEnabledOK ==
            /\ (CASE 1 = 2 -> "no" [] 2 = 2 -> "yes" [] OTHER -> "other") = "yes"
            /\ (CASE 1 = 2 -> "no" [] OTHER -> "fallback") = "fallback"
            /\ ENABLED Next
        ====
        """#

        let cfg = """
        INIT Init
        NEXT Next
        INVARIANT MathOK
        INVARIANT SetsOK
        INVARIANT FunctionsAndExceptOK
        INVARIANT SequencesOK
        INVARIANT TLCAndBagsOK
        INVARIANT CaseAndEnabledOK
        """

        let result = try runTLC(tla: tla, cfg: cfg)
        #expect(result.isPassed)
        #expect(result.stats.distinctStates == 1)
    }

    // MARK: - 7. Swift -> TLA+ -> TLASANY -> TLCEngine Full Round-Trip Parity (including @fair & @alwaysEventually & switch)

    @Test("Swift -> TLA+ -> TLASANY -> TLCEngine round-trip supports @fair, @alwaysEventually, and switch")
    func swiftToTLALivenessRoundTrip() throws {
        let swiftSource = """
        enum TrafficLight { case red, green, yellow }

        struct LightController {
            var light: TrafficLight = .red

            // @fair
            mutating func advance() {
                switch light {
                case .red:
                    light = .green
                case .green:
                    light = .yellow
                default:
                    light = .red
                }
            }

            func validLight() -> Bool {
                light == .red || light == .green || light == .yellow
            }

            // @alwaysEventually
            func eventuallyGreen() -> Bool {
                light == .green
            }
        }
        """

        let spec = try SwiftSpecParser().parse(source: swiftSource, fileName: "TrafficLight.swift")
        let emitted = TLAEmitter().emit(spec)
        let module = try TLAParser().parseModule(source: emitted.tlaSource, fileName: "LightController.tla")
        let config = try TLCConfigParser().parse(source: emitted.cfgSource, fileName: "LightController.cfg")

        let result = TLCEngine().check(module: module, config: config)
        #expect(result.isPassed)
        #expect(result.stats.distinctStates == 3)
    }
}
