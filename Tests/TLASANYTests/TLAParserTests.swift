import Testing
import TLACore
import TLASANY

@Suite("TLASANY Lexer, Parser & Config Parser")
struct TLAParserTests {
    @Test("Parses module header, footer, comments, and aligned junction lists")
    func junctionListsAndComments() throws {
        let source = #"""
        Some prose before the module header is ignored by SANY!

        ---- MODULE DieHard ----
        EXTENDS Integers
        (* Outer comment (* nested comment *) end *)
        VARIABLES big, small \* inline comment

        Init ==
            /\ big = 0
            /\ small = 0

        FillBig ==
            /\ big' = 5
            /\ UNCHANGED small

        Next ==
            \/ FillBig
            \/ /\ small' = 3
               /\ UNCHANGED big

        Spec == Init /\ [][Next]_<<big, small>>
        ====
        Trailing prose after ==== is also ignored.
        """#

        let module = try TLAParser().parseModule(source: source, fileName: "DieHard.tla")
        #expect(module.name == "DieHard")
        #expect(module.extends == ["Integers"])
        #expect(module.variables == ["big", "small"])
        #expect(module.definitions.count == 4)

        let nextDef = try #require(module.definition(named: "Next"))
        guard case .binary(.or, .identifier("FillBig"), .binary(.and, _, _)) = nextDef.body else {
            Issue.record("Unexpected Next AST: \(nextDef.body)")
            return
        }
    }

    @Test("Parses functions, records, EXCEPT with @, sets, CHOOSE, CASE, LET/IN, and temporal formulas")
    func richTLAExpressions() throws {
        let parser = TLAParser()

        let exceptExpr = try parser.parseExpression(source: "[rmState EXCEPT ![r] = \"prepared\", ![r].count = @ + 1]")
        guard case .except(.identifier("rmState"), let updates) = exceptExpr else {
            Issue.record("Expected EXCEPT, got \(exceptExpr)")
            return
        }
        #expect(updates.count == 2)
        #expect(updates[0].path == [.index([.identifier("r")])])
        #expect(updates[1].path == [.index([.identifier("r")]), .field("count")])

        let funcConstruct = try parser.parseExpression(source: "[r \\in RM |-> \"working\"]")
        guard case .funcConstruct(let bounds, .stringLit("working")) = funcConstruct else {
            Issue.record("Expected funcConstruct, got \(funcConstruct)")
            return
        }
        #expect(bounds.count == 1)

        let setFilter = try parser.parseExpression(source: "{x \\in 1..5 : x % 2 = 0}")
        guard case .setFilter(.single("x"), .binary(.dotDot, .intLit(1), .intLit(5)), _) = setFilter else {
            Issue.record("Expected setFilter, got \(setFilter)")
            return
        }

        let setMap = try parser.parseExpression(source: "{x * 2 : x \\in 1..3}")
        guard case .setMap(.binary(.mul, .identifier("x"), .intLit(2)), _) = setMap else {
            Issue.record("Expected setMap, got \(setMap)")
            return
        }

        let caseExpr = try parser.parseExpression(source: "CASE x = 1 -> \"one\" [] x = 2 -> \"two\" [] OTHER -> \"many\"")
        guard case .caseExpr(let arms, .stringLit("many")) = caseExpr else {
            Issue.record("Expected caseExpr, got \(caseExpr)")
            return
        }
        #expect(arms.count == 2)

        let letIn = try parser.parseExpression(source: "LET dbl(n) == n * 2 IN dbl(3)")
        guard case .letIn(let defs, .call("dbl", [.intLit(3)])) = letIn else {
            Issue.record("Expected letIn, got \(letIn)")
            return
        }
        #expect(defs.count == 1)

        let fairness = try parser.parseExpression(source: "WF_vars(Next) /\\ SF_<<x, y>>(Step) /\\ (p ~> q)")
        guard case .binary(.and, .binary(.and, .fairness(.weak, _, _), .fairness(.strong, _, _)), .binary(.leadsTo, _, _)) = fairness else {
            Issue.record("Expected fairness + leadsTo, got \(fairness)")
            return
        }
    }

    @Test("Parses TLC .cfg directives including model value sets and operator overrides")
    func configParser() throws {
        let cfg = """
        \\* TwoPhase config
        SPECIFICATION Spec
        CONSTANTS
            RM = {r1, r2, r3}
            MaxVal = 5
            Op <- CustomOp
        INVARIANT
            TypeOK
            TCConsistent
        PROPERTY
            Liveness
        CHECK_DEADLOCK FALSE
        """

        let parsed = try TLCConfigParser().parse(source: cfg, fileName: "TwoPhase.cfg")
        #expect(parsed.specification == "Spec")
        #expect(parsed.invariants == ["TypeOK", "TCConsistent"])
        #expect(parsed.properties == ["Liveness"])
        #expect(parsed.checkDeadlock == false)
        #expect(parsed.constants["RM"] == .value(TLAValue.makeSet([.modelValue("r1"), .modelValue("r2"), .modelValue("r3")])))
        #expect(parsed.constants["MaxVal"] == .value(.int(5)))
        #expect(parsed.constants["Op"] == .operatorOverride("CustomOp"))
    }
}
