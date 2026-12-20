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

ProcStep(i) ==
    \/ SetFlag(i)
    \/ SetTurn(i)
    \/ EnterCS(i)
    \/ ExitCS(i)

Next == \E i \in Proc : ProcStep(i)

Spec ==
    /\ Init
    /\ [][Next]_vars
    /\ \A i \in Proc : WF_vars(ProcStep(i))

MutualExclusion == ~(pc[0] = "cs" /\ pc[1] = "cs")
StarvationFree == \A i \in Proc : (pc[i] = "wait") ~> (pc[i] = "cs")
====
