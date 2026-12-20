---- MODULE DieHard ----
EXTENDS Integers

VARIABLES big, small

TypeOK ==
    /\ small \in 0..3
    /\ big \in 0..5

Init ==
    /\ big = 0
    /\ small = 0

FillSmall ==
    /\ small' = 3
    /\ UNCHANGED big

FillBig ==
    /\ big' = 5
    /\ UNCHANGED small

EmptySmall ==
    /\ small' = 0
    /\ UNCHANGED big

EmptyBig ==
    /\ big' = 0
    /\ UNCHANGED small

Min(m, n) == IF m < n THEN m ELSE n

SmallToBig ==
    /\ LET poured == Min(big + small, 5) - big
       IN /\ big' = big + poured
          /\ small' = small - poured

BigToSmall ==
    /\ LET poured == Min(big + small, 3) - small
       IN /\ big' = big - poured
          /\ small' = small + poured

Next ==
    \/ FillSmall
    \/ FillBig
    \/ EmptySmall
    \/ EmptyBig
    \/ SmallToBig
    \/ BigToSmall

NotSolved == big /= 4
====
