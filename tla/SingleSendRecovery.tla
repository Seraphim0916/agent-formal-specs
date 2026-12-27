---- MODULE SingleSendRecovery ----
EXTENDS Naturals
VARIABLES phase, delivered, attempts, retries
vars == <<phase, delivered, attempts, retries>>
Init == phase = "ready" /\ delivered = 0 /\ attempts = 0 /\ retries = 0

Submit ==
  /\ phase = "ready" /\ attempts < 2
  /\ phase' = "sending" /\ attempts' = attempts + 1
  /\ UNCHANGED <<delivered, retries>>
Accepted ==
  /\ phase = "sending" /\ phase' = "done"
  /\ delivered' = delivered + 1 /\ UNCHANGED <<attempts, retries>>
LostAck ==
  /\ phase = "sending" /\ phase' = "uncertain"
  /\ delivered' = delivered + 1 /\ UNCHANGED <<attempts, retries>>
LostRequest ==
  /\ phase = "sending" /\ phase' = "uncertain"
  /\ UNCHANGED <<attempts, delivered, retries>>
Receipt ==
  /\ phase = "uncertain" /\ delivered = 1 /\ phase' = "done"
  /\ UNCHANGED <<attempts, delivered, retries>>
\* A negative receipt must fence the old operation before another submit.
FencedAbsent ==
  /\ phase = "uncertain" /\ delivered = 0
  /\ phase' = IF attempts < 2 THEN "ready" ELSE "failed"
  /\ retries' = retries + 1 /\ UNCHANGED <<attempts, delivered>>

Next == Submit \/ Accepted \/ LostAck \/ LostRequest \/ Receipt \/ FencedAbsent
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
SingleDelivery == delivered <= 1
NoBlindRetry == phase \in {"ready","sending","failed"} => delivered = 0
ExactSuccess == phase = "done" => delivered = 1
Bounded == attempts <= 2 /\ retries <= attempts
Settles == <>(phase \in {"done","failed"})
====
