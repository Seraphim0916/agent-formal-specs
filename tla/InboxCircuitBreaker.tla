---- MODULE InboxCircuitBreaker ----
EXTENDS Naturals, FiniteSets
VARIABLES pending, batch, started, halted, sent, duplicate
vars == <<pending, batch, started, halted, sent, duplicate>>
Files == 1..5
Init ==
  /\ pending = Files /\ batch = {} /\ started = {}
  /\ halted = FALSE /\ sent = FALSE /\ duplicate = FALSE
Claim ==
  /\ batch = {} /\ pending # {} /\ ~halted
  /\ LET first == CHOOSE i \in pending : \A j \in pending : i <= j
         group == pending \cap {first,first+1}
     IN batch' = group /\ pending' = pending \ group
  /\ UNCHANGED <<started, halted, sent, duplicate>>
Dispatch ==
  /\ batch # {} /\ ~sent /\ ~halted
  /\ sent' = TRUE /\ duplicate' = (batch \cap started # {})
  /\ UNCHANGED <<batch, started, pending, halted>>
Ambiguous ==
  /\ sent /\ ~halted /\ halted' = TRUE
  /\ UNCHANGED <<pending, batch, started, sent, duplicate>>
\* Only a matching receipt can commit this batch.
Verified ==
  /\ sent /\ started' = started \cup batch /\ batch' = {}
  /\ sent' = FALSE /\ halted' = FALSE /\ UNCHANGED <<pending, duplicate>>
ProvenAbsent ==
  /\ halted /\ sent' = FALSE /\ halted' = FALSE
  /\ UNCHANGED <<pending, batch, started, duplicate>>

Next == Claim \/ Dispatch \/ Ambiguous \/ Verified \/ ProvenAbsent
Spec == Init /\ [][Next]_vars
Conservation == pending \cup batch \cup started = Files
Exclusive == pending \cap batch = {} /\ pending \cap started = {} /\ batch \cap started = {}
BatchLimit == Cardinality(batch) <= 2
Ordered ==
  /\ \A i \in batch : \A j \in pending : i < j
  /\ \A i \in started : \A j \in (batch \cup pending) : i < j
Circuit == halted => sent /\ batch # {}
NoDuplicate == ~duplicate
====
