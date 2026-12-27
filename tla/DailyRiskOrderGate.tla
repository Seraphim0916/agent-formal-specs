---- MODULE DailyRiskOrderGate ----
EXTENDS Naturals
VARIABLES phase, fresh, enabled, used, size, filled, openQty, cancelled
vars == <<phase, fresh, enabled, used, size, filled, openQty, cancelled>>
Limit == 5
Init ==
  /\ phase = "idle" /\ fresh = FALSE /\ enabled = FALSE /\ used = 0
  /\ size = 0 /\ filled = 0 /\ openQty = 0 /\ cancelled = 0
Quote ==
  /\ fresh' = ~fresh
  /\ UNCHANGED <<phase, enabled, used, size, filled, openQty, cancelled>>
Toggle ==
  /\ enabled' = ~enabled
  /\ UNCHANGED <<phase, fresh, used, size, filled, openQty, cancelled>>
Place ==
  /\ phase = "idle" /\ fresh /\ enabled /\ used + 3 <= Limit
  /\ phase' = "open" /\ size' = 3 /\ openQty' = 3
  /\ UNCHANGED <<fresh, enabled, used, filled, cancelled>>
Fill ==
  /\ phase = "open" /\ openQty > 0
  /\ used' = used + 1 /\ filled' = filled + 1 /\ openQty' = openQty - 1
  /\ phase' = IF openQty = 1 THEN "closed" ELSE "open"
  /\ UNCHANGED <<fresh, enabled, size, cancelled>>
Cancel ==
  /\ phase = "open" /\ phase' = "closed" /\ cancelled' = openQty /\ openQty' = 0
  /\ UNCHANGED <<fresh, enabled, used, size, filled>>
Settle ==
  /\ phase = "closed" /\ phase' = "idle" /\ size' = 0 /\ filled' = 0 /\ cancelled' = 0
  /\ UNCHANGED <<fresh, enabled, used, openQty>>
NextDay ==
  /\ phase = "idle" /\ used > 0 /\ used' = 0 /\ fresh' = FALSE /\ enabled' = FALSE
  /\ UNCHANGED <<phase, size, filled, openQty, cancelled>>

Next == Quote \/ Toggle \/ Place \/ Fill \/ Cancel \/ Settle \/ NextDay
Spec == Init /\ [][Next]_vars
Exposure == used + openQty <= Limit
Accounting == filled + openQty + cancelled = size /\ filled <= used
OrderState == (phase = "open") = (openQty > 0)
FailClosed == [][(phase = "idle" /\ phase' = "open") => (fresh /\ enabled)]_vars
====
