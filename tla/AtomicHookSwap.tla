---- MODULE AtomicHookSwap ----
EXTENDS Naturals
\* One slot per client. Distinct values identify exact file images.
Slots == 1..5
Before == [i \in Slots |-> 2*i]
After == [i \in Slots |-> 2*i+1]
VARIABLES phase, disk, saved, sealed, cursor
vars == <<phase,disk,saved,sealed,cursor>>

Init ==
  /\ phase = "look" /\ disk = Before /\ cursor = 1
  /\ saved = [i \in Slots |-> 0] /\ sealed = FALSE

Look ==
  /\ phase = "look" /\ phase' = "backup"
  /\ UNCHANGED <<disk,saved,sealed,cursor>>
Backup ==
  /\ phase = "backup" /\ cursor \in Slots
  /\ saved' = [saved EXCEPT ![cursor] = disk[cursor]]
  /\ cursor' = cursor + 1
  /\ UNCHANGED <<phase,disk,sealed>>
Journal ==
  /\ phase = "backup" /\ cursor = 6
  /\ phase' = "pending" /\ cursor' = 1 /\ sealed' = TRUE
  /\ UNCHANGED <<disk,saved>>
Swap ==
  /\ phase = "pending" /\ cursor \in Slots
  /\ disk' = [disk EXCEPT ![cursor] = After[cursor]]
  /\ cursor' = cursor + 1
  /\ UNCHANGED <<phase,saved,sealed>>
Verify ==
  /\ phase = "pending" /\ cursor = 6
  /\ phase' = "live"
  /\ UNCHANGED <<disk,saved,sealed,cursor>>

\* The durable journal survives. The volatile step number does not.
Crash ==
  /\ phase \notin {"crashed","back"}
  /\ phase' = "crashed" /\ cursor' = 0
  /\ UNCHANGED <<disk,saved,sealed>>
BeginBack ==
  /\ phase \in {"crashed","live"}
  /\ phase' = IF sealed THEN "restoring" ELSE "back"
  /\ cursor' = IF sealed THEN 5 ELSE 0
  /\ UNCHANGED <<disk,saved,sealed>>
Restore ==
  /\ phase = "restoring" /\ cursor \in Slots
  /\ disk' = [disk EXCEPT ![cursor] = saved[cursor]]
  /\ cursor' = cursor - 1
  /\ UNCHANGED <<phase,saved,sealed>>
Finish ==
  /\ phase = "restoring" /\ cursor = 0 /\ phase' = "back"
  /\ UNCHANGED <<disk,saved,sealed,cursor>>

Next == Look \/ Backup \/ Journal \/ Swap \/ Verify \/ Crash \/ BeginBack \/ Restore \/ Finish
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Durability == IF sealed THEN saved = Before ELSE disk = Before
NoTornWrite == \A i \in Slots : disk[i] \in {Before[i],After[i]}
Installed == phase = "live" => disk = After
Restored == phase = "back" => disk = Before
Recovery == (<>[](phase # "crashed")) => <>(phase = "back")
====
