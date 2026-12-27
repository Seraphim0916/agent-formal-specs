import Std

namespace SingleSendRecovery

inductive Phase where
  | ready | sending | uncertain | done | failed
  deriving DecidableEq

-- The count is transport truth. A client can inspect it only through evidence.
inductive Reachable : Phase → Nat → Prop where
  | init : Reachable .ready 0
  | submit {n} : Reachable .ready n → Reachable .sending n
  | accepted {n} : Reachable .sending n → Reachable .done (n + 1)
  | lostAck {n} : Reachable .sending n → Reachable .uncertain (n + 1)
  | lostRequest {n} : Reachable .sending n → Reachable .uncertain n
  | receipt : Reachable .uncertain 1 → Reachable .done 1
  | fencedAbsent : Reachable .uncertain 0 → Reachable .ready 0
  | exhausted : Reachable .uncertain 0 → Reachable .failed 0

def Safe (p : Phase) (n : Nat) : Prop :=
  n ≤ 1 ∧ (p = .done → n = 1) ∧ (p = .ready ∨ p = .sending ∨ p = .failed → n = 0)

theorem invariant {p n} (h : Reachable p n) : Safe p n := by
  induction h <;> simp_all [Safe] <;> omega

theorem exactly_once {n} (h : Reachable .done n) : n = 1 :=
  (invariant h).2.1 rfl

theorem retry_requires_absence {n} (h : Reachable .ready n) : n = 0 :=
  (invariant h).2.2 (Or.inl rfl)

#print axioms exactly_once
end SingleSendRecovery
