import Std

namespace InboxCircuitBreaker

inductive Phase where
  | idle | claimed | sent | halted
  deriving DecidableEq

-- Counts describe disjoint consecutive ranges of file identifiers.
inductive Step : Phase → Nat → Nat → Nat → Phase → Nat → Nat → Nat → Prop where
  | claim {p b v} (positive : b > 0) (limit : b ≤ 2) :
      Step .idle (p+b) 0 v .claimed p b v
  | dispatch {p b v} : Step .claimed p b v .sent p b v
  | ambiguous {p b v} : Step .sent p b v .halted p b v
  | verified {p b v} : Step .sent p b v .idle p 0 (v+b)
  | receipt {p b v} : Step .halted p b v .idle p 0 (v+b)
  | absent {p b v} : Step .halted p b v .claimed p b v

inductive Reachable (total : Nat) : Phase → Nat → Nat → Nat → Prop where
  | init : Reachable total .idle total 0 0
  | step {s p b v t q c w} :
      Reachable total s p b v → Step s p b v t q c w → Reachable total t q c w

theorem conservation {n s p b v} (h : Reachable n s p b v) :
    p + b + v = n ∧ b ≤ 2 ∧ (s ≠ .idle → b > 0) := by
  induction h with
  | init => simp
  | step _ change ih => cases change <;> simp_all <;> omega

theorem no_dispatch_while_halted {p b v t q c w} (h : Step .halted p b v t q c w) :
    t ≠ .sent ∧ q = p ∧ (w = v + b ∨ (w = v ∧ c = b)) := by
  cases h <;> simp

theorem verified_monotone {s p b v t q c w} (h : Step s p b v t q c w) : v ≤ w := by
  cases h <;> omega

#print axioms no_dispatch_while_halted
end InboxCircuitBreaker
