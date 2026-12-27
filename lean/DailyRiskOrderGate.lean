import Std

namespace DailyRiskOrderGate

-- used includes filled quantity. The remaining reservation survives a stale feed.
inductive Book (limit : Nat) : Nat → Nat → Nat → Nat → Nat → Prop where
  | idle {used} : used ≤ limit → Book limit used 0 0 0 0
  | place {used size} {fresh enabled : Bool} :
      fresh = true → enabled = true → size > 0 → used + size ≤ limit →
      Book limit used size 0 size 0
  | fill {used size filled left qty} :
      Book limit used size filled left 0 → 0 < qty → qty ≤ left →
      Book limit (used + qty) size (filled + qty) (left - qty) 0
  | cancel {used size filled left} :
      Book limit used size filled left 0 → Book limit used size filled 0 left

theorem accounting {limit used size filled left cancelled}
    (h : Book limit used size filled left cancelled) :
    used + left ≤ limit ∧ filled + left + cancelled = size ∧ filled ≤ used := by
  induction h <;> omega

def allowed (fresh enabled : Bool) (used qty limit : Nat) : Bool :=
  fresh && enabled && decide (0 < qty ∧ used + qty ≤ limit)

theorem fail_closed {fresh enabled used qty limit}
    (h : allowed fresh enabled used qty limit = true) :
    fresh = true ∧ enabled = true ∧ used + qty ≤ limit := by
  simp [allowed] at h
  exact ⟨h.1.1, h.1.2, h.2.2⟩

theorem open_order {fresh enabled used qty limit}
    (h : allowed fresh enabled used qty limit = true) :
    Book limit used qty 0 qty 0 := by
  simp [allowed] at h
  exact Book.place h.1.1 h.1.2 h.2.1 h.2.2

#print axioms accounting
end DailyRiskOrderGate
