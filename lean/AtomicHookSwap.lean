import Std

namespace AtomicHookSwap

inductive Slot where
  | first | second | third | fourth | fifth
  deriving DecidableEq

open Slot
abbrev Bytes := List UInt8
abbrev Image := Slot → Bytes

inductive Phase where
  | look | backup | pending | live | crashed | restoring

structure State where
  phase : Phase
  disk : Image
  saved : Slot → Option Bytes
  sealed : Bool

def init (pre : Image) : State := ⟨.look, pre, fun _ => none, false⟩

def restoreOne (s : State) (i : Slot) : State :=
  { s with disk := fun j => if j = i then (s.saved i).getD (s.disk i) else s.disk j }

-- An interrupted reverse pass is restarted from the last registration.
def back (s : State) : Image :=
  if s.sealed then ([fifth, fourth, third, second, first].foldl restoreOne s).disk
  else s.disk

-- Permit any slot order, including repeated writes or an interrupted restore.
inductive Step : State → State → Prop where
  | look (s : State) (h : s.phase = .look) : Step s {s with phase := .backup}
  | backup (s : State) (i : Slot) (h : s.phase = .backup) (openCopy : s.sealed = false) :
      Step s {s with saved := fun j => if j = i then some (s.disk i) else s.saved j}
  | journal (s : State) (h : s.phase = .backup) (ready : ∀ i, (s.saved i).isSome = true) :
      Step s {s with phase := .pending, sealed := true}
  | swap (s : State) (i : Slot) (v : Bytes) (h : s.phase = .pending) (pin : s.sealed = true) :
      Step s {s with disk := fun j => if j = i then v else s.disk j}
  | live (s : State) (h : s.phase = .pending) : Step s {s with phase := .live}
  | crash (s : State) : Step s {s with phase := .crashed}
  | beginBack (s : State) : Step s {s with phase := .restoring}
  | restore (s : State) (i : Slot) (h : s.phase = .restoring) (pin : s.sealed = true) :
      Step s (restoreOne s i)

structure Safe (pre : Image) (s : State) : Prop where
  partialCopy : ∀ i, s.saved i = none ∨ s.saved i = some (pre i)
  durable : s.sealed = true → ∀ i, s.saved i = some (pre i)
  untouched : s.sealed = false → s.disk = pre

theorem preserved {pre : Image} {s t : State} (inv : Safe pre s) (step : Step s t) :
    Safe pre t := by
  cases step with
  | look | live | crash | beginBack =>
    exact ⟨inv.partialCopy, inv.durable, inv.untouched⟩
  | backup i _ openCopy =>
    constructor
    · intro j
      by_cases e : j = i
      · simp [e, inv.untouched openCopy]
      · simpa [e] using inv.partialCopy j
    · simp [openCopy]
    · exact inv.untouched
  | journal _ ready =>
    refine ⟨inv.partialCopy, ?_, ?_⟩
    · intro _ i
      rcases inv.partialCopy i with empty | ok
      · have present := ready i
        simp [empty] at present
      · exact ok
    · simp
  | swap _ _ _ pin =>
    exact ⟨inv.partialCopy, inv.durable, by simp [pin]⟩
  | restore _ _ pin =>
    exact ⟨inv.partialCopy, inv.durable, by simp [restoreOne, pin]⟩

inductive Reachable (pre : Image) : State → Prop where
  | start : Reachable pre (init pre)
  | step {s t} : Reachable pre s → Step s t → Reachable pre t

theorem invariant {pre : Image} {s : State} (h : Reachable pre s) : Safe pre s := by
  induction h with
  | start => constructor <;> simp [init]
  | step _ change ih => exact preserved ih change

theorem exact_preimage {pre : Image} {s : State} (h : Reachable pre s) : back s = pre := by
  have inv := invariant h
  cases pin : s.sealed with
  | false => simpa [back, pin] using inv.untouched pin
  | true =>
    have full := inv.durable pin
    funext i
    cases i <;> simp [back, pin, List.foldl, restoreOne, full]

theorem crash_then_back {pre : Image} {s : State} (h : Reachable pre s) :
    back {s with phase := .crashed} = pre :=
  exact_preimage (Reachable.step h (Step.crash s))

#print axioms crash_then_back
end AtomicHookSwap
