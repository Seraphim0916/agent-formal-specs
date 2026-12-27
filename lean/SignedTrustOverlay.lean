import Std

namespace SignedTrustOverlay

inductive Lane where
  | idle | verified | unproven

structure State where
  revision : Nat := 1
  approved : Bool := false
  probed : Bool := false
  staged : Nat := 0
  pin : Nat := 0
  signatureOK : Bool := false
  required : Bool := true
  lane : Lane := .idle

def update (s : State) : State :=
  { s with revision := s.revision + 1, probed := false, pin := 0,
           signatureOK := false, lane := .idle }

def CanPublish (s : State) : Prop := s.staged = s.revision

-- Revisions never repeat. Only a new request may change the trust requirement.
inductive Reachable : State → Prop where
  | start : Reachable {}
  | approve {s} : Reachable s → Reachable {s with approved := true}
  | probe {s} : Reachable s → s.approved = true → Reachable {s with probed := true}
  | stage {s} : Reachable s → s.probed = true → Reachable {s with staged := s.revision}
  | publish {s} : Reachable s → CanPublish s →
      Reachable {s with pin := s.staged, staged := 0, signatureOK := true}
  | autoUpdate {s} : Reachable s → Reachable (update s)
  | tamper {s} : Reachable s → Reachable {s with signatureOK := false, lane := .idle}
  | dispatch {s} : Reachable s → s.lane = .idle → s.signatureOK = true →
      s.pin = s.revision → Reachable {s with lane := .verified}
  | fallback {s} : Reachable s → s.lane = .idle → s.required = false →
      Reachable {s with lane := .unproven}
  | request {s} (required : Bool) : Reachable s → s.lane ≠ .idle →
      Reachable {s with required, lane := .idle}

variable {s : State}

theorem draft_evidence (h : Reachable s) :
    0 < s.revision ∧ s.staged ≤ s.revision ∧
    (s.probed = true → s.approved = true) ∧ (CanPublish s → s.probed = true) := by
  induction h <;> simp_all [CanPublish, update] <;> omega

theorem mid_resign_update_fails_closed (h : Reachable s) : ¬ CanPublish (update s) := by
  have bound := (draft_evidence h).2.1
  simp only [CanPublish, update]
  omega

theorem pin_evidence (h : Reachable s) :
    s.pin = 0 ∨ (s.pin = s.revision ∧ s.approved = true ∧ s.probed = true) := by
  induction h with
  | publish prev ready =>
    obtain ⟨_, _, origin, probe⟩ := draft_evidence prev
    exact Or.inr ⟨ready, origin (probe ready), probe ready⟩
  | _ => simp_all [update] <;> grind

theorem verified_dispatch (h : Reachable s) (sent : s.lane = .verified) :
    s.signatureOK = true ∧ s.pin = s.revision := by
  induction h <;> simp_all [CanPublish, update]

theorem no_unverified_lane_satisfaction (h : Reachable s) (sent : s.lane = .verified) :
    s.approved = true ∧ s.probed = true ∧ s.signatureOK = true ∧ s.pin = s.revision := by
  obtain ⟨signed, current⟩ := verified_dispatch h sent
  rcases pin_evidence h with missing | ⟨_, origin, probe⟩
  · have positive := (draft_evidence h).1
    omega
  · exact ⟨origin, probe, signed, current⟩

theorem no_downgrade_to_unproven (h : Reachable s) (strict : s.required = true) :
    s.lane ≠ .unproven := by
  induction h <;> simp_all [update]

end SignedTrustOverlay
