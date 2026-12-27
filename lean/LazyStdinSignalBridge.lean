namespace LazyStdinSignalBridge

inductive Input where
  | emptyPollEOF | nonEmptyPayload
  deriving DecidableEq

inductive Disposition where
  | defaultHup | ignoreHup | handler
  deriving DecidableEq

inductive Signal where
  | hup | term | int
  deriving DecidableEq

inductive Phase where
  | beforeWrite | duringWrite | awaitExit | poll | stopping | terminated
  deriving DecidableEq

structure State where
  input : Input
  disposition : Disposition
  wrapperState : Phase
  spawnCount : Nat := 0
  childAlive : Bool := false
  childExit : Option Nat := none
  fastFailed : Bool := false
  signal : Option Signal := none
  forwarded : Option Signal := none
  brokenPipe : Bool := false
  reaped : Bool := false
  wrapperExit : Option Nat := none

/-- The first read either returns immediately or installs handlers at spawn. -/
def readInput (inherited : Disposition) (input : Input) : State :=
  match input with
  | .emptyPollEOF =>
    { input, disposition := inherited, wrapperState := .terminated, wrapperExit := some 0 }
  | .nonEmptyPayload =>
    { input, disposition := .handler, wrapperState := .beforeWrite,
      spawnCount := 1, childAlive := true }

def receive (s : State) (sig : Signal) : State :=
  { s with signal := some sig
           forwarded := if s.childAlive && (sig != .hup || s.disposition != .ignoreHup)
                        then some sig else s.forwarded }

def leave (s : State) (c : Nat) (phase : Phase) : State :=
  { s with childAlive := false, childExit := some c, wrapperState := phase }

abbrev Writing (p : Phase) : Prop := p = .beforeWrite ∨ p = .duringWrite

def fastFail (s : State) (c : Nat) : State :=
  { leave s c (if Writing s.wrapperState then s.wrapperState else .poll) with
    fastFailed := true }

def pipeError (s : State) : State := { s with brokenPipe := true, wrapperState := .poll }

/-- A closed stream does not imply an available status. Wait after forwarding TERM. -/
def poll (s : State) : State :=
  match s.childExit with
  | some c => { s with wrapperState := .terminated, reaped := true, wrapperExit := some c }
  | none => if s.brokenPipe then { s with wrapperState := .stopping, forwarded := some .term }
            else s

inductive Step (s : State) : State → Prop where
  | beginWrite (before : s.wrapperState = .beforeWrite) (live : s.childAlive = true) :
      Step s { s with wrapperState := .duringWrite }
  | writeOK (during : s.wrapperState = .duringWrite) (live : s.childAlive = true) :
      Step s { s with wrapperState := .awaitExit }
  | external (sig : Signal) (first : s.signal = none) : Step s (receive s sig)
  | fail (c : Nat) (nonzero : c ≠ 0) (notSignal : c ≠ 143) (live : s.childAlive = true)
      (phase : Writing s.wrapperState ∨ s.wrapperState = .awaitExit ∨
               s.wrapperState = .poll ∨ s.wrapperState = .stopping) :
      Step s (fastFail s c)
  | pipe (phase : Writing s.wrapperState) (closed : s.wrapperState = .duringWrite ∨ s.childAlive = false) :
      Step s (pipeError s)
  | normal (waiting : s.wrapperState = .awaitExit) (live : s.childAlive = true) :
      Step s (leave s 0 .poll)
  | signaled (sent : s.forwarded ≠ none) (live : s.childAlive = true) :
      Step s (leave s 143 .poll)
  | check (ready : s.wrapperState = .poll) (canPoll : s.childExit ≠ none ∨ s.brokenPipe = true) :
      Step s (poll s)

inductive Reachable : State → Prop where
  | read (d : Disposition) (i : Input) : Reachable (readInput d i)
  | next {s t : State} : Reachable s → s.wrapperState ≠ .terminated → Step s t → Reachable t

inductive Steps (s : State) : State → Prop where
  | refl : Steps s s
  | next {u t : State} : Steps s u → u.wrapperState ≠ .terminated → Step u t → Steps s t

def PreservesExit (s : State) : Prop :=
  ∀ c, s.childExit = some c → s.wrapperExit = some c

def Safe (s : State) : Prop :=
  (s.input = .emptyPollEOF → s.wrapperState = .terminated ∧ s.spawnCount = 0 ∧
    s.wrapperExit = some 0 ∧ s.brokenPipe = false) ∧
  (s.input = .nonEmptyPayload → s.spawnCount = 1 ∧ s.disposition = .handler) ∧
  (s.childExit ≠ none → s.childAlive = false) ∧
  (s.fastFailed = true → ∃ c, c ≠ 0 ∧ c ≠ 143 ∧ s.childExit = some c) ∧
  (s.wrapperState = .poll → s.childExit ≠ none ∨ s.brokenPipe = true) ∧
  (s.wrapperState = .terminated → s.childAlive = false ∧ PreservesExit s ∧
    (s.input = .nonEmptyPayload → s.reaped = true ∧ s.childExit ≠ none))

theorem reachable_safe {s : State} (h : Reachable s) : Safe s := by
  induction h with
  | read d i => cases i <;> simp [Safe, PreservesExit, readInput]
  | @next s t _ active step ih =>
    obtain ⟨empty, spawned, dead, fast, polling, _⟩ := ih
    have payload : s.input = .nonEmptyPayload := by
      cases hi : s.input with
      | emptyPollEOF => exact (active (empty hi).1).elim
      | nonEmptyPayload => rfl
    obtain ⟨count, handler⟩ := spawned payload
    cases step with
    | check _ canPoll =>
      cases status : s.childExit with
      | none =>
        have pipe := canPoll.resolve_left (by simp [status])
        simp [Safe, poll, status, pipe, payload, count, handler]
        simpa [status] using fast
      | some c =>
        have stopped := dead (by simp [status])
        simp [Safe, PreservesExit, poll, status, payload, count, handler, stopped]
        simpa [status] using fast
    | fail c nz ns =>
      simp [Safe, fastFail, leave, payload, count, handler, nz, ns]
      split <;> grind
    | normal | signaled =>
      have fresh : s.fastFailed = false := by grind
      simp [Safe, leave, payload, count, handler, fresh]
    | external =>
      simp [Safe, receive, payload, count, handler, active]
      exact ⟨dead, by simpa using fast, polling⟩
    | beginWrite | writeOK | pipe =>
      simp [Safe, pipeError, payload, count, handler]
      exact ⟨dead, by simpa using fast⟩

theorem emptyEOF_reachable (d : Disposition) : Reachable (readInput d .emptyPollEOF) :=
  .read d _

theorem ZeroSpawnOnEmptyEOF {s : State} (h : Reachable s) (empty : s.input = .emptyPollEOF) :
    s.wrapperState = .terminated ∧ s.spawnCount = 0 ∧ s.wrapperExit = some 0 ∧
    s.brokenPipe = false :=
  (reachable_safe h).1 empty

theorem NoOrphanedChildOnWrapperExit {s : State} (h : Reachable s)
    (done : s.wrapperState = .terminated) : s.childAlive = false := by
  obtain ⟨_, _, _, _, _, terminal⟩ := reachable_safe h
  exact (terminal done).1

/-- Every exit action requires a live child. A recorded status excludes all three. -/
theorem Step.childExit_stable {s t : State} {c : Nat} (step : Step s t)
    (h : Reachable s) (status : s.childExit = some c) : t.childExit = some c := by
  have dead := (reachable_safe h).2.2.1 (by simp [status])
  cases step <;> simp_all [receive, pipeError, poll]

theorem Steps.reachable {s t : State} (steps : Steps s t) (h : Reachable s) : Reachable t := by
  induction steps with
  | refl => exact h
  | next _ active step ih => exact ih.next active step

theorem Steps.childExit_stable {s t : State} {c : Nat} (steps : Steps s t)
    (h : Reachable s) (status : s.childExit = some c) : t.childExit = some c := by
  induction steps with
  | refl => exact status
  | next path _ step ih => exact step.childExit_stable (path.reachable h) ih

theorem terminal_preserves_exit {s t : State} {c : Nat} (h : Reachable s)
    (status : s.childExit = some c) (steps : Steps s t) (done : t.wrapperState = .terminated) :
    t.wrapperExit = some c := by
  obtain ⟨_, _, _, _, _, terminal⟩ := reachable_safe (steps.reachable h)
  exact (terminal done).2.1 c (steps.childExit_stable h status)

theorem FastFailExitCodePreserved {s : State} (h : Reachable s)
    (done : s.wrapperState = .terminated) (failed : s.fastFailed = true) :
    s.wrapperExit = s.childExit ∧ s.wrapperExit ≠ some 143 ∧ s.wrapperExit ≠ some 0 := by
  obtain ⟨_, _, _, fast, _, _⟩ := reachable_safe h
  obtain ⟨c, nz, ns, status⟩ := fast failed
  rw [terminal_preserves_exit h status .refl done, status]
  simp [nz, ns]

/-- An exit racing a pipe error reaches the terminal state on the very next poll. -/
theorem reap_after_pipe (s : State) (h : Reachable s) (ready : s.wrapperState = .poll)
    (c : Nat) (status : s.childExit = some c) :
    Reachable (poll s) ∧ (poll s).wrapperState = .terminated ∧ (poll s).wrapperExit = some c := by
  refine ⟨h.next (by simp [ready]) (.check ready (.inl (by simp [status]))), ?_⟩
  simp [poll, status]

theorem ignored_hup_overridden :
    let s := readInput .ignoreHup .nonEmptyPayload
    let sent := receive s .hup
    let done := poll (leave sent 143 .poll)
    sent.forwarded = some .hup ∧ Reachable done ∧ done.wrapperExit = some 143 ∧
      done.childAlive = false := by
  have start := Reachable.read .ignoreHup .nonEmptyPayload
  have sent := start.next (by decide) (.external .hup rfl)
  have stopped := sent.next (by decide) (.signaled (by decide) rfl)
  exact ⟨rfl, stopped.next (by decide) (.check rfl (.inl (by decide))), rfl, rfl⟩

/-- Faulty ordering: only the combination of EPIPE and a pending signal
    overrides the child's status with 143 before polling. -/
def pipeErrorFirst (s : State) : State :=
  if s.brokenPipe && s.signal.isSome then
    { s with wrapperState := .terminated, wrapperExit := some 143 }
  else poll s

/-- A buffered write succeeds before the child fails. Any late signal is recorded
    without forwarding, and the next poll returns the original status without EPIPE. -/
theorem buffered_failure_late_signal (d : Disposition) (sig : Signal) (c : Nat)
    (nz : c ≠ 0) (ns : c ≠ 143) :
    let s := readInput d .nonEmptyPayload
    let waiting := { s with wrapperState := Phase.awaitExit }
    let exited := fastFail waiting c
    let late := receive exited sig
    let done := poll late
    Reachable exited ∧ Steps exited done ∧ Reachable done ∧ late.signal = some sig ∧
    late.forwarded = none ∧ done.fastFailed = true ∧ done.brokenPipe = false ∧
    done.wrapperState = .terminated ∧ done.wrapperExit = some c ∧
    pipeErrorFirst late = done := by
  intro s waiting exited late done
  have start := Reachable.read d .nonEmptyPayload
  have writing := start.next (by simp [readInput]) (.beginWrite rfl rfl)
  have waitingReach := writing.next (by simp) (.writeOK rfl rfl)
  have failed : Reachable exited :=
    waitingReach.next (by simp) (.fail c nz ns rfl (.inr (.inl rfl)))
  have ready : exited.wrapperState = .poll := rfl
  have signal : Steps exited late :=
    Steps.refl.next (by simp [ready]) (.external sig rfl)
  have path : Steps exited done :=
    signal.next (by simp [late, receive, ready]) (.check rfl (.inl (Option.some_ne_none c)))
  exact ⟨failed, path, path.reachable failed, rfl, rfl, rfl, rfl, rfl,
    terminal_preserves_exit failed rfl path rfl, rfl⟩

/-- Exit 255 followed by EPIPE alone still returns 255. A late HUP triggers
    the faulty branch even though the dead child never received the signal. -/
theorem pipeErrorFirst_counterexample :
    let s := readInput .ignoreHup .nonEmptyPayload
    let writing := { s with wrapperState := Phase.duringWrite }
    let pipe := pipeError (fastFail writing 255)
    let race := receive pipe .hup
    Reachable pipe ∧ (pipeErrorFirst pipe).wrapperExit = some 255 ∧
    Reachable race ∧ race.brokenPipe = true ∧ race.signal = some .hup ∧ race.forwarded = none ∧
    Reachable (poll race) ∧ (poll race).wrapperExit = some 255 ∧
    (pipeErrorFirst race).wrapperExit = some 143 ∧ ¬ PreservesExit (pipeErrorFirst race) := by
  have start := Reachable.read .ignoreHup .nonEmptyPayload
  have writing := start.next (by decide) (.beginWrite rfl rfl)
  have failed := writing.next (by decide) (.fail 255 (by decide) (by decide) rfl (.inl (.inr rfl)))
  have pipe := failed.next (by decide) (.pipe (.inr rfl) (.inl rfl))
  have race := pipe.next (by decide) (.external .hup rfl)
  refine ⟨pipe, rfl, race, rfl, rfl, rfl, race.next (by decide) (.check rfl (.inl (by decide))),
          rfl, rfl, ?_⟩
  intro preserved
  exact absurd (preserved 255 rfl) (by decide)

end LazyStdinSignalBridge
