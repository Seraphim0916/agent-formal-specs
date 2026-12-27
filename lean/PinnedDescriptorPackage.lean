namespace PinnedDescriptorPackage

inductive Entry where
  | regularExec (inode : Nat)
  | symlink (target : Nat)
  | fifoNoWriter
  | nonExecFile (inode : Nat)
  deriving DecidableEq

inductive Target where
  | absent | existingFile (inode : Nat) | danglingSymlink (target : Nat)
  deriving DecidableEq

inductive Window where
  | beforeOpen | afterOpenBeforeFstat | afterFstatBeforePolicyCheck
  | afterPolicyCheckBeforeCopy | beforeOutputOpenXb | copy | chmod

structure View where
  source : Entry
  target : Target

/-- Any number of entry swaps between operations is summarized by the last view.
    Inode contents stay fixed for this run. -/
abbrev Schedule := Window → View
abbrev Store := Nat → List UInt8

inductive Descriptor where
  | file (inode : Nat) (executable : Bool)
  | fifo | refused | blocked
  deriving DecidableEq

def openSource (path : Entry) (noFollow nonBlock : Bool) : Descriptor :=
  match path with
  | .regularExec i => .file i true
  | .nonExecFile i => .file i false
  | .symlink i => if noFollow then .refused else .file i true
  | .fifoNoWriter => if nonBlock then .fifo else .blocked

def fstat : Descriptor → Option Nat
  | .file i true => some i
  | _ => none

/-- Freshness is relative to every file and link target present at creation. -/
inductive Sink where
  | fresh | existing (inode : Nat) | linkTarget (inode : Nat)
  deriving DecidableEq

def openXb : Target → Option Sink
  | .absent => some .fresh
  | .existingFile _ | .danglingSymlink _ => none

structure Result where
  blocked : Bool := false
  outputDir : Bool := false
  validated : Option Nat := none
  stream : Option Sink := none
  packagedInode : Option Nat := none
  payload : Option (List UInt8) := none
  written : Option Sink := none
  chmod : Option Sink := none

abbrev Reader := Descriptor → View → Option Nat

def fromDescriptor (fd : Descriptor) (_ : View) : Option Nat :=
  match fd with
  | .file i _ => some i
  | _ => none

def copyfile (_ : Descriptor) (view : View) : Option Nat :=
  fromDescriptor (openSource view.source false true) view

def fchmod (r : Result) (stream : Sink) (_ : View) : Result :=
  { r with chmod := some stream }

/-- Only openSource and openXb resolve names. Copy and fchmod get the open handles. -/
def packageWith (read : Reader) (bytes : Store) (a : Schedule) (gitClean : Bool) : Result :=
  let fd := openSource (a .beforeOpen).source true true
  if fd = .blocked then { blocked := true } else
  match fstat fd with
  | none => {}
  | some validated =>
    if !gitClean then {} else
    let ready : Result := { validated := some validated, outputDir := true }
    match openXb (a .beforeOutputOpenXb).target with
    | none => ready
    | some stream =>
      let opened := { ready with stream := some stream }
      match read fd (a .copy) with
      | none => opened
      | some i =>
        let copied := { opened with
          packagedInode := some i, payload := some (bytes i), written := some stream }
        fchmod copied stream (a .chmod)

abbrev pack := packageWith fromDescriptor

theorem NoFifoBlockAndNoSymlinkFollowAtOpen (bytes : Store) (a : Schedule) (clean : Bool)
    (bad : (a .beforeOpen).source = .fifoNoWriter ∨
      ∃ target, (a .beforeOpen).source = .symlink target) :
    let fd := openSource (a .beforeOpen).source true true
    let r := pack bytes a clean
    (fd = .fifo ∨ fd = .refused) ∧ fstat fd = none ∧ r.blocked = false ∧
      r.outputDir = false ∧ r.stream = none := by
  rcases bad with fifo | ⟨target, link⟩ <;>
    simp [pack, packageWith, openSource, fstat, *]

theorem policy_rejection (bytes : Store) (a : Schedule) (clean : Bool)
    (bad : clean = false ∨ ∃ i, (a .beforeOpen).source = .nonExecFile i) :
    (pack bytes a clean).outputDir = false := by
  rcases bad with dirty | ⟨i, file⟩
  · cases h : (a .beforeOpen).source <;> simp [pack, packageWith, dirty, h, openSource, fstat]
  · simp [pack, packageWith, file, openSource, fstat]

def SameInode (bytes : Store) (r : Result) : Prop :=
  ∀ i, r.packagedInode = some i → r.validated = some i ∧ r.payload = some (bytes i)

theorem PackagedInodeEqualsValidatedInode (bytes : Store) (a : Schedule) (clean : Bool) :
    SameInode bytes (pack bytes a clean) := by
  cases src : (a .beforeOpen).source <;> cases clean <;>
    cases dst : (a .beforeOutputOpenXb).target <;>
    simp [SameInode, pack, packageWith, src, dst, openSource, fstat, openXb,
          fromDescriptor, fchmod]

def Exclusive (target : Target) (r : Result) : Prop :=
  (target ≠ .absent → r.stream = none ∧ r.written = none ∧ r.chmod = none) ∧
  (r.stream ≠ none → target = .absent ∧ r.stream = some .fresh) ∧
  r.written = r.stream ∧ r.chmod = r.written

theorem ExclusiveOutputPreventsSymlinkClobber (bytes : Store) (a : Schedule) (clean : Bool) :
    Exclusive (a .beforeOutputOpenXb).target (pack bytes a clean) := by
  cases src : (a .beforeOpen).source <;> cases clean <;>
    cases dst : (a .beforeOutputOpenXb).target <;>
    simp [Exclusive, pack, packageWith, src, dst, openSource, fstat, openXb,
          fromDescriptor, fchmod]

/-- No other window, including a new target at chmod time, constrains success. -/
theorem clean_copy (bytes : Store) (a : Schedule) (i : Nat)
    (src : (a .beforeOpen).source = .regularExec i)
    (free : (a .beforeOutputOpenXb).target = .absent) :
    let r := pack bytes a true
    r.validated = some i ∧ r.packagedInode = some i ∧ r.payload = some (bytes i) ∧
      r.written = some .fresh ∧ r.chmod = some .fresh := by
  simp [pack, packageWith, src, free, openSource, fstat, openXb, fromDescriptor, fchmod]

def swapAfterCheck : Schedule
  | .beforeOpen | .afterOpenBeforeFstat | .afterFstatBeforePolicyCheck =>
    ⟨.regularExec 1, .absent⟩
  | .chmod => ⟨.regularExec 2, .danglingSymlink 9⟩
  | _ => ⟨.regularExec 2, .absent⟩

/-- Both readers validate inode 1. Only the reader reopening the path copies inode 2. -/
theorem copyfile_counterexample :
    let bytes : Store := fun i => [UInt8.ofNat i]
    let good := pack bytes swapAfterCheck true
    let bad := packageWith copyfile bytes swapAfterCheck true
    good.validated = some 1 ∧ good.payload = some [1] ∧ good.chmod = some .fresh ∧
    bad.validated = some 1 ∧ bad.packagedInode = some 2 ∧ bad.payload = some [2] ∧
    ¬ SameInode bytes bad := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro same
  exact absurd (same 2 rfl).1 (by decide)

end PinnedDescriptorPackage
