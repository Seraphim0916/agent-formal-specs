---- MODULE SignedTrustOverlay ----
EXTENDS Naturals
\* A positive revision identifies an immutable binary. Zero means no pin.
VARIABLES revision, approved, probed, staged, pin, signatureOK, required, lane
vars == <<revision, approved, probed, staged, pin, signatureOK, required, lane>>

Init ==
  /\ revision = 1 /\ approved = FALSE /\ probed = FALSE
  /\ staged = 0 /\ pin = 0 /\ signatureOK = FALSE
  /\ required = TRUE /\ lane = "idle"

ApproveOrigin ==
  /\ ~approved /\ approved' = TRUE
  /\ UNCHANGED <<revision,probed,staged,pin,signatureOK,required,lane>>
ProbePass ==
  /\ approved /\ ~probed /\ probed' = TRUE
  /\ UNCHANGED <<revision,approved,staged,pin,signatureOK,required,lane>>
StageOverlay ==
  /\ probed /\ staged' = revision
  /\ UNCHANGED <<revision,approved,probed,pin,signatureOK,required,lane>>
PublishOverlay ==
  /\ staged = revision
  /\ pin' = staged /\ staged' = 0 /\ signatureOK' = TRUE
  /\ UNCHANGED <<revision,approved,probed,required,lane>>

\* An update can race the signer. Its outstanding draft keeps its old pin.
AutoUpdate ==
  /\ revision < 3 /\ revision' = revision + 1
  /\ probed' = FALSE /\ pin' = 0 /\ signatureOK' = FALSE /\ lane' = "idle"
  /\ UNCHANGED <<approved,staged,required>>
Tamper ==
  /\ signatureOK /\ signatureOK' = FALSE /\ lane' = "idle"
  /\ UNCHANGED <<revision,approved,probed,staged,pin,required>>

DispatchCliVerified ==
  /\ lane = "idle" /\ signatureOK /\ pin = revision
  /\ lane' = "verified"
  /\ UNCHANGED <<revision,approved,probed,staged,pin,signatureOK,required>>
DispatchUnproven ==
  /\ lane = "idle" /\ ~required
  /\ lane' = "unproven"
  /\ UNCHANGED <<revision,approved,probed,staged,pin,signatureOK,required>>
NextRequest ==
  /\ lane # "idle" /\ required' \in BOOLEAN /\ lane' = "idle"
  /\ UNCHANGED <<revision,approved,probed,staged,pin,signatureOK>>

Next == ApproveOrigin \/ ProbePass \/ StageOverlay \/ PublishOverlay \/ AutoUpdate \/ Tamper \/ DispatchCliVerified \/ DispatchUnproven \/ NextRequest
Spec == Init /\ [][Next]_vars
NoUnverifiedLaneSatisfaction ==
  lane = "verified" => approved /\ probed /\ signatureOK /\ pin = revision
MidResignUpdateFailsClosed == pin = 0 \/ pin = revision
NoDowngradeToUnproven == required => lane # "unproven"
====
