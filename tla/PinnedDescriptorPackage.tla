---- MODULE PinnedDescriptorPackage ----
\* Directory entries may change while inode contents stay fixed.
Exec == {"inode_a", "inode_b"}
Sources == Exec \cup {"Symlink", "FifoNoWriter", "NonExecFile"}
Targets == {"Absent", "ExistingFile", "DanglingSymlink"}
None == "none"
Windows == {"BeforeOpen", "AfterOpenBeforeFstat", "AfterFstatBeforePolicyCheck",
            "AfterPolicyCheckBeforeCopy", "BeforeOutputOpenXb", "Copy", "Chmod"}
Bytes(i) == [origin |-> i]

VARIABLES path, target, s
vars == <<path, target, s>>
Init ==
    /\ path \in Sources /\ target \in Targets
    /\ s = [phase |-> "BeforeOpen", opened |-> None, fd |-> None, stat |-> None,
            gitClean |-> FALSE, validated |-> None, outputDir |-> FALSE,
            atCreate |-> None, stream |-> None, packagedInode |-> None,
            payload |-> Bytes(None), written |-> None, chmod |-> None]

\* Replacements can repeat, including between exclusive creation, copy and fchmod.
SwapSource == s.phase \in Windows /\ path' \in Sources /\ UNCHANGED <<target, s>>
SwapTarget == s.phase \in Windows /\ target' \in Targets /\ UNCHANGED <<path, s>>

\* A nonblocking read-only FIFO open can succeed. fstat then rejects the fd.
Open(p, noFollow, nonBlock) ==
    CASE p = "Symlink" -> IF noFollow THEN None ELSE "inode_a"
      [] p = "FifoNoWriter" /\ ~nonBlock -> "Blocked"
      [] OTHER -> p

OpenSource ==
    LET fd == Open(path, TRUE, TRUE)
    IN /\ s.phase = "BeforeOpen"
       /\ UNCHANGED <<path, target>>
       /\ s' = [s EXCEPT !.opened = path, !.fd = fd,
                 !.phase = CASE fd = None -> "Rejected"
                             [] fd = "Blocked" -> "Blocked"
                             [] OTHER -> "AfterOpenBeforeFstat"]

Fstat ==
    /\ UNCHANGED <<path, target>>
    /\ s.phase = "AfterOpenBeforeFstat"
    /\ s' = [s EXCEPT !.stat = s.fd,
              !.phase = IF s.fd \in Exec THEN "AfterFstatBeforePolicyCheck" ELSE "Rejected"]

Policy(clean) ==
    /\ UNCHANGED <<path, target>>
    /\ s.phase = "AfterFstatBeforePolicyCheck"
    /\ s' = [s EXCEPT !.gitClean = clean, !.validated = IF clean THEN s.stat ELSE None,
                      !.phase = IF clean THEN "AfterPolicyCheckBeforeCopy" ELSE "Rejected"]
Approve == Policy(TRUE)
Reject == Policy(FALSE)

\* outputDir records the packager's directory preparation, not an adversary's work.
Prepare ==
    /\ UNCHANGED <<path, target>>
    /\ s.phase = "AfterPolicyCheckBeforeCopy"
    /\ s' = [s EXCEPT !.outputDir = TRUE, !.phase = "BeforeOutputOpenXb"]

OpenXb ==
    /\ s.phase = "BeforeOutputOpenXb"
    /\ IF target = "Absent"
       THEN /\ target' = "Fresh"
            /\ s' = [s EXCEPT !.atCreate = target, !.stream = "Fresh", !.phase = "Copy"]
       ELSE /\ UNCHANGED target
            /\ s' = [s EXCEPT !.atCreate = target, !.phase = "Rejected"]
    /\ UNCHANGED path

Copy ==
    /\ UNCHANGED <<path, target>>
    /\ s.phase = "Copy"
    /\ s' = [s EXCEPT !.packagedInode = s.fd, !.payload = Bytes(s.fd),
                      !.written = s.stream, !.phase = "Chmod"]
Fchmod ==
    /\ UNCHANGED <<path, target>>
    /\ s.phase = "Chmod"
    /\ s' = [s EXCEPT !.chmod = s.stream, !.phase = "Done"]

Next == SwapSource \/ SwapTarget \/ OpenSource \/ Fstat \/ Approve \/ Reject \/ Prepare \/ OpenXb \/ Copy \/ Fchmod
Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ path \in Sources /\ target \in Targets \cup {"Fresh"}
    /\ s.phase \in Windows \cup {"Rejected", "Done", "Blocked"}
    /\ s.opened \in Sources \cup {None} /\ s.fd \in Sources \cup {None, "Blocked"}
    /\ s.stat \in Sources \cup {None} /\ s.validated \in Exec \cup {None}
    /\ s.gitClean \in BOOLEAN /\ s.outputDir \in BOOLEAN
    /\ s.atCreate \in Targets \cup {None}
    /\ {s.stream, s.written, s.chmod} \subseteq Targets \cup {None, "Fresh", "LinkTarget"}
    /\ s.packagedInode \in Sources \cup {None} /\ s.payload \in [origin : Sources \cup {None}]

NoFifoBlockAndNoSymlinkFollowAtOpen ==
    /\ s.phase # "Blocked"
    /\ (s.opened = "Symlink" => (s.fd = None /\ s.phase = "Rejected" /\ ~s.outputDir))
    /\ (s.opened = "FifoNoWriter" =>
           (s.fd = "FifoNoWriter" /\ s.phase \in {"AfterOpenBeforeFstat", "Rejected"} /\ ~s.outputDir))
DescriptorPolicy ==
    /\ (s.stat # None => (s.stat = s.fd /\ s.fd = s.opened))
    /\ (s.outputDir => (s.gitClean /\ s.validated \in Exec /\ s.validated = s.stat))
PackagedInodeEqualsValidatedInode ==
    s.phase \in {"Chmod", "Done"} =>
        (s.packagedInode = s.validated /\ s.validated \in Exec /\ s.payload = Bytes(s.validated))
ExclusiveOutputPreventsSymlinkClobber ==
    /\ (s.atCreate \in {"ExistingFile", "DanglingSymlink"} =>
          (s.phase = "Rejected" /\ s.stream = None /\ s.written = None /\ s.chmod = None))
    /\ (s.stream # None => (s.atCreate = "Absent" /\ s.stream = "Fresh"))
    /\ (s.written # None => (s.written = "Fresh" /\ s.written = s.stream))
    /\ (s.chmod # None => (s.chmod = "Fresh" /\ s.chmod = s.written))
    /\ (s.phase = "Done" => s.chmod = "Fresh")
====
