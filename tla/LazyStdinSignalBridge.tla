---- MODULE LazyStdinSignalBridge ----
\* A payload represents one or more bytes.
EXTENDS Integers
CONSTANT FailCodes
ASSUME FailCodes \subseteq 1..255
Unset == -1
Signals == {"HUP", "TERM", "INT"}
Inherited == {"SIG_IGN", "SIG_DFL"}
Writing == {"BeforeWrite", "DuringWrite"}
Active == Writing \cup {"AwaitExit", "Poll", "Stopping"}

VARIABLES inherited, s
vars == <<inherited, s>>
Init ==
    /\ inherited \in Inherited
    /\ s = [input |-> "Pending", wrapperState |-> "Read", spawnCount |-> 0,
            disposition |-> inherited, signal |-> "none", forwarded |-> "none",
            childAlive |-> FALSE, outcome |-> "none", childExit |-> Unset,
            writeCompleted |-> FALSE, brokenPipe |-> FALSE,
            reaped |-> FALSE, wrapperExit |-> Unset]

EmptyPollEOF ==
    /\ UNCHANGED inherited
    /\ s.wrapperState = "Read"
    /\ s' = [s EXCEPT !.input = "EmptyPollEOF", !.wrapperState = "Terminated",
                      !.wrapperExit = 0]

NonEmptyPayload ==
    /\ UNCHANGED inherited
    /\ s.wrapperState = "Read"
    /\ s' = [s EXCEPT !.input = "NonEmptyPayload", !.wrapperState = "BeforeWrite",
                      !.spawnCount = @ + 1, !.childAlive = TRUE, !.disposition = "handler"]

\* One external signal can race both the write and the wait for status.
Receive(sig) ==
    /\ UNCHANGED inherited
    /\ s.wrapperState \in Active /\ s.signal = "none"
    /\ s' = [s EXCEPT !.signal = sig,
                      !.forwarded = IF s.childAlive /\ (sig # "HUP" \/ s.disposition # "SIG_IGN")
                                    THEN sig ELSE @]

ReceiveHup == Receive("HUP")
ReceiveTerm == Receive("TERM")
ReceiveInt == Receive("INT")

AdvanceWrite ==
    /\ UNCHANGED inherited
    /\ s.wrapperState \in Writing /\ s.childAlive
    /\ s' = [s EXCEPT !.writeCompleted = (s.wrapperState = "DuringWrite"),
                      !.wrapperState = IF @ = "BeforeWrite" THEN "DuringWrite" ELSE "AwaitExit"]

Exit(kind, code, phase) ==
    /\ UNCHANGED inherited
    /\ s.childAlive
    /\ s' = [s EXCEPT !.childAlive = FALSE, !.childExit = code,
                      !.outcome = kind, !.wrapperState = phase]

\* During a write the wrapper must still observe EPIPE. A buffered write
\* can already have completed, in which case the status goes straight to Poll.
FastFail ==
    /\ s.wrapperState \in Writing \cup {"AwaitExit", "Poll", "Stopping"}
    /\ \E c \in FailCodes :
        Exit("fast", c, IF s.wrapperState \in Writing THEN s.wrapperState ELSE "Poll")

BrokenPipe ==
    /\ UNCHANGED inherited
    /\ s.wrapperState \in Writing
    /\ s.wrapperState = "DuringWrite" \/ ~s.childAlive
    /\ s' = [s EXCEPT !.brokenPipe = TRUE, !.wrapperState = "Poll"]

NormalExit == s.wrapperState = "AwaitExit" /\ Exit("normal", 0, "Poll")
SignalExit == s.forwarded \in Signals /\ Exit("signal", 143, "Poll")

\* Poll first. Only an empty poll on a broken pipe calls for termination.
\* Wait for the real status even then. Never overwrite an available code.
Poll ==
    /\ UNCHANGED inherited
    /\ s.wrapperState = "Poll"
    /\ IF s.childExit # Unset
       THEN s' = [s EXCEPT !.reaped = TRUE, !.wrapperExit = s.childExit,
                           !.wrapperState = "Terminated"]
       ELSE /\ s.brokenPipe
            /\ s' = [s EXCEPT !.forwarded = "TERM", !.wrapperState = "Stopping"]

Terminated == s.wrapperState = "Terminated" /\ UNCHANGED vars

Next == EmptyPollEOF \/ NonEmptyPayload \/ AdvanceWrite \/ ReceiveHup \/ ReceiveTerm \/ ReceiveInt \/ FastFail \/ BrokenPipe \/ NormalExit \/ SignalExit \/ Poll \/ Terminated

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ inherited \in Inherited
    /\ s.input \in {"Pending", "EmptyPollEOF", "NonEmptyPayload"}
    /\ s.wrapperState \in Active \cup {"Read", "Terminated"}
    /\ s.spawnCount \in 0..1 /\ s.disposition \in Inherited \cup {"handler"}
    /\ s.signal \in Signals \cup {"none"} /\ s.forwarded \in Signals \cup {"none"}
    /\ s.childAlive \in BOOLEAN /\ s.writeCompleted \in BOOLEAN
    /\ s.brokenPipe \in BOOLEAN /\ s.reaped \in BOOLEAN
    /\ s.outcome \in {"none", "normal", "fast", "signal"}
    /\ s.childExit \in FailCodes \cup {Unset, 0, 143}
    /\ s.wrapperExit \in FailCodes \cup {Unset, 0, 143}

ZeroSpawnOnEmptyEOF ==
    s.input = "EmptyPollEOF" =>
        (s.wrapperState = "Terminated" /\ s.spawnCount = 0 /\ s.wrapperExit = 0)
HandlerInstalled ==
    /\ (s.input = "NonEmptyPayload" => (s.spawnCount = 1 /\ s.disposition = "handler"))
    /\ (s.signal \in Signals /\ s.childAlive => s.forwarded \in Signals)
NoOrphanedChildOnWrapperExit ==
    s.wrapperState = "Terminated" => ~s.childAlive
ReapedBeforeReturn ==
    /\ (s.wrapperState # "Terminated" => s.wrapperExit = Unset)
    /\ (s.wrapperState = "Terminated" /\ s.spawnCount = 1 =>
          (s.reaped /\ s.childExit # Unset /\ s.wrapperExit = s.childExit))
    /\ (s.outcome = "signal" => (s.forwarded \in Signals /\ s.childExit = 143))
    /\ (s.outcome = "normal" => s.childExit = 0)
PollReady ==
    s.wrapperState = "Poll" => (s.childExit # Unset \/ s.brokenPipe)
FastFailExitCodePreserved ==
    /\ (s.outcome = "fast" => (s.childExit \in FailCodes /\ s.childExit # 143))
    /\ (s.wrapperState = "Terminated" /\ s.outcome = "fast" =>
          (s.wrapperExit = s.childExit /\ s.brokenPipe = (~s.writeCompleted)))
====
