# Agent formal specifications

Seven small models of failure handling. Each pair contains an executable TLA+
state machine with a TLC configuration and a Lean 4 proof of an associated
safety property. The proofs cover specific abstractions. There is no claim of
mechanically proved equivalence between languages.

| Model | TLC scope | Lean result |
|---|---|---|
| SingleSendRecovery | Two attempts, lost request or lost acknowledgement, fenced negative evidence | At most one delivery, exactly one on success, no retry after delivery |
| InboxCircuitBreaker | Five ordered files, batches of at most two, halt until a receipt or proven absence | Conservation, batch size, monotone verified count and no dispatch from halt |
| DailyRiskOrderGate | Limit of five units, size three, partial fills, cancellations and day rollover | General natural-number reservation and fill accounting, fail-closed admission |
| AtomicHookSwap | Five clients, saved preimages, sealed journal, crashes during install and recovery | Exact restoration of arbitrary byte images after reachable changes |
| SignedTrustOverlay | Three binary revisions, updates during signing, signature tampering and strict or optional requests | Verified dispatch requires current evidence, stale drafts cannot publish after an update, and strict requests cannot fall back |
| LazyStdinSignalBridge | Empty input, one child, one external signal, and fast exits with status 1, 42 or 255 | Empty input spawns no child. The wrapper reaps the child and preserves its exit status whether the write completed or hit a broken pipe |
| PinnedDescriptorPackage | Two executable files, changing directory entries and exclusive output creation | The copy reads the validated inode and writes and sets permissions through the same fresh output handle |

The recovery model assumes trustworthy matching receipts and a fence that
prevents a delayed operation from executing after absence is certified.
Without evidence an ambiguous submission must wait. Eventual settlement
assumes weak fairness. The mailbox abstracts filesystem claims as atomic
moves of file IDs. The order model uses abstract units and lets already
admitted fills arrive after the input becomes stale. The hook model assumes
atomic single-slot writes and eventual cessation of crashes for liveness.

In `SignedTrustOverlay`, approval belongs to the origin. A successful probe and
a signed overlay belong to one immutable binary revision. An update clears the
probe and active pin but leaves an in-flight draft intact. Publication compares
its pin with the running revision, even if the new binary has passed a probe.
Only a new request can opt into unproven dispatch. The model treats the probe
and signature check as trusted inputs. Lean allows arbitrarily many updates.

The signal bridge reads before spawning. Its trace completes a buffered
write, then observes a fast child failure and a late hangup. A failure
during the write instead requires a broken pipe before polling. The wrapper
checks for an available exit status before sending a termination signal.

The packaging trace opens one file, validates it, then replaces its path
with another file. Even if a dangling link replaces the output name after
creation, copying and setting permissions use the original handles. The
model allows directory entries to change while inode contents stay fixed.

## Verify

Install Lean 4 with Std, TLC on Java, Rust 2024 and Bash. Expose TLC as
`tlc` on PATH. The trace binary embeds the models at build time, so rebuild
after editing them.

```sh
cargo build --locked
cargo test --locked
export PATH="$PWD/target/debug:$PATH"
./verify.sh
```

The harness keeps evidence under the printed temporary directory. It checks
the baseline first, then corrupts isolated copies. A TLA+ mutant must violate
the named invariant. A Lean mutant must fail the proof. Each positive trace
must complete and each invalid event sequence must reach a TLC deadlock.
A missing checker or a parse error fails the harness.
Across seven models and seven proof files (38 theorems), the harness catches 15 mutants
(eight TLA+ and seven Lean) and checks seven conforming and seven rejected
traces.

## Replay a trace

```sh
trace-to-tla traces/SingleSendRecovery.json
trace-to-tla traces/SignedTrustOverlay.json
trace-to-tla traces/LazyStdinSignalBridge.json
trace-to-tla traces/PinnedDescriptorPackage.json
trace-to-tla traces/AtomicHookSwap.json --emit
```

A trace specifies the model and a nonempty array of actions.

```json
{"model":"SingleSendRecovery","steps":["Submit","LostAck",{"event":"Receipt","after":{"delivered":1}}]}
```

Use action names from the model's `Next`. An optional `after` object constrains
post-state fields to booleans, natural numbers, identifier strings or sets
of naturals expressed as arrays. Unobserved fields follow the model.
Only declared fields and actions are allowed. The generated module advances
a program counter using the original actions. A blocked action or inconsistent
observation prevents progress. Only the final position can stutter. Replay
checks finite prefixes and safety invariants. Temporal properties run in
the full model check. Use `--emit` to inspect the module without running TLC.
Set `TLC` to an absolute executable path for a standalone replay if needed.
