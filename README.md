<div align="center">

# agent-formal-specs

<img src="docs/hero.png" alt="agent-formal-specs pairs seven TLA+ failure-handling models with Lean 4 safety proofs and checks that planted mutants are caught" width="820"/>

[![license](https://img.shields.io/badge/license-MIT-blue)](LICENSE)
[![TLA+](https://img.shields.io/badge/TLA%2B-7_models-4c9aff)](tla)
[![Lean 4](https://img.shields.io/badge/Lean_4-38_theorems-4c9aff)](lean)

**English** · [繁體中文](README.zh-TW.md) · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · [한국어](README.ko.md)

</div>

## What is agent-formal-specs?

Seven small models of failure handling for agent tooling. Each one is a pair: an executable TLA+ state machine with a TLC configuration, and a Lean 4 proof of an associated safety property. One script checks all of them, then breaks each one on purpose to confirm that the checkers notice.

The proofs cover specific abstractions. There is no claim of mechanically proved equivalence between the two languages.

## Quick start

You need Lean 4 with Std, TLC on Java, Rust 2024 and Bash. Expose TLC as `tlc` on your `PATH`. The trace binary embeds the models at build time, so rebuild after you edit them.

```sh
cargo build --locked
cargo test --locked
export PATH="$PWD/target/debug:$PATH"
./verify.sh
```

`verify.sh` ends with this line when everything holds:

```text
7 models, 7 proofs, 15 mutants, 7 conforming and 7 rejected traces
```

## The seven models

| Model | TLC scope | Lean result |
|---|---|---|
| `SingleSendRecovery` | Two attempts, lost request or lost acknowledgement, fenced negative evidence | At most one delivery, exactly one on success, no retry after delivery |
| `InboxCircuitBreaker` | Five ordered files, batches of at most two, halt until a receipt or proven absence | Conservation, batch size, monotone verified count and no dispatch from halt |
| `DailyRiskOrderGate` | Limit of five units, size three, partial fills, cancellations and day rollover | General natural-number reservation and fill accounting, fail-closed admission |
| `AtomicHookSwap` | Five clients, saved preimages, sealed journal, crashes during install and recovery | Exact restoration of arbitrary byte images after reachable changes |
| `SignedTrustOverlay` | Three binary revisions, updates during signing, signature tampering and strict or optional requests | Verified dispatch requires current evidence, stale drafts cannot publish after an update, and strict requests cannot fall back |
| `LazyStdinSignalBridge` | Empty input, one child, one external signal, and fast exits with status 1, 42 or 255 | Empty input spawns no child. The wrapper reaps the child and preserves its exit status whether the write completed or hit a broken pipe |
| `PinnedDescriptorPackage` | Two executable files, changing directory entries and exclusive output creation | The copy reads the validated inode and writes and sets permissions through the same fresh output handle |

Each model lives in `tla/<Model>.tla` with `tla/<Model>.cfg`, its proof in `lean/<Model>.lean`, and a sample trace in `traces/<Model>.json`.

### Properties TLC checks

| Model | Named properties |
|---|---|
| `SingleSendRecovery` | `SingleDelivery`, `NoBlindRetry`, `ExactSuccess`, `Bounded`, and the temporal property `Settles` |
| `InboxCircuitBreaker` | `Conservation`, `Exclusive`, `BatchLimit`, `Ordered`, `Circuit`, `NoDuplicate` |
| `DailyRiskOrderGate` | `Exposure`, `Accounting`, `OrderState`, and the action property `FailClosed` |
| `AtomicHookSwap` | `Durability`, `NoTornWrite`, `Installed`, `Restored`, and the temporal property `Recovery` |
| `SignedTrustOverlay` | `NoUnverifiedLaneSatisfaction`, `MidResignUpdateFailsClosed`, `NoDowngradeToUnproven` |
| `LazyStdinSignalBridge` | `TypeOK`, `ZeroSpawnOnEmptyEOF`, `HandlerInstalled`, `NoOrphanedChildOnWrapperExit`, `ReapedBeforeReturn`, `PollReady`, `FastFailExitCodePreserved` |
| `PinnedDescriptorPackage` | `TypeOK`, `NoFifoBlockAndNoSymlinkFollowAtOpen`, `DescriptorPolicy`, `PackagedInodeEqualsValidatedInode`, `ExclusiveOutputPreventsSymlinkClobber` |

## What the models assume

- **Recovery.** The recovery model assumes trustworthy matching receipts and a fence that prevents a delayed operation from executing after absence is certified. Without evidence an ambiguous submission must wait. Eventual settlement assumes weak fairness.
- **Mailbox.** The mailbox abstracts filesystem claims as atomic moves of file IDs.
- **Orders.** The order model uses abstract units and lets already admitted fills arrive after the input becomes stale.
- **Hooks.** The hook model assumes atomic single-slot writes and eventual cessation of crashes for liveness.
- **Trust overlay.** In `SignedTrustOverlay`, approval belongs to the origin. A successful probe and a signed overlay belong to one immutable binary revision. An update clears the probe and active pin but leaves an in-flight draft intact. Publication compares its pin with the running revision, even if the new binary has passed a probe. Only a new request can opt into unproven dispatch. The model treats the probe and signature check as trusted inputs. Lean allows arbitrarily many updates.
- **Signal bridge.** The signal bridge reads before spawning. Its trace completes a buffered write, then observes a fast child failure and a late hangup. A failure during the write instead requires a broken pipe before polling. The wrapper checks for an available exit status before sending a termination signal.
- **Packaging.** The packaging trace opens one file, validates it, then replaces its path with another file. Even if a dangling link replaces the output name after creation, copying and setting permissions use the original handles. The model allows directory entries to change while inode contents stay fixed.

## What `verify.sh` does

The harness keeps evidence under the temporary directory it prints (`Evidence <dir>`). For each model it:

1. Runs TLC on the baseline (`tlc -workers 1 -noGenerateSpecTE`) and requires `No error has been found`.
2. Refuses any `sorry`, `admit`, `axiom` or `unsafe` in the Lean file, then runs `lean -DwarningAsError=true`.
3. Corrupts an isolated copy of the TLA+ model. The mutant must violate the named invariant.
4. Corrupts an isolated copy of the Lean proof. The mutant must fail the proof.
5. Replays the conforming trace, which must complete.
6. Replays an invalid event sequence, which must reach a TLC deadlock.

A missing checker or a parse error fails the harness. Across seven models and seven proof files (38 theorems), the harness catches 15 mutants (eight TLA+ and seven Lean) and checks seven conforming and seven rejected traces. The eighth TLA+ mutant is an out-of-order batch in `InboxCircuitBreaker`, which must violate `Ordered`.

## Replay a trace

```sh
trace-to-tla traces/SingleSendRecovery.json
trace-to-tla traces/SignedTrustOverlay.json
trace-to-tla traces/LazyStdinSignalBridge.json
trace-to-tla traces/PinnedDescriptorPackage.json
trace-to-tla traces/AtomicHookSwap.json --emit
```

Usage is `trace-to-tla TRACE.json [--emit]`. A successful replay prints `<Model>: <n> steps conform`.

A trace specifies the model and a nonempty array of actions.

```json
{"model":"SingleSendRecovery","steps":["Submit","LostAck",{"event":"Receipt","after":{"delivered":1}}]}
```

- Use action names from the model's `Next`.
- An optional `after` object constrains post-state fields to booleans, natural numbers, identifier strings or sets of naturals expressed as arrays. Unobserved fields follow the model.
- Only declared fields and actions are allowed.
- The generated `Replay` module advances a program counter using the original actions. A blocked action or inconsistent observation prevents progress. Only the final position can stutter.
- Replay checks finite prefixes and safety invariants. Temporal properties run in the full model check.
- Use `--emit` to inspect the module without running TLC.
- Set `TLC` to an absolute executable path for a standalone replay if needed.

## Repository layout

| Path | Contents |
|---|---|
| `tla/` | Seven TLA+ modules and their TLC configurations |
| `lean/` | Seven Lean 4 proof files, 38 theorems |
| `traces/` | One conforming JSON trace per model |
| `src/main.rs` | `trace-to-tla`, the trace replayer (`#![forbid(unsafe_code)]`) |
| `verify.sh` | The full harness: baseline, mutants and replays |

## License

[MIT](LICENSE).
