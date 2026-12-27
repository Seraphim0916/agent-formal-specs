#!/usr/bin/env bash
# Run with tlc, lean and the built trace-to-tla on PATH.
set -euo pipefail
cd "$(dirname "$0")"
command -v tlc lean trace-to-tla
work=$(mktemp -d "${TMPDIR:-/tmp}/model-check.XXXXXXXX")
printf 'Evidence %s\n' "$work"

verify() {
    local name=$1 edit=$2 invariant=$3 proof=$4 bad=$5
    local dir="$work/$name"
    mkdir "$dir"
    cp "tla/$name.cfg" "tla/$name.tla" "$dir/"
    (cd "$dir" && tlc -workers 1 -noGenerateSpecTE "$name") > "$dir/model.txt" 2>&1
    grep -q 'No error has been found' "$dir/model.txt"
    if grep -Eq '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe)([^[:alnum:]_]|$)' "lean/$name.lean"; then
        echo "Unproved declaration in $name" >&2; exit 1
    fi
    lean -DwarningAsError=true "lean/$name.lean" > "$dir/proof.txt" 2>&1
    printf '%s model and proof OK. ' "$name"
    grep 'distinct states found' "$dir/model.txt" | tail -1

    sed "$edit" "tla/$name.tla" > "$dir/$name.tla"
    if (cd "$dir" && tlc -workers 1 -noGenerateSpecTE "$name") > "$dir/mutant.txt" 2>&1; then
        echo "TLA+ mutant survived" >&2; exit 1
    fi
    grep -Fq "Invariant $invariant is violated" "$dir/mutant.txt"
    sed "$proof" "lean/$name.lean" > "$dir/$name.lean"
    if lean "$dir/$name.lean" > "$dir/lean-mutant.txt" 2>&1; then
        echo "Lean mutant survived" >&2; exit 1
    fi
    grep -Ei 'unsolved goals|omega could not prove|tactic .omega. failed|type mismatch|contradiction' "$dir/lean-mutant.txt" > /dev/null
    echo "Caught TLA+ ($invariant) and Lean mutants"
    trace-to-tla "traces/$name.json"
    printf '{"model":"%s","steps":%s}\n' "$name" "$bad" > "$dir/invalid.json"
    if trace-to-tla "$dir/invalid.json" > "$dir/reject.txt" 2>&1; then
        echo "Invalid replay accepted" >&2; exit 1
    fi
    grep -q 'Deadlock reached' "$dir/reject.txt"
    echo "Rejected invalid replay"
}

verify SingleSendRecovery 's/phase = "uncertain" .* delivered = 0$/phase = "uncertain"/' NoBlindRetry \
    's/\.done (n + 1)/.done (n + 2)/' '["Submit","LostAck","Submit"]'
verify InboxCircuitBreaker 's/first+1/first+1,first+2/' BatchLimit \
    's/(limit : b ≤ 2)/(limit : b ≤ 3)/' '["Claim","Dispatch","Ambiguous","Dispatch"]'
verify DailyRiskOrderGate 's/used + 3 <= Limit/used <= Limit/' Exposure \
    's/(used + qty) size/(used + qty + qty) size/' '["Place"]'
verify AtomicHookSwap 's/= saved\[cursor\]/= After[cursor]/' Restored \
    's/if s.sealed then/if false then/' '["Look","Backup","Journal"]'
verify SignedTrustOverlay 's/staged = revision$/staged # 0/' MidResignUpdateFailsClosed \
    's/: Prop := s.staged = s.revision/: Prop := s.staged ≠ 0/' \
    '["ApproveOrigin","ProbePass","StageOverlay","AutoUpdate","PublishOverlay"]'
verify LazyStdinSignalBridge 's/!\.disposition = "handler"/!.disposition = inherited/' HandlerInstalled \
    's/wrapperExit := some c }/wrapperExit := some 0 }/' \
    '["NonEmptyPayload","AdvanceWrite","FastFail","Poll"]'
verify PinnedDescriptorPackage 's/!\.packagedInode = s.fd/!.packagedInode = path/' PackagedInodeEqualsValidatedInode \
    's/abbrev pack := packageWith fromDescriptor/abbrev pack := packageWith copyfile/' \
    '[{"event":"SwapSource","after":{"path":"inode_a"}},"OpenSource","Fstat","Approve","Prepare",{"event":"SwapTarget","after":{"target":"DanglingSymlink"}},"OpenXb","Copy"]'
dir="$work/InboxCircuitBreaker"
sed 's/first+1/first+2/' tla/InboxCircuitBreaker.tla > "$dir/InboxCircuitBreaker.tla"
if (cd "$dir" && tlc -workers 1 -noGenerateSpecTE InboxCircuitBreaker) > "$dir/order.txt" 2>&1; then
    echo "Out-of-order batch survived" >&2; exit 1
fi
grep -Fq 'Invariant Ordered is violated' "$dir/order.txt"
echo "Caught out-of-order batch"
echo "7 models, 7 proofs, 15 mutants, 7 conforming and 7 rejected traces"
