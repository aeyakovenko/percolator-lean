#!/bin/bash
# Full build of newest lean-svm origin/main; waits until this worker's Percolator build is over.
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull
T=/home/ubuntu/lsvm-full
while pgrep -f "$W/build_main.sh" >/dev/null; do sleep 10; done
cd $T || exit 2
[ -z "$(git status --porcelain -uno)" ] || { echo "tree dirty"; exit 2; }
git fetch -q origin && git checkout -q --detach ${REV:-origin/main} || exit 2
c=$(git rev-parse --short=8 HEAD); L=$W/lsvm-$c.log
echo "started lean-svm $c $(date +%T)"; s=$(date +%s)
LEAN_NUM_THREADS=${JOBS:-12} nice -n 19 lake build --wfail LeanSVM LeanSVM.Verify Tests lean-svm LeanSVM.Verify.HygieneCheck LeanSVM.Verify.StructFrameAuto LeanSVM.Svm.DeclStage >"$L" 2>&1
r=$?; echo "roots: exit $r duration $(( $(date +%s)-s ))s"; s=$(date +%s)
LEAN_NUM_THREADS=${JOBS:-12} nice -n 19 lake build Examples Examples.CpiKeyResolution Examples.ShadowCert Examples.ShadowCertMacro >"$L.examples" 2>&1
e=$?; echo "examples: exit $e duration $(( $(date +%s)-s ))s"
grep -nE '^error|^✖|Build completed|declaration uses|^warning' "$L" "$L.examples" | cut -c1-300 | tail -40
exit $(( r | e ))
