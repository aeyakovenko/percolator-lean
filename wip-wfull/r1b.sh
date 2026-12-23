#!/bin/bash
# usage: r1.sh <commit> ; full Percolator build of exactly that commit in perc-382
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; cd /home/ubuntu/perc-regress2 || exit 2
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo dirty; exit 2; }
git fetch -q origin; git checkout -q --no-track -B wfull-round $1 || exit 2
c=$(git rev-parse --short=8 HEAD); L=$W/$c.log; rm -f $W/$c.r1 $W/$c.r2
echo "started $c $(date +%T)"; s=$(date +%s)
LEAN_NUM_THREADS=20 nice -n 19 lake build Percolator Percolator.Core.Check Percolator.Verify.TypedCompanionFixes Percolator.Verify.TypedHygieneCheck >"$L" 2>&1
r=$?; echo "$c exit $r $(( $(date +%s)-s ))s lean-svm $(git -C .lake/packages/lean-svm rev-parse --short=8 HEAD)"
git status --porcelain --untracked-files=no
grep -nE '^error|^✖|Build completed|declaration uses' "$L" | cut -c1-250 | head -30
echo $r >$W/$c.r1; exit $r
