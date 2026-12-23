#!/bin/bash
# usage: after-lsvm.sh <lean-svm commit8> <output file of its build_lsvm.sh>
# Waits for that build, then speed list and the 12 programs (only if green), then the Percolator round on newest main.
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; D=/home/ubuntu/percolator-wip-backup-20261223/wfull-scripts; c=$1; out=$2
until grep -q '^examples: exit' "$out"; do sleep 15; done
grep -q '^roots: exit 0 ' "$out" && grep -q '^examples: exit 0 ' "$out"; r=$?; echo $r >$W/lsvm-$c.rc
grep -E '^(roots|examples):' "$out"; echo "== compiler check"; bash $W/elfs.sh $c
echo "== Percolator round"; bash $D/round.sh nobackup 2>&1 | grep -iE 'fail|error'
git -C /home/ubuntu/perc-regress2 fetch -q; m=$(git -C /home/ubuntu/perc-regress2 rev-parse --short=8 origin/main)
bash $W/r1b.sh $m; a=$?; bash $W/r2b.sh $m; b=$?; echo "Percolator $m build $a tests $b"; exit $((r|a|b))
