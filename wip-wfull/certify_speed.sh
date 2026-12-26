#!/bin/bash
# usage: certify_speed.sh <built lean-svm tree> [label] ; before every push that touches LowerTrace, SpillCertSynth or CertDump.
# Certifies three older Percolator programs and two test files (speed.sh), then Percolator's current programs (current.sh).
# Red (exit 1): a refusal, no result in time, or 3 times the CPU time of the baseline. CORE=1 LIMIT=1200 takes Core too (20 minutes).
D=/home/ubuntu/percolator-wip-backup-20261223/wfull-scripts; t=$(realpath $1); l=${2:-$(basename $t)}; r=0
[ -x $t/.lake/build/bin/lean-svm ] || { echo "no lean-svm binary in $t"; exit 2; }
bash $D/speed.sh $l $t/.lake/build $t || r=1; bash $D/current.sh $l $t/.lake/build/bin/lean-svm || r=1
[ $r = 0 ] && echo "SPEED LIST GREEN" || echo "SPEED LIST RED"; exit $r
