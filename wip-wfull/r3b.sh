#!/bin/bash
# usage: r3.sh <commit8> ; kernel replay after r2
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; c=$1; until [ -e $W/$c.r2 ]; do sleep 5; done
[ "$(cat $W/$c.r1)" = 0 ] || { echo "r1 red, skipped"; exit 9; }
cd /home/ubuntu/perc-regress2; s=$(date +%s); nice -n 19 bash scripts/check-kernel.sh >$W/$c.kernel.log 2>&1
r=$?; echo "check-kernel exit $r $(( $(date +%s)-s ))s"; tail -3 $W/$c.kernel.log | cut -c1-300; exit $r
