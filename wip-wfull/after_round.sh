#!/bin/bash
# usage: REV=<rev> after_round.sh ; full lean-svm build and speed list as soon as the running Percolator round ends (the next round waits for it)
D=$(dirname $0); W=/tmp/claude-1000/s/816187769121/scratchpad/wfull
while pgrep -f wfull-scripts/full_main.sh >/dev/null; do sleep 1; done
bash $D/build_lsvm.sh >$W/round-lsvm.out 2>&1; e=$?; cd /home/ubuntu/lsvm-full; c=$(git rev-parse --short=8 HEAD)
[ $e = 0 ] && { bash $W/speed.sh $c /home/ubuntu/lsvm-full/.lake/build /home/ubuntu/lsvm-full; e=$?; } >>$W/round-lsvm.out 2>&1
echo "lean-svm $c finished exit $e $(date +%T)" >>$W/round-lsvm.out
