#!/bin/bash
# usage: lsvm_loop.sh <last checked commit> ; full rounds on the newest lean-svm main, one after the other, with lsvm_all.sh.
# A Percolator round goes first. Red: $W/RED-lsvm-<commit>, the loop goes on with the next commit. Stop: touch $W/STOP-lsvm
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; D=/home/ubuntu/percolator-wip-backup-20261223/wfull-scripts; T=/home/ubuntu/lsvm-full
last=$1; echo $$ >$W/lsvm-loop.pid; rm -f $W/STOP-lsvm
while [ ! -e $W/STOP-lsvm ]; do
  git -C $T fetch -q origin || { sleep 60; continue; }
  c=$(git -C $T rev-parse --short=8 origin/main)
  if [ "$c" = "$last" ] || pgrep -f 'wfull-scripts/(full_main|lsvm_all)\.sh' >/dev/null; then sleep 60; continue; fi
  REV=$c bash $D/lsvm_all.sh; last=$c; cp $W/round-lsvm.out $W/round-lsvm-$c.out; tail -1 $W/round-lsvm.out
done
