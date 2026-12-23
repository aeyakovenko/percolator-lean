#!/bin/bash
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull
REV=wfull-waterfall bash $W/build_lsvm.sh; r=$?; c=$(git -C /home/ubuntu/lsvm-full rev-parse --short=8 HEAD); echo $r > $W/lsvm-$c.rc; echo "lean-svm $c full build $r"; exit $r
