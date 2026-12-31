#!/bin/bash
# usage: speed_lib.sh ; the library of speed.sh's three older Percolator programs: percolator a7d72f2b with lean-svm 25e031de.
# It has a folder of its own, because a sync of a working tree's .lake deleted it once. Builds what is missing; exit 0: complete.
S=/home/ubuntu/wfull-speed-lib; W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; exec 9>$W/speed-lib.lock; flock 9
[ "$(git -C $S rev-parse --short=8 HEAD 2>/dev/null)" = a7d72f2b ] || { echo "speed library: $S is not percolator a7d72f2b"; exit 1; }
[ "$(git -C $S/.lake/packages/lean-svm rev-parse --short=8 HEAD 2>/dev/null)" = 25e031de ] || { echo "speed library: not lean-svm 25e031de"; exit 1; }
cd $S; m="Percolator.Matcher Percolator.LimitMatcher Percolator.GovernanceModule"; unset ELAN_TOOLCHAIN
lake build --no-build $m >/dev/null 2>&1 && exit 0
LEAN_NUM_THREADS=${JOBS:-6} nice -n 19 lake build $m >$W/speed-lib.log 2>&1 && { echo "speed library: rebuilt"; exit 0; }
echo "speed library: build failed, see $W/speed-lib.log"; exit 1
