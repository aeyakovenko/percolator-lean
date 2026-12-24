#!/bin/bash
# usage: r2.sh <commit8> ; build-and-test.sh after r1, then keep the ELFs
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; c=$1; until [ -e $W/$c.r1 ]; do sleep 5; done
[ "$(cat $W/$c.r1)" = 0 ] || { echo "r1 red, skipped"; echo 9 >$W/$c.r2; exit 9; }
cd /home/ubuntu/perc-regress2; s=$(date +%s)
CARGO_NET_OFFLINE=true LEAN_NUM_THREADS=12 nice -n 19 bash scripts/build-and-test.sh >$W/$c.bt.log 2>&1
r=$?; echo "build-and-test exit $r $(( $(date +%s)-s ))s"
mkdir -p $W/elf-$c; cp -p build/*.so $W/elf-$c/
grep -nE '^ERROR|^error|FAILED|panicked|CERTIFIED_ARTIFACTS|test result' $W/$c.bt.log | cut -c1-220 | head -30; tail -3 $W/$c.bt.log | cut -c1-300
echo $r >$W/$c.r2; exit $r
