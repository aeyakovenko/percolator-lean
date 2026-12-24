#!/bin/bash
# usage: first_error.sh <commit8> ; up to 580 s, until the module build of that round has an error or ends
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; L=$W/fm-$1.log; s=$SECONDS; n=$(grep -cE '^(✖|error|warning)' $L)
while [ $((SECONDS-s)) -lt 580 ] && [ $(grep -cE '^(✖|error|warning)' $L) = $n ] && ! grep -q '^modules exit' $W/round-$1.out; do sleep 4; done
date +%T; grep -A12 -E '^(error|warning)' $L | cut -c1-300 | head -70; tail -1 $L | cut -c1-120; cat $W/round-$1.out | cut -c1-200
