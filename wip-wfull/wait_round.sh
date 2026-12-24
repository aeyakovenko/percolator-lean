#!/bin/bash
# usage: wait_round.sh ; up to 585 s, until a new line in loop.log or a new RED file
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; a=$(cat $W/loop.log; ls $W/RED-* 2>/dev/null); s=$SECONDS
while [ $((SECONDS-s)) -lt 585 ] && [ "$a" = "$(cat $W/loop.log; ls $W/RED-* 2>/dev/null)" ]; do sleep 5; done
date +%T; tail -3 $W/loop.log; for f in $W/RED-*; do [ -e $f ] && { echo "== $f"; head -25 $f | cut -c1-300; }; done; tail -4 $(ls -t $W/round-*.out | head -1) | cut -c1-200
