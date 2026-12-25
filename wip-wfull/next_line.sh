#!/bin/bash
# usage: next_line.sh <file> ; up to 585 s, until the file gets a new line or a RED file appears; then prints its end
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; s=$SECONDS; n=$(wc -l <$1 2>/dev/null || echo 0)
while [ $((SECONDS-s)) -lt 585 ] && [ "$(wc -l <$1 2>/dev/null || echo 0)" = "$n" ] && ! ls $W/RED-* >/dev/null 2>&1; do sleep 4; done
date +%T; ls $W/RED-* 2>/dev/null; tail -${2:-8} $1 | cut -c1-220
