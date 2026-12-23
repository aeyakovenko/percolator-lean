#!/bin/bash
cd /home/ubuntu/perc-pin2; W=/tmp/claude-1000/s/816187769121/scratchpad/w140
one(){ .lake/packages/lean-svm/.lake/build/bin/lean-svm "$@" > $W/cert-$(basename $5 .so).log 2>&1 && echo "OK $5" || echo "FAIL $5"; }
export -f one; export W LEAN_PATH=.lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean
nice -n 10 xargs -P 3 -L 1 bash -c 'one "$@"' _ < $W/cert.txt > $W/cert.log 2>&1; echo done > $W/cert.rc
