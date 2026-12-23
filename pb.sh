#!/bin/bash
# pb.sh <targets file> <log name>: detached Percolator build, waits up to 580 s
W=/tmp/claude-1000/s/816187769121/scratchpad/w140; cd /home/ubuntu/perc-pin2
if [ -n "$1" ] && [ "$1" != wait ]; then
  [ -f "$1" ] && [ -s "$1" ] || { echo "REFUSED: no target list in $1"; exit 1; }
  for p in $(pgrep -x lake); do [ "$(readlink /proc/$p/cwd)" = /home/ubuntu/perc-pin2 ] && { echo "REFUSED: lake $p already builds in this tree"; exit 1; }; done
  rm -f $W/$2.rc; nohup setsid bash -c "LEAN_NUM_THREADS=${N:-24} nice -n 10 lake build $(tr '\n' ' ' < $1) > $W/$2.log 2>&1 </dev/null; echo rc=\$? > $W/$2.rc" >/dev/null 2>&1 & fi
timeout 580 bash -c "until [ -f $W/$2.rc ]; do sleep 5; done"; cat $W/$2.rc 2>/dev/null || { echo running; tail -1 $W/$2.log | cut -c1-150; }
grep -E "^error" $W/$2.log | cut -c1-230 | head -${H:-60}
