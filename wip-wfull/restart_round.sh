#!/bin/bash
# Stops the running Percolator round, so that the loop starts again on the newest main. Built modules stay.
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; D=$(dirname $0); T=/home/ubuntu/perc-switch; o=$(git -C $T rev-parse --short=8 HEAD)
ours() { for p in $(pgrep -x 'lake|lean|leanchecker|lean-svm|cargo'; pgrep -f 'scripts/build-and-test.sh|scripts/check-kernel.sh'); do [ "$(readlink /proc/$p/cwd)" = $T ] && echo $p; done; }
for i in $(seq 60); do kill $(ours) 2>/dev/null; sleep 1; grep -q " $o exit" $W/loop.log && break; done
sleep 2; [ -e $W/RED-$o ] && mv $W/RED-$o $W/done-RED-$o; echo "$(date +%F) $o stopped for a newer main" >>$D/red-rounds.txt
for i in $(seq 90); do c=$(git -C $T rev-parse --short=8 HEAD); [ $c != $o ] && [ -s $W/round-$c.out ] && break; sleep 2; done; echo "now $c"; cat $W/round-$c.out
