#!/bin/bash
# Fresh kernel replay of a root on a snapshot of perc-382, after the running replay and the running lean-svm round.
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; R=/home/ubuntu/perc-replay; P=/home/ubuntu/perc-382; mod=${1:-Percolator}
while pgrep -f 'wfull/r3.sh' >/dev/null || pgrep -f 'wfull/round_lsvm.sh' >/dev/null; do sleep 10; done
c=$(git -C $P rev-parse HEAD); [ "$(cat $W/${c:0:8}.r1)" = 0 ] || { echo "perc-382 is not at a green build"; exit 2; }
[ -d $R ] || git -C $P worktree add -q --detach $R $c || exit 2
cd $R && git checkout -q -f --detach $c || exit 2
rm -rf .lake; mkdir .lake; cp -a --reflink=auto $P/.lake/build .lake/build; cp -a --reflink=auto $P/.lake/packages .lake/packages
echo "replay $mod at ${c:0:8} start $(date +%T)"
nice -n 19 /usr/bin/time -v -o $W/replay.time lake env leanchecker --fresh $mod >$W/replay.log 2>&1 & t=$!
while kill -0 $t 2>/dev/null; do sleep 20; for q in $(pgrep -x leanchecker); do [ "$(readlink /proc/$q/cwd)" = $R ] && m=$(ps -o rss= -p $q) && [ "${m:-0}" -gt 157286400 ] && { echo "over 150 GB, stopped"; kill $q; }; done; done
wait $t; r=$?; echo "exit $r end $(date +%T)"; grep -E 'Elapsed|Maximum resident|User time' $W/replay.time; tail -3 $W/replay.log | cut -c1-300; exit $r
