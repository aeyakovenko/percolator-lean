#!/bin/bash
# Full rounds on percolator-lean main, one after the other. Green: green.sh. Red: first errors in $W/RED-<commit>. Stop: touch $W/STOP
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; D=/home/ubuntu/percolator-wip-backup-20261223/wfull-scripts; T=/home/ubuntu/perc-switch
last=${1:-none}; cd $T || exit 2; echo $$ >$W/loop.pid
while [ ! -e $W/STOP ]; do
  bash $D/round.sh nobackup >$W/sweep.log 2>&1; grep -i fail $W/sweep.log
  git fetch -q origin || { sleep 60; continue; }
  c=$(git rev-parse --short=8 origin/main)
  if [ $last != none ] && [ -z "$(git diff --name-only $last $c | grep -vxE 'OPS.md|AUDIT.md')" ]; then sleep 120; continue; fi
  [ -z "$(git status --porcelain -uno)" ] || { echo "round tree is dirty" | tee $W/RED-$c; exit 2; }
  git checkout -q --detach $c; last=$c
  r=$(sed -nE 's/.*"rev": "([0-9a-f]+)".*/\1/p' lake-manifest.json | head -1); P=.lake/packages/lean-svm
  if [ "$(git -C $P rev-parse HEAD)" != "$r" ]; then
    git -C $P fetch -q origin; git -C $P checkout -q --detach $r || { echo "pin $r: cannot check it out" | tee $W/RED-$c; exit 2; }
    [ "$(git -C /home/ubuntu/lsvm-full rev-parse HEAD)" = "$r" ] && rsync -a --exclude Examples /home/ubuntu/lsvm-full/.lake/build/ $P/.lake/build/
  fi
  find .lake/build/lib/lean/Percolator -name '*.olean' | while read -r f; do m=${f#.lake/build/lib/lean/}; m=${m%.olean}; [ -e $m.lean ] || rm -f .lake/build/lib/lean/$m.*; done
  bash $D/full_main.sh $T >$W/round-$c.out 2>&1; e=$?; echo "$(date +%T) $c exit $e"
  if [ $e = 0 ]; then bash $D/green.sh $c 2>&1 | tee -a $W/round-$c.out; [ ${PIPESTATUS[0]} = 0 ] || tail -3 $W/round-$c.out >$W/RED-$c
  else { cat $W/round-$c.out; grep -h -A12 -E '^error|^ERROR' $W/fm-$c.log $W/fm-$c.bt 2>/dev/null | head -80; } >$W/RED-$c; fi
done
