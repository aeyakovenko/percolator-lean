#!/bin/bash
# usage: current.sh <label> <lean-svm binary> ; certifies Percolator's current programs, compiled modules of perc-switch, with
# another lean-svm: a refusal or no result in LIMIT (540) seconds is a finding, other bytes are only said. CORE=1 takes Core too, CORE=only nothing else.
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; T=/home/ubuntu/perc-switch; O=$W/current/$1; mkdir -p $O; cd $O || exit 2; rm -f *
cp $2 ./compiler; export ELAN_TOOLCHAIN=$(cat /home/ubuntu/lsvm-full/lean-toolchain)
export LEAN_PATH=$T/.lake/packages/lean-svm/.lake/build/lib/lean:$T/.lake/build/lib/lean
while read -r _ m e _ o _; do n=$(basename $o .so); [ $n = percolator ] && [ -z "$CORE" ] && continue; [ $n != percolator ] && [ "$CORE" = only ] && continue
  ( nice -n 19 timeout ${LIMIT:-540} /usr/bin/time -o $n.t -f %U ./compiler build $m $e -o $n.so --certify >$n.log 2>&1 </dev/null; echo $? >$n.rc ) &
done < <(grep -E '^build ' $T/scripts/build-and-test.sh); wait; bad=0
for f in *.rc; do n=${f%.rc}; r=$(cat $f); t=$(tail -1 $n.t); b=$(awk -v n=$n '$1==n{print $2}' /home/ubuntu/percolator-wip-backup-20261223/wfull-scripts/current-baseline)
  v=$(awk -v t="$t" -v b="${b:-0}" -v r=$r 'BEGIN{f=(b>0)?t/b:0; print (r!=0?"FAILED or timeout":(f>=3?"SLOW":"ok")), (b>0?sprintf("%.1fx",f):"")}')
  case "$v" in ok*) ;; *) bad=1;; esac
  echo "current $n rc $r cpu ${t}s pin ${b:--}s $v $(grep -h '^compile error' $n.log | cut -c1-250)$([ $r = 0 ] && ! cmp -s $n.so $T/build/$n.so && echo 'other bytes than the pin')"; done; exit $bad
