#!/bin/bash
# usage: current.sh <label> <lean-svm binary> ; certifies Percolator's current programs with another lean-svm. List, hashes and
# compiled modules are of one commit, the last green round (snapshot.sh). A refusal or no result in LIMIT (540) seconds is a
# finding (exit 1), other bytes are only said. Exit 3: no finding, but a program was not checked (library incomplete). CORE=1 takes Core too, CORE=only nothing else, ONLY="a b" these programs.
# The factor compares with the CPU time of percolator ee48b342 on a quiet machine; under load 2x is normal.
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; S=$(realpath $W/lib-green); O=$W/current/$1; mkdir -p $O; cd $O || exit 2; find . -maxdepth 1 -type f -delete
cp $2 ./compiler; export ELAN_TOOLCHAIN=$(cat /home/ubuntu/lsvm-full/lean-toolchain) LEAN_PATH=$S/lsvm:$S/perc
for i in $(seq 60); do [ -s $S/COMMIT ] && break; sleep 10; done; [ -s $S/COMMIT ] || { echo "no snapshot of Percolator"; exit 1; }
echo "current: percolator $(cat $S/COMMIT)"
while read -r _ m e _ o _; do n=$(basename $o .so); [ $n = percolator ] && [ -z "$CORE" ] && continue; [ $n != percolator ] && [ "$CORE" = only ] && continue
  [ -n "$ONLY" ] && ! grep -qw $n <<<"$ONLY" && continue
  ( nice -n 19 timeout ${LIMIT:-540} /usr/bin/time -o $n.t -f %U ./compiler build $m $e -o $n.so --certify >$n.log 2>&1 </dev/null; echo $? >$n.rc ) &
done <$S/list; wait; bad=0
for f in *.rc; do n=${f%.rc}; r=$(cat $f); t=$(tail -1 $n.t); b=$(awk -v n=$n '$1==n{print $2}' /home/ubuntu/percolator-wip-backup-20261223/wfull-scripts/current-baseline)
  v=$(awk -v t="$t" -v b="${b:-0}" -v r=$r 'BEGIN{f=(b>0)?t/b:0; print (r!=0?"FAILED or timeout":(f>=3?"SLOW":"ok")), (b>0?sprintf("%.1fx",f):"")}')
  [ $r != 0 ] && grep -qE 'failed to import|No such file|unknown module|object file .* does not exist' $n.log && v='LIBRARY INCOMPLETE, NOT CHECKED'
  case "$v" in ok*) ;; LIB*) [ $bad = 1 ] || bad=3;; *) bad=1;; esac
  h=$(python3 -c 'import json,sys; print(next((p["sha256"] for p in json.load(open(sys.argv[1])) if p["file"]==sys.argv[2]),""))' $S/programs.json $n.so)
  d=; [ $r = 0 ] && [ -n "$h" ] && { [ "$h" = "$(sha256sum $n.so | cut -d' ' -f1)" ] && d='bytes as pinned' || d='other bytes than the pin'; }
  echo "current $n rc $r cpu ${t}s quiet ${b:--}s $v $d $(grep -hE '^(compile )?error' $n.log | head -1 | cut -c1-250)"; done; exit $bad
