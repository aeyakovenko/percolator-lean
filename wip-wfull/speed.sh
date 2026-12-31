#!/bin/bash
# usage: speed.sh <label> <build dir of a lean-svm> <source dir of the same lean-svm>
# The old Insurance is off the list since lean-svm 9c70c8f0: only the deleted cursor path certified it.
# CPU seconds of a fixed list, compared with speed/baseline (c317961f). Factor >= 3 or a failure is a finding (exit 1).
# Exit 3: no finding, but a program was not checked, because its Percolator library is incomplete.
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; S=$W/speed; l=$1; B=$2; src=$3; P=/home/ubuntu/wfull-speed-lib/.lake
bash /home/ubuntu/percolator-wip-backup-20261223/wfull-scripts/speed_lib.sh
Q=$P/packages/lean-svm/.lake/build/lib/lean:$P/build/lib/lean; mkdir -p $S/$l; cd $S/$l || exit 2; rm -f *.t
export ELAN_TOOLCHAIN=$(cat /home/ubuntu/lsvm-full/lean-toolchain)
run() { n=$1; lp=$2; shift 2; LEAN_PATH=$lp nice -n 19 timeout 1500 /usr/bin/time -o $n.t -f '%U' "$@" >$n.log 2>&1; echo $? >$n.rc; }
prog() { run $1 $2 $B/bin/lean-svm build $3 $4 -o $1.so --certify; }
prog ExactAccounts $B/lib/lean LeanSVM.Verify.ExactAccountsTest LeanSVM.Verify.ExactAccountsTest.table
prog Matcher $Q Percolator.Matcher Percolator.Matcher.entrypoint
prog LimitMatcher $Q Percolator.LimitMatcher Percolator.LimitMatcher.entrypoint
prog Governance $Q Percolator.GovernanceModule Percolator.GovernanceModule.entrypoint
for m in DispatchCertTest QueryTrailingTest; do ( cd $src && LEAN_PATH=$B/lib/lean nice -n 19 timeout 1500 /usr/bin/time -o $S/$l/$m.t -f '%U' lean LeanSVM/Verify/$m.lean >$S/$l/$m.log 2>&1; echo $? >$S/$l/$m.rc ) & done; wait
bad=0; for f in *.rc; do n=${f%.rc}; t=$(tail -1 $n.t); b=$(awk -v n=$n '$1==n{print $2}' /home/ubuntu/percolator-wip-backup-20261223/wfull-scripts/speed-baseline 2>/dev/null)
  v=$(awk -v t="$t" -v b="${b:-0}" -v r=$(cat $f) 'BEGIN{f=(b>0)?t/b:0; print (r!=0?"FAILED or timeout":(f>=3?"SLOW":"ok")), sprintf("%.1fx",f)}')
  case $n in Matcher|LimitMatcher|Governance) [ $(cat $f) != 0 ] && grep -qE 'failed to import|No such file|unknown module|object file .* does not exist' $n.log && v='LIBRARY INCOMPLETE, NOT CHECKED';; esac
  echo "$n rc $(cat $f) cpu ${t}s baseline ${b:--}s $v"; case "$v" in ok*) ;; LIB*) [ $bad = 1 ] || bad=3;; *) bad=1;; esac; done; exit $bad
