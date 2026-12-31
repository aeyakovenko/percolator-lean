#!/bin/bash
# Everything of lean-svm (REV or newest main): modules, Examples, scripts/build-and-test.sh, svm-runner tests, speed list. A Percolator round waits for it.
# With `cargo run` (platform-tools v1.58 in ~/.cache/solana). Left out unless KERNEL=1: the leanchecker replay (an hour).
# The script goes on past a failed step. Failures listed in known-red.txt do not count.
D=/home/ubuntu/percolator-wip-backup-20261223/wfull-scripts; W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; O=$W/round-lsvm.out
export CARGO_TARGET_DIR=$W/cargo-lsvm CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 LEAN_NUM_THREADS=${JOBS:-12}
bash $D/build_lsvm.sh >$O 2>&1; e=$?; cd /home/ubuntu/lsvm-full; c=$(git rev-parse --short=8 HEAD); L=$W/lsvm-$c
if [ $e = 0 ]; then
  # first, because it takes two minutes and finds a slow or refusing compiler
  bash $D/speed.sh $c /home/ubuntu/lsvm-full/.lake/build /home/ubuntu/lsvm-full >>$O 2>&1; v=$?; [ $v = 3 ] && v=0  # 3: something not checked, the line says so
  bash $D/current.sh $c /home/ubuntu/lsvm-full/.lake/build/bin/lean-svm >>$O 2>&1 || { [ $? = 3 ] || v=1; }
  rm -rf build; find svm-runner -name '*.rs' -not -path '*/target/*' -exec touch {} +
  python3 - $W/bt-steps.sh <<'P'
import os, sys
s = open('scripts/build-and-test.sh').read()
if not os.environ.get('KERNEL'):
    s = s[:s.index('echo "=== 1b.')] + s[s.index('echo "=== 2. Compile'):]
# the comparison of two builds must not end the script when a known program is refused
s = s.replace('    exit 1\n', '    continue\n')
s = s.replace('set -euo pipefail', 'set -uo pipefail\ntrap \'echo "STEP FAILED: $BASH_COMMAND"\' ERR')
open(sys.argv[1], 'w').write(s + '\necho "ALL STEPS RUN"\n')
P
  nice -n 19 bash $W/bt-steps.sh >$L.bt 2>&1
  nice -n 19 cargo test --manifest-path svm-runner/Cargo.toml --release --no-fail-fast >$L.tests 2>&1; echo "svm-runner tests exit $?" >>$O
  { grep -hE '^(STEP FAILED|FAIL:|compile error)' $L.bt; grep -hE '^test .* FAILED$|^compile error|^error(\[|: could not)' $L.tests; } | cut -c1-300 | sort | uniq -c >$L.failures
  grep -vF -f $D/known-red.txt $L.failures >$L.new
  echo "known red: $(grep -cF -f $D/known-red.txt $L.failures) lines; other failures: $(wc -l <$L.new)" >>$O; cat $L.new >>$O
  echo "runner: $(grep -hoE '[0-9]+ passed; [0-9]+ failed' $L.tests | awk '{p+=$1;f+=$3}END{print p" passed, "f" failed"}')" >>$O
  python3 -B $D/tests_ran.py /home/ubuntu/lsvm-full $L.tests >$L.ran 2>&1 || cat $L.ran >>$L.new; cat $L.ran >>$O
  grep -q 'ALL STEPS RUN' $L.bt || { echo "the script did not reach its end" | tee -a $L.new >>$O; tail -5 $L.bt >>$O; }
  nice -n 19 bash scripts/check-certify-kernel.sh >$L.certify 2>&1; k=$?; echo "check-certify-kernel exit $k" >>$O
  [ $k = 0 ] || { echo "check-certify-kernel failed" >>$L.new; grep -vE '^info|Replayed' $L.certify | tail -8 >>$O; }
  CORE=only LIMIT=1800 bash $D/current.sh $c-core /home/ubuntu/lsvm-full/.lake/build/bin/lean-svm >>$O 2>&1 || { [ $? = 3 ] || v=1; }
  [ ! -s $L.new ] && [ $v = 0 ]; e=$?
fi
n=$(grep -c "NOT CHECKED" $O); [ $n = 0 ] || echo "NOT CHECKED: $n programs, library incomplete" >>$O
echo "lean-svm $c finished exit $e $(date +%T)" >>$O; [ $e = 0 ] || cp $O $W/RED-lsvm-$c
