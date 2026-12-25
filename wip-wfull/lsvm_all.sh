#!/bin/bash
# Everything of lean-svm (REV or newest main): modules, Examples, scripts/build-and-test.sh, svm-runner tests, speed list. A Percolator round waits for it.
D=/home/ubuntu/percolator-wip-backup-20261223/wfull-scripts; W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; O=$W/round-lsvm.out
export CARGO_TARGET_DIR=$W/cargo-lsvm CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4 LEAN_NUM_THREADS=${JOBS:-12}
bash $D/build_lsvm.sh >$O 2>&1; e=$?; cd /home/ubuntu/lsvm-full; c=$(git rev-parse --short=8 HEAD); L=$W/lsvm-$c
if [ $e = 0 ]; then
  rm -rf build; find svm-runner -name '*.rs' -not -path '*/target/*' -exec touch {} +
  S=scripts/build-and-test.sh
  if [ -n "$FAST" ]; then S=$W/bt-fast.sh; python3 - $S <<'P'
import sys  # without the kernel replay (an hour), and on past a failed step
s=open('scripts/build-and-test.sh').read(); s=s[:s.index('echo "=== 1b.')]+s[s.index('echo "=== 2. Compile'):]
open(sys.argv[1],'w').write(s.replace('set -euo pipefail','set -uo pipefail\ntrap \'echo "STEP FAILED: $BASH_COMMAND"\' ERR'))
P
  fi
  nice -n 19 bash $S >$L.bt 2>&1; b=$?; grep 'STEP FAILED' $L.bt >>$O; echo "build-and-test exit $b (known until #255 is fixed: keccak256Entry, PdaReturnData, Blake3Secp256k1, 3 of Issue60Regression refused by --certify)" >>$O; [ $b = 0 ] || tail -15 $L.bt >>$O
  nice -n 19 cargo test --manifest-path svm-runner/Cargo.toml --release --no-fail-fast >$L.tests 2>&1; t=$?; echo "svm-runner tests exit $t" >>$O; grep -E '^test result|FAILED|panicked|^error' $L.tests >>$O
  bash $W/speed.sh $c /home/ubuntu/lsvm-full/.lake/build /home/ubuntu/lsvm-full >>$O 2>&1; v=$?; e=$((b|t|v))
fi
echo "lean-svm $c finished exit $e $(date +%T)" >>$O; [ $e = 0 ] || cp $O $W/RED-lsvm-$c
