#!/bin/bash
# usage: full_main.sh <tree> ; every module, build-and-test.sh, check-kernel.sh; JOBS (12) threads, 4 programs at a time
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; cd $1 || exit 2
[ -z "$(git status --porcelain -uno)" ] || { echo dirty; exit 2; }
while pgrep -f "wfull-scripts/(build_lsvm|lsvm_all).sh" >/dev/null; do sleep 10; done
c=$(git rev-parse --short=8 HEAD); export LEAN_NUM_THREADS=${JOBS:-12} CERTIFY_JOBS=4 CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=4
# a target folder that nobody else names: cargo runs a foreign test binary as fresh if another tree built into it
export CARGO_TARGET_DIR=$W/cargo-rounds; find svm-runner/src -name '*.rs' -exec touch {} +
mods=$(git ls-files 'Percolator/*.lean' Percolator.lean | sed 's/\.lean$//; s#/#.#g'); s=$(date +%s)
echo "started $c $(date +%T) modules $(echo "$mods" | wc -l)"
rm -rf build; nice -n 19 lake build --wfail $mods >$W/fm-$c.log 2>&1; a=$?; echo "modules exit $a $(( $(date +%s)-s ))s"; grep -E '^✖|^error|^warning' $W/fm-$c.log | cut -c1-250 | sort -u | head -40; s=$(date +%s)
if [ $a != 0 ]; then { date; grep -A12 -E '^(error|warning)' $W/fm-$c.log | cut -c1-400 | head -80; } >$W/RED-$c; echo "red: tests and kernel check skipped"; exit $a; fi
find svm-runner -name '*.rs' -not -path '*/target/*' -exec touch {} +
nice -n 19 bash scripts/build-and-test.sh >$W/fm-$c.bt 2>&1; b=$?
if [ $b = 0 ]; then python3 -B /home/ubuntu/percolator-wip-backup-20261223/wfull-scripts/tests_ran.py . $W/fm-$c.bt >$W/fm-$c.ran 2>&1; b=$?; cat $W/fm-$c.ran; cat $W/fm-$c.ran >>$W/fm-$c.bt; fi
echo "build-and-test exit $b $(( $(date +%s)-s ))s"
grep -E '^ERROR|^error|FAILED|panicked|CERTIFIED_ARTIFACTS|test result|ORPHANS|sentences|rest on|\[certify\] OK' $W/fm-$c.bt | cut -c1-220; [ $b = 0 ] || tail -5 $W/fm-$c.bt | cut -c1-300; s=$(date +%s)
if [ $b != 0 ]; then { date; tail -60 $W/fm-$c.bt | cut -c1-400; } >$W/RED-$c; echo "red: kernel check skipped"; exit $b; fi
nice -n 19 bash scripts/check-kernel.sh >$W/fm-$c.kernel 2>&1; k=$?; echo "check-kernel exit $k $(( $(date +%s)-s ))s"; tail -3 $W/fm-$c.kernel | cut -c1-300
python3 -B scripts/ops_table.py | tail -5; mkdir -p $W/elf-$c; cp -p build/*.so $W/elf-$c/; exit $((a|b|k))
