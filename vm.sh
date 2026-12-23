#!/bin/bash
cd /home/ubuntu/perc-pin2; W=/tmp/claude-1000/s/816187769121/scratchpad/w140
B=$(grep -A1 "svm-runner/Cargo.toml --release -- " scripts/build-and-test.sh | tail -1)
nice -n 10 cargo run --offline --manifest-path svm-runner/Cargo.toml --release -- $B > $W/vm-run.log 2>&1; echo run=$? > $W/vm.rc.tmp
nice -n 10 cargo test --offline --manifest-path svm-runner/Cargo.toml --release > $W/vm-test.log 2>&1; echo test=$? >> $W/vm.rc.tmp; mv $W/vm.rc.tmp $W/vm.rc
