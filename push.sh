#!/bin/bash
# after a green build log $1: certify, digests, docs, ops, vm, then push
set -o pipefail; W=/tmp/claude-1000/s/816187769121/scratchpad/w140; cd /home/ubuntu/perc-pin2
grep -q "Build completed successfully" $W/$1.log || { echo "build not green"; exit 1; }
rm -f $W/cert.rc $W/cert.log; $W/cert.sh; [ "$(grep -c ^OK $W/cert.log)" = "$(wc -l < $W/cert.txt)" ] || { echo cert; exit 1; }
python3 -B scripts/check_certified_artifacts.py --check-build-dir build | tail -2 || exit 1
python3 -B scripts/check_docs.py | tail -1 || exit 1
python3 -B scripts/ops_table.py | tail -1 || exit 1
$W/vm.sh; grep -q run=0 $W/vm.rc && grep -q test=0 $W/vm.rc || { echo vm; exit 1; }; grep -h "^test result" $W/vm-test.log
[ -z "$(git status --short)" ] || { echo dirty; exit 1; }
git push origin HEAD:main 2>&1 | tail -1; git fetch -q; echo "main $(git rev-parse --short=8 origin/main) head $(git rev-parse --short=8 HEAD)"; git log --oneline HEAD..origin/main; date -u
