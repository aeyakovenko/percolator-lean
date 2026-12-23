#!/bin/bash
# start.sh <new lean-svm rev> <branch>: new pin on newest Percolator main
W=/tmp/claude-1000/s/816187769121/scratchpad/w140; cd /home/ubuntu/perc-pin2; L=.lake/packages/lean-svm
git fetch -q; git -C $L fetch -q; [ -z "$(git status --short)" ] || { echo dirty; exit 1; }
O=$(git show origin/main:lake-manifest.json | grep '"rev"' | grep -o '[0-9a-f]\{40\}' | head -1); T=$(git -C $L rev-parse $1)
git switch -q -c $2 origin/main; sed -i "s/$O/$T/g" lakefile.toml lake-manifest.json; git -C $L checkout -q $T
sed -i "2s/O='[0-9a-f]*';T='[0-9a-f]*'/O='$O';T='$T'/" $W/anchors.py; python3 $W/anchors.py | tail -2
$W/list.sh; echo "$O -> $T"; git diff --stat | tail -1
