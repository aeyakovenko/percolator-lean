#!/bin/bash
# usage: snapshot.sh <commit> ; copies what current.sh needs from the round tree, all of one built commit: the list of programs,
# their hashes and the compiled modules. The file COMMIT is written last.
S=/tmp/claude-1000/s/816187769121/scratchpad/wfull/lib-green; T=/home/ubuntu/perc-switch; mkdir -p $S/perc $S/lsvm
[ "$(git -C $T rev-parse --short=8 HEAD)" = "$1" ] || { echo "snapshot: the round tree is not at $1"; exit 2; }
: >$S/COMMIT
rsync -a --delete --include='*/' --include='*.olean' --exclude='*' $T/.lake/build/lib/lean/ $S/perc/ &&
rsync -a --delete --include='*/' --include='*.olean' --exclude='*' $T/.lake/packages/lean-svm/.lake/build/lib/lean/ $S/lsvm/ &&
git -C $T show $1:scripts/build-and-test.sh | grep '^build ' >$S/list && git -C $T show $1:programs.json >$S/programs.json &&
echo $1 >$S/COMMIT && echo "snapshot of $1: $(wc -l <$S/list) programs"
