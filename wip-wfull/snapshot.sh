#!/bin/bash
# usage: snapshot.sh <commit> ; copies what current.sh needs from the round tree, all of one built commit: the list of programs,
# their hashes and the compiled modules (every file but traces, hashes and .ilean). It goes into a new folder
# lib-<commit>-<time>; files that did not change are hard links into the snapshot before, never into
# the build tree, and every file is read-only: a write in place would change all snapshots. Never build in one, take a real copy. Nothing is deleted here: old ones may go by hand.
# lib-green points to the new copy only after a comparison with the source, else it stays as it was.
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; T=/home/ubuntu/perc-switch
fail() { echo "snapshot of $1 not taken: $2"; exit 2; }
[ "$(git -C $T rev-parse --short=8 HEAD)" = "$1" ] || fail $1 "the round tree is at another commit"
n=lib-$1-$(date +%H%M%S); S=$W/$n; O=$(realpath $W/lib-green); mkdir $S || fail $1 "$S exists"; mkdir $S/perc $S/lsvm
copy() { rsync -a --chmod=Fa-w --exclude='*.trace' --exclude='*.hash' --exclude='*.ilean' --exclude='*.tmp.*' "$@"; }
P=$T/.lake/build/lib/lean/ L=$T/.lake/packages/lean-svm/.lake/build/lib/lean/
copy --link-dest=$O/perc $P $S/perc/ && copy --link-dest=$O/lsvm $L $S/lsvm/ || fail $1 "rsync failed"
[ -z "$(copy -ni $P $S/perc/; copy -ni $L $S/lsvm/)" ] || fail $1 "the copy differs from the source"
git -C $T show $1:scripts/build-and-test.sh | grep '^build ' >$S/list; git -C $T show $1:programs.json >$S/programs.json || fail $1 "no programs.json"
[ -s $S/list ] || fail $1 "no list"; echo $1 >$S/COMMIT; ln -sfn $n $W/lib-green.new && mv -T $W/lib-green.new $W/lib-green || fail $1 "no link"
echo "snapshot of $1: $(wc -l <$S/list) programs in $n"
