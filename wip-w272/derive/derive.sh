#!/usr/bin/env bash
# derive.sh: the old promises of ops 1, 4, 5, 6 (main at 3dfc32d9) derived from the new ones, against the worktree's build
M=/home/ubuntu/percolator-wip-backup-20261223/w272/derive
cd /home/ubuntu/perc-dsl-adapter
for n in ${*:-OldRequest OldCancel OldForfeit OldDeposit OldCall DeriveCancel DeriveExit DeriveDeposit DeriveRest}; do
  echo "== $n"
  LEAN_PATH=.lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean:$M nice -n 10 "$(lake env which lean)" --root=$M -o $M/$n.olean $M/$n.lean 2>&1 | grep -v "^info" | cut -c1-300 | head -40
done
