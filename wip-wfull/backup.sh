#!/bin/bash
# At the start of every round: scratch folder and uncommitted work of all worktrees. Keeps the last 3 copies.
B=/home/ubuntu/percolator-wip-backup-20261223/rounds; D=$B/$(date +%m%d-%H%M); S=/tmp/claude-1000/s/816187769121/scratchpad; mkdir -p $D/trees
rsync -a --max-size=20m --exclude=.lake --exclude=.git/ --exclude=target/ --exclude='*.olean*' --exclude='*.so' $S/ $D/scratch/ || echo "scratch: rsync $?"
(git -C /home/ubuntu/lean-svm worktree list --porcelain; git -C /home/ubuntu/percolator-lean worktree list --porcelain) | sed -n 's/^worktree //p' | sort -u | while read -r w; do
  [ -d "$w" ] || continue; n=$(echo "$w" | tr / _)
  st=$(git -C "$w" status --porcelain 2>/dev/null) || { echo "no git: $w"; continue; }; [ -n "$st" ] || continue
  git -C "$w" rev-parse HEAD > $D/trees/$n.base; git -C "$w" diff --binary HEAD > $D/trees/$n.patch
  git -C "$w" ls-files -oz --exclude-standard | (cd "$w" && xargs -0 -r -I{} find ./{} -maxdepth 0 -type f -size -20M -print0) | tar -C "$w" --null -T - -czf $D/trees/$n.untracked.tgz 2>/dev/null
done
git -C /home/ubuntu/lean-svm for-each-ref --format='%(objectname) %(refname)' > $D/refs-lean-svm.txt; git -C /home/ubuntu/percolator-lean for-each-ref --format='%(objectname) %(refname)' > $D/refs-percolator.txt
ls -d $B/*/ | sort | head -n -3 | xargs -r rm -rf; echo "backup $D: $(du -sh $D | cut -f1), $(ls $D/trees/*.base 2>/dev/null | wc -l) trees with uncommitted work"
