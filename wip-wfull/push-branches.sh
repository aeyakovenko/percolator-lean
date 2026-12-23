#!/bin/bash
# Pushes every checked-out worker branch with commits that are not on GitHub, under its own name.
# Never pushes main and never touches /home/ubuntu/lean-svm's checkout or other people's trees.
D=$(dirname "$(readlink -f "$0")")
for R in /home/ubuntu/lean-svm /home/ubuntu/perc-iss-342; do
  git -C "$R" fetch -q origin
  git -C "$R" worktree list --porcelain | sed -n 's#^branch refs/heads/##p' | grep -vE '^(main|pr-364-check|feat/.*)$' |
  while read -r b; do
    n=$(git -C "$R" rev-list --count "refs/heads/$b" --not --remotes=origin)
    [ "$n" = 0 ] && continue
    lease=$(git -C "$R" rev-parse -q --verify "refs/remotes/origin/$b")
    git -C "$R" push -q --no-verify --force-with-lease="refs/heads/$b:$lease" origin "refs/heads/$b:refs/heads/$b" &&
      { echo "pushed $b ($n)"; grep -qxF "$b" "$D/pushed-$(basename "$R").txt" || echo "$b" >> "$D/pushed-$(basename "$R").txt"; } || echo "FAILED $b ($n)"
  done
done
