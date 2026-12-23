#!/bin/bash
# Deletes on GitHub the worker branches from pushed-*.txt whose every commit is in main (same commit or same patch).
# Without "go" it only lists. Branches that others made are not in the lists, so they are never touched.
# A branch that was squashed or changed while landing is not recognized: its worker deletes it after the landing.
D=$(dirname "$(readlink -f "$0")")
for R in /home/ubuntu/lean-svm /home/ubuntu/perc-iss-342; do
  L=$D/pushed-$(basename "$R").txt
  git -C "$R" fetch -q --prune origin
  while read -r b; do
    sha=$(git -C "$R" rev-parse -q --verify "refs/remotes/origin/$b") || continue
    out=$(timeout 20 git -C "$R" cherry refs/remotes/origin/main "$sha") || { echo "skipped $b"; continue; }
    grep -q '^+' <<<"$out" && continue
    # A merge commit is invisible to `git cherry`: keep such a branch unless main contains it.
    if ! git -C "$R" merge-base --is-ancestor "$sha" refs/remotes/origin/main &&
       [ -n "$(git -C "$R" rev-list --merges "refs/remotes/origin/main..$sha")" ]; then echo "kept (merge commits) $b"; continue; fi
    if [ "$1" = go ]; then
      git -C "$R" push -q --no-verify --force-with-lease="refs/heads/$b:$sha" origin ":refs/heads/$b" && echo "deleted $b $sha"
    else echo "merged $b $sha"; fi
  done < "$L"
done
