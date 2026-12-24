#!/bin/bash
# Checks the files that derive old promises from the new pages: all of them (every wip-*/ folder), or the ones named as
# arguments, from the repository's root. Builds the pages first. Fails on an error, a `sorry`, an axiom beyond the three
# standard ones, or a file that prints no axioms.
cd "$(dirname "$0")/../.." || exit 1
files=${*:-$(find wip-*/ -name '*.lean' | sort)}
export LEAN_NUM_THREADS=8
# An import that is not on this tree fails its own file below, not the whole run.
pages=$(cat $files | grep '^import Percolator' | awk '{print $2}' | sort -u |
  while read -r m; do [ -f "${m//.//}.lean" ] && echo "$m"; done)
nice lake build $pages >/dev/null
bad=0
for f in $files; do
  out=$(nice lake env lean "$f" 2>&1); code=$?
  if [ $code -ne 0 ] || grep -q sorry <<<"$out"; then echo "FAIL $f"; bad=1
  elif grep -o 'axioms: \[.*' <<<"$out" | sed 's/axioms: \[//;s/\]//;s/, /\n/g' |
       grep -qvxE 'propext|Classical.choice|Quot.sound'; then echo "FAIL $f: other axioms"; bad=1
  elif ! grep -qE 'axioms' <<<"$out"; then echo "FAIL $f: prints no axioms"; bad=1
  else echo "ok $f"; fi
done
exit $bad
