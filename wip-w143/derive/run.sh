#!/bin/bash
# Derivations of the old Core promises from the new pages. Builds the pages, then checks every file. Fails on an error,
# a `sorry`, or an axiom beyond the three standard ones.
cd "$(dirname "$0")/../.." || exit 1
files=$(ls wip-w143/derive/*.lean wip-wrip/derive/*.lean)
export LEAN_NUM_THREADS=8
nice lake build $(cat $files | grep '^import Percolator' | awk '{print $2}' | sort -u) >/dev/null || exit 1
bad=0
for f in $files; do
  out=$(nice lake env lean "$f" 2>&1); code=$?
  if [ $code -ne 0 ] || grep -q sorry <<<"$out" ||
     grep -o 'axioms: \[.*' <<<"$out" | sed 's/axioms: \[//;s/\]//;s/, /\n/g' |
       grep -qvxE 'propext|Classical.choice|Quot.sound'; then
    echo "FAIL $f"; bad=1
  else echo "ok $f"; fi
done
exit $bad
