#!/bin/bash
# Checks the files that derive old promises from the new pages: all of them (every wip-*/ folder), or the ones named as
# arguments, from the repository's root. Builds the pages first. Fails on an error, a `sorry`, or a declaration that rests
# on an axiom beyond the three standard ones, whether the file prints its axioms or not.
cd "$(dirname "$0")/../.." || exit 1
files=${*:-$(find wip-*/ -name '*.lean' | sort)}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-8}
# An import that is not on this tree fails its own file below, not the whole run.
pages=$(cat $files | grep '^import Percolator' | awk '{print $2}' | sort -u |
  while read -r m; do [ -f "${m//.//}.lean" ] && echo "$m"; done)
# Lean would load the old build of a page that no longer builds.
nice lake build $pages >/dev/null || { echo "FAIL: the pages do not build"; exit 1; }
audit='
open Lean Elab Command in
run_cmd liftTermElabM do
  for (name, _) in (← getEnv).constants.map₂.toList do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "{name} rests on {ax}"
'
copy=$(mktemp --suffix=.lean); trap 'rm -f "$copy"' EXIT
bad=0
for f in $files; do
  # Lean would still find a module that left the tree in an old build.
  gone=$(sed -n 's/^import \(Percolator[^ ]*\).*/\1/p' "$f" | while read -r m; do [ -f "${m//.//}.lean" ] || echo "$m"; done)
  if [ -n "$gone" ]; then echo "FAIL $f"; echo "not on this tree:" $gone; bad=1; continue; fi
  { cat "$f"; echo "$audit"; } > "$copy"
  if nice lake env lean "$copy" >"$copy.log" 2>&1; then echo "ok $f"
  else echo "FAIL $f"; grep -m3 'error' "$copy.log" | cut -c1-200; bad=1; fi
  rm -f "$copy.log"
done
exit $bad
