#!/bin/bash
# Copies wfull's scripts and tables to the branch wfull-notes (folder wip-wfull) and commits. push-branches.sh pushes it.
B=/home/ubuntu/percolator-wip-backup-20261223; T=/home/ubuntu/perc-wfull-notes
cp "$B"/wfull-scripts/* "$T/wip-wfull/" &&
cp "$B"/{protected-files.md,derivation-review.md,custody-exit-promises.md,switch-conditions.md,core-reads-outside-core.md,legacy-inventory.md,legacy-inventory-lean-svm.md,legacy-verdicts.json,count_legacy.py,cut-oracleamm-vault.md} "$T/wip-wfull/" || exit 1
mkdir -p "$T/wip-wfull/governance" && cp "$B"/wfull-derive/governance/*.lean "$T/wip-wfull/governance/" || exit 1
mkdir -p "$T/wip-wfull/insurance" && cp "$B"/wfull-derive/insurance/*.lean "$T/wip-wfull/insurance/" || exit 1
mkdir -p "$T/wip-wfull/limit" && cp "$B"/wfull-derive/limit/*.lean "$T/wip-wfull/limit/" || exit 1
cp "$B"/wfull-derive/*.lean "$B"/wfull-sim/* "$T/wip-wfull/" || exit 1
git -C "$T" add --sparse wip-wfull
git -C "$T" diff --cached --quiet && { echo "notes: nothing new"; exit 0; }
git -C "$T" commit -q --no-verify -m "wip: scripts and inventories of the full builds

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>" && echo "notes committed"
