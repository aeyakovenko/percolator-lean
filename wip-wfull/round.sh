#!/bin/bash
# Start of every round: backup, notes, push the worker branches, delete the merged ones.
D=$(dirname "$(readlink -f "$0")")
[ "$1" = nobackup ] || bash "$D/backup.sh"
bash "$D/notes.sh"; bash "$D/push-branches.sh"; bash "$D/delete-merged-branches.sh" go
