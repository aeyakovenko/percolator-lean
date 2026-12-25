#!/bin/bash
# Pauses the running Percolator round, runs lsvm_all.sh, lets the round go on.
D=$(dirname $0); T=/home/ubuntu/perc-switch
ours() { for p in $(ls /proc | grep -E '^[0-9]+$'); do [ "$(readlink /proc/$p/cwd 2>/dev/null)" = $T ] && ! tr '\0' ' ' </proc/$p/cmdline 2>/dev/null | grep -q 'loop.sh' && echo $p; done; }
trap 'kill -CONT $(ours) 2>/dev/null' EXIT
kill -STOP $(ours) 2>/dev/null; sleep 1; kill -STOP $(ours) 2>/dev/null
bash $D/lsvm_all.sh
