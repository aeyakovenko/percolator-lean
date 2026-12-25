#!/bin/bash
# starts lsvm_all.sh as soon as the running Percolator round ends
while pgrep -f wfull-scripts/full_main.sh >/dev/null; do sleep 1; done
exec bash /home/ubuntu/percolator-wip-backup-20261223/wfull-scripts/lsvm_all.sh
