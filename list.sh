#!/bin/bash
cd /home/ubuntu/perc-pin2; { git ls-files 'Percolator/*.lean' | grep -v Neg | sed 's/\.lean$//;s#/#.#g'; echo lean-svm/lean-svm; echo Percolator; } | sort -u > /tmp/claude-1000/s/816187769121/scratchpad/w140/mods.txt
