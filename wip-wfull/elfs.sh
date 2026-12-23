#!/bin/bash
# usage: elfs.sh <commit8> ; after the full build: speed list, then the 12 programs certified with the new compiler
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull; F=/home/ubuntu/lsvm-full; P=/home/ubuntu/perc-regress2; c=$1
until [ -e $W/lsvm-$c.rc ]; do sleep 10; done
[ "$(cat $W/lsvm-$c.rc)" = 0 ] || { echo "build red, skipped"; exit 9; }
bash $W/speed.sh $c $F/.lake/build $F; s=$?
export ELAN_TOOLCHAIN=$(cat $F/lean-toolchain); O=$W/elf-lsvm-$c; mkdir -p $O; cd $O || exit 2; e=0
# module, entry and output of every program, from the tree's own build script
mods=$(sed -nE 's/^build (Percolator\.[^ ]+) ([^ ]+) -o build\/([a-z_]+)\.so --certify.*/\1:\2:\3/p' $P/scripts/build-and-test.sh)
[ -n "$mods" ] || { echo "no programs found in build-and-test.sh"; exit 2; }
for m in $mods; do IFS=: read -r a b o <<<"$m"
  LEAN_PATH=$P/.lake/packages/lean-svm/.lake/build/lib/lean:$P/.lake/build/lib/lean nice -n 19 /usr/bin/time -o $o.t -f '%U' timeout 1500 $F/.lake/build/bin/lean-svm build $a $b -o $O/$o.so --certify >$o.log 2>&1; q=$?
  cmp -s $o.so $P/build/$o.so && k=same || k=DIFFERENT; [ $q = 0 ] && [ $k = same ] || e=1; echo "$o rc $q cpu $(tail -1 $o.t)s $k"; done
echo "lean-svm $c speed $s programs $e"; exit $((s|e))
