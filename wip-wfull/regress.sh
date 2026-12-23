#!/bin/bash
# usage: regress.sh <new lean-svm rev, already built in /home/ubuntu/lsvm-full>
# Program ELFs of Percolator's current wfull-main: pinned lean-svm against the new one.
set -uo pipefail
W=/tmp/claude-1000/s/816187769121/scratchpad/wfull
P=/home/ubuntu/perc-382; R=/home/ubuntu/perc-regress; F=/home/ubuntu/lsvm-full
new=$(git -C $F rev-parse "$1") || exit 2
[ "$(git -C $F rev-parse HEAD)" = "$new" ] || { echo "$F is not at $1"; exit 2; }
c=$(git -C $P rev-parse HEAD); old=$(git -C $P/.lake/packages/lean-svm rev-parse HEAD)
O=$W/regress-${new:0:8}; rm -rf "$O"; mkdir -p $O/{old,new}
mods="Core.Dispatch:Core:percolator Matcher:Matcher:matcher OracleAdapter:OracleAdapter:oracle_adapter
RewardModule:RewardModule:reward_module InsuranceModule:InsuranceModule:insurance_module
PercolatorVault:PercolatorVault:percolator_vault EvilMatcher:EvilMatcher:evil_matcher
LimitMatcher:LimitMatcher:limit_matcher OracleAmmMatcher:OracleAmmMatcher:oracle_amm_matcher
EwmaOracle:EwmaOracle:ewma_oracle GovernanceModule:GovernanceModule:governance_module
IncentivesModule:IncentivesModule:incentives_module"
echo "Percolator ${c:0:8}: lean-svm ${old:0:8} against ${new:0:8}"
# compile <tree> <outdir> : binary, library and program oleans all from that tree
compile() { ( cd "$1" || exit 2; bad=0
  for m in $mods; do IFS=: read -r a b o <<<"$m"
    LEAN_PATH=.lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean nice -n 19 \
      .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.$a Percolator.$b.entrypoint \
      -o "$2/$o.so" --certify >"$2/$o.log" 2>&1 || { echo "CERTIFY FAILED $2/$o.log"; bad=1; }
  done; exit $bad ) }
compile $P $O/old; r1=$?
[ -d $R ] || git -C $P worktree add -q --detach $R "$c" || exit 2
cd $R && git checkout -q -f --detach "$c" || exit 2
rm -rf $R/.lake; cp -a --reflink=auto $P/.lake $R/.lake || exit 2
L=$R/.lake/packages/lean-svm
git -C $L fetch -q origin && git -C $L checkout -q -f --detach "$new" || exit 2
rm -rf $L/.lake/build; cp -a --reflink=auto $F/.lake/build $L/.lake/build || exit 2
sed -i "s/$old/$new/g" $R/lakefile.toml $R/lake-manifest.json
s=$(date +%s)
LEAN_NUM_THREADS=20 nice -n 19 lake build $(for m in $mods; do echo Percolator.${m%%:*}; done) lean-svm:lean-svm >$O/build.log 2>&1
b=$?; echo "program sources with the new lean-svm: exit $b, $(( $(date +%s)-s ))s"
[ $b = 0 ] || { grep -nE '^error|^✖' $O/build.log | cut -c1-250 | head; exit 1; }
[ "$(git -C $L rev-parse HEAD)" = "$new" ] || { echo "lake moved the package"; exit 2; }
compile $R $O/new; r2=$?
same=0; diff=0
for m in $mods; do o=${m##*:}
  if cmp -s $O/old/$o.so $O/new/$o.so; then same=$((same+1)); else diff=$((diff+1)); echo "DIFFERENT $o $(stat -c %s $O/old/$o.so 2>&1) $(stat -c %s $O/new/$o.so 2>&1)"; fi; done
echo "same $same different $diff certify old=$r1 new=$r2"
(cd $P && python3 -B scripts/check_certified_artifacts.py --check-build-dir $O/old 2>&1 | tail -3)
[ $diff = 0 ] && [ $r1 = 0 ] && [ $r2 = 0 ]
