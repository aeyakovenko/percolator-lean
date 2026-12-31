#!/bin/bash
# usage: green.sh <commit8 of a green round> ; writes Green and the line counts on the newest main and pushes. Only OPS.md and AUDIT.md.
G=/home/ubuntu/perc-green; c=$1
bash $(dirname $0)/snapshot.sh $c
[ -d $G ] || git -C /home/ubuntu/perc-switch worktree add -q --detach $G origin/main || exit 2
cd $G || exit 2
for try in 1 2 3 4 5; do
  git fetch -q origin && git checkout -q -f --detach origin/main || exit 2
  # a row gets this commit only if the round had the same operation, declared in the same way
  git show $c:OPS.md >/tmp/ops-$c.md && python3 - $c <<'P' || exit 2
import sys
c = sys.argv[1]
def rows(text): return {l.split('|')[1].strip(): l.split('|') for l in text.split('\n') if l.startswith('| ') and l.count('|') == 7}
then, text = rows(open(f'/tmp/ops-{c}.md').read()), open('OPS.md').read()
out = []
for l in text.split('\n'):
    p = l.split('|')
    if l.startswith('| ') and len(p) == 8 and p[5].strip() == 'not yet':
        q = then.get(p[1].strip())
        if q and q[2:5] == p[2:5]: p[5] = f' {c} '; l = '|'.join(p)
    out.append(l)
open('OPS.md', 'w').write('\n'.join(out))
P
  python3 -B scripts/ops_table.py --lines >/dev/null; python3 -B scripts/ops_table.py || { echo "ops_table refuses main"; exit 3; }
  python3 -B scripts/check_docs.py | tail -1
  git diff --quiet && { echo "nothing to write"; exit 0; }
  [ -z "$(git diff --name-only | grep -vxE 'OPS.md|AUDIT.md')" ] || { echo "more than the two files changed"; exit 3; }
  git commit -qam "OPS.md, AUDIT.md: full round green on $c, lines counted again (#386)

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>"
  git push -q origin HEAD:main 2>/dev/null && { echo "pushed $(git rev-parse --short=8 HEAD)"; exit 0; }
  sleep 5
done; echo "main moved five times"; exit 4
