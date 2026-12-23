#!/usr/bin/env python3
"""Lines that stay and lines that go in percolator-lean at a commit, by the verdicts of legacy-inventory.md.

usage: count_legacy.py [commit]   (a file that is not in the inventory is new and counts as staying)"""
import json, os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__)); repo = '/home/ubuntu/perc-382'
git = lambda *a: subprocess.check_output(['git', '-C', repo, *a], text=True)
c = sys.argv[1] if len(sys.argv) > 1 else 'origin/main'
v = json.load(open(here + '/legacy-verdicts.json'))
n = {}
for l in git('grep', '-c', '', c, '--', '*.lean').splitlines():
    _, f, k = l.rsplit(':', 2) if l.count(':') == 2 else l.split(':')
    n[f] = int(k)
names = dict(K='stays', C='stays, changes', new='new, stays', X='mixed', D='goes', S='goes, sentence first', P='protected', M='model', **{'?': 'decide'})
t = {}
for f, k in n.items():
    x = v.get(f, 'new'); a = t.setdefault(x, [0, 0]); a[0] += 1; a[1] += k
print(git('log', '-1', '--format=%h %cs', c).strip(), 'total', sum(n.values()))
for x in names:
    if x in t: print(f'  {names[x]:22} {t[x][0]:4} files {t[x][1]:7} lines')
print('  STAY', sum(t.get(x, [0, 0])[1] for x in ('K', 'C', 'new')), ' GO', sum(t.get(x, [0, 0])[1] for x in ('D', 'S')))
