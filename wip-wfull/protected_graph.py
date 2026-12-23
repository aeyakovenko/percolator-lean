import json,re,subprocess
R='/home/ubuntu/perc-382'
files=subprocess.run(['git','-C',R,'ls-tree','-r','--name-only','origin/main','Percolator'],capture_output=True,text=True).stdout.split()
files=[f for f in files if f.endswith('.lean')]
out=subprocess.run(['git','-C',R,'grep','-hnE','^import Percolator','origin/main','--','x'],capture_output=True,text=True)
g=subprocess.run(['git','-C',R,'grep','-E','^import Percolator','origin/main','--','Percolator'],capture_output=True,text=True).stdout
mod=lambda f:f[:-5].replace('/','.')
imp={}
for l in g.splitlines():
  _,f,i=l.split(':',2); imp.setdefault(mod(f),set()).add(i.split()[1])
clos={}
def cl_(m):
  s=set();st=[m]
  while st:
    x=st.pop()
    for y in imp.get(x,()):
      if y not in s: s.add(y);st.append(y)
  return s
v=json.load(open('/home/ubuntu/percolator-wip-backup-20261223/legacy-verdicts.json'))
print(type(v), list(v.items())[:2] if isinstance(v,dict) else v[:2])
from collections import Counter
print(Counter(v.values()))
B='/home/ubuntu/percolator-wip-backup-20261223/legacy-inventory.md'
land={}
for l in open(B):
  c=[x.strip() for x in l.split('|')]
  if len(c)>=8 and c[1].startswith('`') and c[1].endswith('.lean`'): land['Percolator/'+c[1].strip('`')]=(c[3],c[4],c[6] if len(c)>6 else '')
print(len(land), list(land.items())[:2])
prog=['Core','Vault','Insurance','Incentives','Reward','Governance','Oracles','Matchers']
extra={'Core/':'Core','PercolatorVault':'Vault','InsuranceModule':'Insurance','RewardModule':'Reward','GovernanceModule':'Governance','IncentivesModule':'Incentives','OracleAdapter':'Oracles','EwmaOracle':'Oracles','LimitMatcher':'Matchers','OracleAmmMatcher':'Matchers','Matcher.lean':'Matchers'}
prot=[l.split('|')[1].strip().strip('`') for l in open(B).read().split('## The 47 protected files')[1].split('## Every file')[0].splitlines() if l.startswith('| `')]
print(len(prot))
def progs(f):
  p=f.split('/')
  if p[1] in prog: return {p[1]}
  return {b for a,b in extra.items() if p[1].startswith(a)} 
gone={mod(f):f for f,(verd,_,_) in land.items() if verd.startswith('goes')}
for n in prot:
  m='Percolator.Verify.'+n; cl=cl_(m)
  hit=Counter()
  for x in cl:
    f=x.replace('.','/')+'.lean'
    if x in gone:
      for q in progs(f): hit[q]+=1
  hs=Counter(q for x in cl for q in progs(x.replace('.','/')+'.lean') if not x.split('.')[-1] in ('Audit',) )
  pf=[x.split('.')[-1] for x in cl if x.split('.')[-1] in prot and x!=m]
  print(n,'| old files that go:',dict(hit),'| protected below:',' '.join(sorted(pf)))
P='/home/ubuntu/percolator-wip-backup-20261223/protected-files.md'
def stops(n):
  cl=cl_('Percolator.Verify.'+n); s=set()
  for x in cl:
    if x in gone: s|=progs(x.replace('.','/')+'.lean')
  return ', '.join(p for p in ['Core','Vault','Insurance','Incentives','Reward','Governance','Oracles','Matchers'] if p in s) or 'none'
t=open(P).read()
def r(a,b):
  global t
  assert t.count(a)==1,(t.count(a),a[:60]); t=t.replace(a,b)
L=t.split('\n'); sec=0; nc=[]
for k,l in enumerate(L):
  if l.startswith('## '): sec=int(l[3])
  c=l.split('|')
  if sec in(1,3) and l.startswith('|'):
    if c[1].strip()=='File': c[4]=' Speaks of | Stops compiling when these switch '
    elif c[1].startswith('---'): c[4]='---|---'
    else:
      s=stops(c[1].strip()); c[4]=c[4]+'| '+s+' '
      if 'Core' in s: nc.append(c[1].strip())
    L[k]='|'.join(c)
  if sec==4 and l.startswith('|') and not c[1].startswith('---'):
    if c[1].strip()=='Leaf': c[2]=' Lines | Stops compiling when these switch '
    else:
      s=stops('TypedCertified'+c[1].strip().split(' ')[0]); c[2]=c[2]+'| '+s+' '
      if 'Core' in s: nc.append('leaf '+c[1].strip())
    L[k]='|'.join(c)
  elif sec==4 and c[1:2]==['---']: L[k]='|---|---:|---|---|'
t='\n'.join(L)
print(len([x for x in nc if 'leaf' not in x]), [x for x in nc if 'leaf' in x])
r('## 1. Incentives (switches today): nothing missing','## 1. Incentives (switches today): one small sentence to accept')
i=t.index('- One weak point:'); j=t.index('\n',i)
t=t[:i]+'- **To accept:** "a rate is never above 10,000, in any history" is no sentence of its own any more, so by the rule of this list it is MISSING. What remains: `ApplyRate.Allowed` refuses a higher rate, `OpenPool.Allowed` refuses to open a pool at one, and `ClaimsWithinSchedule` (proved over histories) bounds what is paid out. I recommend to accept this.'+t[j:]
r('By reading, no promise is lost.','By reading, no other promise is lost.')
r("No hurry: neither program switches now |","These programs do not switch now, but TypedOracleAmmSpecs, AbstractCompanionSuite and the leaves OracleAmmMatcher and Matcher import old Core files, so they stop compiling at the Core switch: re-prove them on the new Core pieces or decide then |")
r('PromiseToken2022Trace, part of AbstractSimpleSpecs |','PromiseToken2022Trace, parts of AbstractSimpleSpecs and TypedCompanionFixes (reward) |')
r('is missing too and belongs into no. 1 |','is missing too and belongs into no. 1. For the reward it exists: `InitReward.MintsAreUsable` accepts only SPL Token (main) |')
r('**Before the Core switch: 1, 2, 4 and 5 need an answer or a sentence.** The Core half of 3 breaks then as well, because those proofs run the old Core.',
 '**All six matter before the Core switch.** It stops 28 of the 35 files and 6 of the 12 leaves from compiling (see the table), also files about other programs, because they import old Core files. 1, 2, 4 and 5 need a sentence or a decision. 3 and 6 need a decision: either they wait, and their files go or are repaired with the Core switch, or the sentence comes first.')
r('majority: main. Rest: branch w143-gov-vote, one `sorry` left (`HistoryVault.lean:396`)','majority: main. Double vote, voted coins: branch w143-gov-vote. `TheVaultHoldsEveryStake`: written, its proof still has a `sorry` (`token_keeps`)')
r('Lines are from the inventory','For Core, "branch" means: proved for the new operation alone. That `Core.dispatch` calls it is proved at the switch.\n"Stops compiling" comes from the import graph of main: the file stands, directly or not, on a file that goes with that switch. It is an upper bound; sometimes moving one definition is enough.\nLines are from the inventory')
r('| main (new handlers, not deployed yet) |','| main (new handlers, not deployed yet). That the vault can pay EVERY open receipt, in any history, is said nowhere in the new text; the protected files do not say it either (the unprotected `RewardLiveness` does) |')
r('| TypedCompanionFixes | 314 | After-hours limits, a new vault receipt signs, a cap on reward bids, settling only from a fresh Pyth price | Adapter, Vault, Reward, PropAmm ','| TypedCompanionFixes | 314 | After-hours limits, a new vault receipt signs, a cap on reward bids, settling only from a fresh Pyth price, trailing orders only in an active market | Adapter, Vault, Reward, PropAmm, Limit ')
t=t.rstrip()+'''

## 5. Branches that already change protected files

These need the answer of the user before they land:

| Branch | Protected files that it changes |
|---|---|
| incentives-swap (today) | AbstractIncentivesSpecs, leaf IncentivesModule |
| limit-277 | AbstractCompanionSuite, PromiseCompBackwardSafety, TypedCompanionFixes, TypedEwmaAndOcoSpecs, leaf LimitMatcher |
| w143-gov-vote | AbstractGovernanceSpecs, leaf GovernanceModule |
| w272-close | PromiseInsBufDelayedExitFwd, PromiseInsBufWithdrawCpi, leaf InsuranceModule |
| port-oracles-ewma, ewma-scale | leaf EwmaOracle (port-oracles-ewma also TypedEwmaAndOcoSpecs) |
'''
open(P,'w').write(t)
