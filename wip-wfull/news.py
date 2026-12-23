import subprocess,re,sys
g=lambda *a:subprocess.run(['git',*a],capture_output=True,text=True).stdout
def dump(ref,folders,out):
  fs=[f for f in g('ls-tree','-r','--name-only',ref).split('\n') if f.endswith('.lean') and re.match(r'Percolator/('+folders+r')/',f)]
  T={f:g('show',f'{ref}:{f}') for f in fs}
  thm=set()
  for f,t in T.items():
    ns=re.search(r'^namespace (\S+)',t,re.M)
    for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+(\S+)\s*(.*?):=',t,re.M|re.S):
      if 'sorry' in t: pass
      ty=m[2]
      # closed statement: type after last top colon
      for n in re.findall(r'[\w.]+',ty.split(':',1)[-1] if ty.startswith(':') else ty): thm.add((n.split('.')[-2:] if '.' in n else [n])[-1] if '.' not in n else '.'.join(n.split('.')[-2:]))
  o=open(out,'w')
  for f in fs:
    if '/Audit/' not in f: continue
    t=T[f]
    hits=[]
    for m in re.finditer(r'(/--(?:(?!-/).)*-/\s*)?^(?:@\[[^\]]*\]\s*)?def (\S+)([^\n]*?): Prop',t,re.M|re.S):
      n=m[2]; short='.'.join(n.split('.')[-2:])
      hits.append((n,'PROVED' if short in thm or (('.' not in n) and n in thm) else 'open  ',re.sub(r'\s+',' ',(m[1] or '-'))[4:330].replace('-/','')))
    if hits:
      print('\n##',f,file=o)
      for h in hits: print('  ',h[1],h[0],':',h[2],file=o)
  o.close()
for ref,fo,out in [("core-op7","Core","/tmp/m-op7"),("wrip-ops-on-core","Core","/tmp/m-wrip"),("w272-close","Insurance","/tmp/m-w272close"),("limit-277","Matchers|LimitBook","/tmp/m-limit")]: dump(ref,fo,out)
