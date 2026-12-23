import re,subprocess,sys
O='160f15afc29f4ea0ca40ce51f6b736fce0ae0853';T='46de285d00e855e462e9e75bb1d373c267119b5e';R='/home/ubuntu/perc-pin2/'
L=R+'.lake/packages/lean-svm'
def sh(rev,f):
    r=subprocess.run(['git','-C',L,'show',f'{rev}:{f}'],capture_output=True,text=True); return r.stdout.split('\n') if r.returncode==0 else None
c={}
def get(rev,f):
    if (rev,f) not in c: c[rev,f]=sh(rev,f)
    return c[rev,f]
bad=0
def ln(f,n):
    global bad
    a,b=get(O,f),get(T,f)
    if b is None: print('FILE GONE',f); bad+=1; return n
    x=a[n-1]
    hits=[i+1 for i,l in enumerate(b) if l==x]
    if len(hits)==1: return hits[0]
    k=re.match(r'\s*(?:@\[[^\]]*\]\s*)?(?:private |noncomputable |protected )*(theorem|def|abbrev|structure|inductive|instance|lemma)\s+(\S+)',x)
    if k:
        hits=[i+1 for i,l in enumerate(b) if re.search(r'\b'+k[1]+r'\s+'+re.escape(k[2])+r'(?![\w.])',l)]
        if len(hits)==1: return hits[0]
    if hits:
        import difflib
        for t,i1,i2,j1,j2 in difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes():
            if t=='equal' and i1<=n-1<i2: return j1+n-i1
    print('CHECK',f,n,repr(x),hits); bad+=1; return n
docs=subprocess.check_output(['git','-C',R,'grep','-lE',O+'|'+O[:7]+'|'+T,'--','*.md'],text=True).split()
moved=0
for d in docs:
    s=open(R+d).read()
    old=subprocess.check_output(['git','-C',R,'show','origin/main:'+d],text=True)
    if d in('README.md','INVARIANTS.md'): s=old
    def f(m):
        global moved
        a=int(m[2]);n=ln(m[1],a); r=f'{T}/{m[1]}#L{n}'
        if m[3]:
            e=ln(m[1],int(m[3][2:])); r+=f'-L{e}'
        moved+= n!=a
        return r
    s=re.sub(O+r'/([\w/.]+)#L(\d+)(-L\d+)?',f,s)
    for m in set(re.findall(O+r'/([\w/.]+\.\w+)',s)):
        if get(T,m) is None: print('FILE GONE',d,m)
    s=s.replace(O,T).replace(O[:7],T[:7]); open(R+d,'w').write(s)
print('moved',moved,'bad',bad,docs)
