# remap line anchors into Percolator files: position in origin/main -> position in the worktree
import re,subprocess,os,difflib
R='/home/ubuntu/perc-pin2/'
g=lambda *a:subprocess.check_output(['git','-C',R,*a],text=True)
ch=set(g('diff','--name-only','origin/main','--','*.lean').split())
ops={}
def mp(f,n):
    if f.endswith('ClosedAccount.lean'): return n
    if f not in ops:
        a=g('show','origin/main:'+f).split('\n'); b=open(R+f).read().split('\n')
        ops[f]=(a,b,difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes())
    a,b,o=ops[f]
    for t,i1,i2,j1,j2 in o:
        if i1<=n-1<i2:
            if t=='equal': return j1+n-i1
            print('CHECK',f,n,a[n-1][:90],'->',b[min(j1+n-1-i1,len(b)-1)][:90]); return min(j1+n-1-i1,len(b)-1)+1
    return n
tot=0
for d in g('ls-files','*.md').split():
    if d in ('ARCHITECTURE.md','AUDIT_CORE.md','INVARIANTS.md'): continue
    s=open(R+d).read()
    def f(m):
        global tot
        p=os.path.normpath(os.path.join(os.path.dirname(d),m[1]))
        if p not in ch: return m[0]
        n=mp(p,int(m[2])); r=f'({m[1]}#L{n}'
        if m[3]: r+=f'-L{mp(p,int(m[3][2:]))}'
        tot+= r!=m[0]; return r
    t=re.sub(r'\(((?:\.\./)*[\w./]+\.lean)#L(\d+)(-L\d+)?',f,s)
    if t!=s: open(R+d,'w').write(t); print(d)
print('remapped',tot)
