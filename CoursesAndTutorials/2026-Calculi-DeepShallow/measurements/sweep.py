import subprocess, re, glob, json, sys, collections
import os
R=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','..'))
def sh(*a): return subprocess.run(a,cwd=R,capture_output=True,text=True).stdout
commits={'6938694':'run1a','9576383':'run1b','6c604a2':'run2a','2fd1167':'run2b'}
def hunks(c):
    out=sh('git','show',c,'--format=','-U0','--','*.thy')
    res=[];cur=None;f=None
    for l in out.split('\n'):
        if l.startswith('+++ '): f=l[6:]; continue
        if l.startswith('@@'):
            if cur: res.append((hf,cur))
            cur=[]; hf=f; continue
        if l.startswith('+') and cur is not None: cur.append(l[1:])
    if cur: res.append((hf,cur))
    return [(f,'\n'.join(h)) for f,h in res if h]
norm=lambda s:re.sub(r'\s+',' ',s).strip()
head={}
for p in glob.glob(R+'/Isabelle/FaithfulPMLinHOL/**/*.thy',recursive=True):
    head[p]=open(p).read()
headnorm=norm(' '.join(head.values()))
calls=[]
for c,tag in commits.items():
    for f,h in hunks(c):
        calls.append(dict(commit=c,run=tag,file=f,text=h,athead=norm(h) in headnorm))
# strip bracketed attributes and quoted strings
def facts(text):
    t=re.sub(r'\\<open>.*?\\<close>','',text,flags=re.S)
    t=re.sub(r'"[^"]*"','',t)
    # remove nested [] repeatedly
    while True:
        t2=re.sub(r'\[[^\[\]]*\]','',t)
        if t2==t: break
        t=t2
    fs=[]
    # using clauses
    for m in re.finditer(r'\busing\s+(.*?)\bby\b',t,flags=re.S):
        fs+=m.group(1).split()
    for m in re.finditer(r'\bby\s*\((\w+)\b(.*)\)',t,flags=re.S):
        meth,rest=m.group(1),m.group(2)
        rest=re.sub(r'^\s*\([^()]*\)','',rest)  # options like (verit, ccfv_SIG)
        rest=re.sub(r'\b(simp|intro|elim|dest|add|del|split|cong|iff)\s*:',' ',rest)
        rest=re.sub(r'\(\s*[\d,\s-]+\)','',rest)  # (1,2)
        fs+=rest.split()
    fs=[re.sub(r'\(\s*[\d,\s-]+\)$','',x) for x in fs]
    return [x.strip('()') for x in fs if x.strip('()') and x not in ('and',)]
for cl in calls: cl['facts']=facts(cl['text'])
json.dump(calls,open(sys.argv[1],'w'),indent=1)
cnt=collections.Counter((c['run'],c['athead']) for c in calls)
print(cnt)
