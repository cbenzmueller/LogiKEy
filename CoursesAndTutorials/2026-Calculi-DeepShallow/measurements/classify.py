import json,re,glob,collections,subprocess
import os
R=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','..'))
import sys
cs=json.load(open(sys.argv[1]))
# dev sources: HEAD plus historical versions at each commit (names may have been renamed later)
src=''
for p in glob.glob(R+'/Isabelle/FaithfulPMLinHOL/**/*.thy',recursive=True): src+=open(p).read()+'\n'
for c in ['6938694','9576383','6c604a2','2fd1167']:
    files=subprocess.run(['git','ls-tree','-r','--name-only',c,'Isabelle/FaithfulPMLinHOL'],cwd=R,capture_output=True,text=True).stdout.split()
    for f in files:
        if f.endswith('.thy'):
            src+=subprocess.run(['git','show',c+':'+f],cwd=R,capture_output=True,text=True).stdout+'\n'
kw=r'(?:lemma|theorem|corollary|proposition|lemmas|definition|fun|function|primrec|inductive|inductive_set|abbreviation|datatype|locale|interpretation|sublocale|consts|type_synonym|record|named_theorems)'
names=set(re.findall(kw+r'\s+(?:\([^)]*\)\s*)?([\w\'.]+)',src))
labels=set(re.findall(r'([\w\'.]+)\s*:(?!:)',src))
cases=set(re.findall(r'case\s*\(?\s*([\w\'.]+)',src))
consts=set(re.findall(r'\b([\w\']+)\s*::',src))  # constants with type decls
ctors=set()
for m in re.finditer(r'datatype[^=]*=(.*?)(?=\n\s*\n|\n(?:lemma|definition|fun|primrec|text|section|subsection|datatype))',src,re.S):
    ctors|=set(re.findall(r'(?:^|\|)\s*([\w\']+)',m.group(1)))
dev=names|labels|cases|consts|ctors
def base(f):
    f=re.sub(r'^local\.','',f)
    b=f
    for suf in ['.simps','.intros','.induct','.cases','.elims','.inducts','.IH','.hyps','.prems','.distinct','.inject','.exhaust','.split','.sel','.case','.rec','.eq_iff','.nchotomy']:
        if b.endswith(suf): b=b[:-len(suf)]
    b=re.sub(r'_def$','',b) if b.endswith('_def') and b[:-4] in dev else b
    return b
res=collections.Counter(); unknown=collections.defaultdict(list); allf=collections.Counter()
for cl in cs:
    for f in cl['facts']:
        allf[f]+=1
        b=base(f)
        parts=b.split('.')
        ok = b in dev or f in dev or (b.endswith('_def') and b[:-4] in dev) or (len(parts)>1 and parts[-1] in dev) or (len(parts)>1 and parts[0] in dev and parts[-1] in dev|{'IH','hyps','prems'})
        if not ok: unknown[f].append((cl['run'],cl['file'].split('/')[-1],cl['athead']))
print('calls',len(cs),'fact occurrences',sum(allf.values()),'distinct',len(allf))
for f,v in sorted(unknown.items()): print(f,v)
print('---- Main matches')
suff=collections.defaultdict(set)
for n in open(sys.argv[2]).read().split():
    ps=n.split('.')
    for i in range(1,len(ps)): suff['.'.join(ps[i:])].add(n)
hits=collections.defaultdict(list)
for cl in cs:
    for f in cl['facts']:
        g=re.sub(r'^local\.','',f)
        if g in suff: hits[g].append((cl['run'],cl['file'].split('/')[-1].replace('PMLinHOL_poly_',''),cl['athead']))
for g,v in sorted(hits.items()):
    print(g, 'DEVNAME' if g in (names|cases|consts|ctors) else ('LABEL' if g in labels else 'notdev'), sorted(suff[g])[:3], len(v), v[:4])
