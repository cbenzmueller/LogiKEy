import itertools
for n in (2,3):
  W=range(n); pairs=[(a,b) for a in W for b in W]
  models=[]
  for bits in itertools.product([0,1],repeat=len(pairs)):
    R={p for p,b in zip(pairs,bits) if b}
    if not all(any((x,y) in R for y in W) for x in W): continue
    if not all((x,z) in R for (x,y) in R for (y2,z) in R if y==y2): continue
    if not all((y,z) in R for (x,y) in R for (x2,z) in R if x==x2): continue
    for V in itertools.product([0,1],repeat=n):
      for w in W:
        if V[w]==0 and all(V[v] for v in W if (w,v) in R):
          models.append((frozenset(R),V,w))
  canon=set()
  for R,V,w in models:
    forms=[]
    for perm in itertools.permutations(W):
      forms.append((tuple(sorted((perm[a],perm[b]) for a,b in R)), tuple(V[perm.index(i)] for i in W), perm[w]))
    canon.add(min(forms))
  print(n,len(models),len(canon))
