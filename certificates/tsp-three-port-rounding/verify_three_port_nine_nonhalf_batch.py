"""Verify saved nine-slot states and vertex ranks; standard library only."""
from fractions import Fraction as F
from collections import Counter
from itertools import permutations, product
from math import lcm
from pathlib import Path
import json

P={0,1,2}; U={(3,4),(5,6),(7,8)}
cases=json.loads(Path(__file__).with_name('nine-slot-nonhalf-samples.json').read_text())

symmetry=[p+tuple(v for pair,r in zip(q,flip) for v in pair[::1-2*r])
          for p in permutations(P) for q in permutations(sorted(U))
          for flip in product(range(2),repeat=3)]
seen=set()
hist=Counter()
for C in cases:
    y={(a,b):F(w) for a,b,w in C['support']}
    H=y|{g:F(1) for g in sorted(U)}
    E=list(y); k=C['k']; L=C['denominator']
    if L!=lcm(*(v.denominator for v in y.values())):raise ValueError('denominator')
    key=min(tuple(sorted((min(a[i],a[j]),max(a[i],a[j]),w) for (i,j),w in y.items())) for a in symmetry)
    if key in seen:raise ValueError('duplicate orbit')
    seen.add(key)
    if any(v<=0 or v>=1 for v in y.values()):raise ValueError('residual support')
    if any(sum(y[g] for g in E if i in g)!=1 for i in range(9)):raise ValueError('degrees')
    D=[[F(i in g) for g in E] for i in range(9)]
    for m in range(1,511):
        cut=lambda g: ((m>>g[0])^(m>>g[1]))&1
        v=sum(w*cut(g) for g,w in H.items())
        b=1 if 0<(m&7)<7 else 2
        if v<b:raise ValueError('cut',C,m)
        if v==b:D.append([F(cut(g)) for g in E])
    r=0
    for j in range(len(E)):
        a=next((i for i in range(r,len(D)) if D[i][j]),None)
        if a is None:continue
        D[a],D[r]=D[r],D[a]
        for i in range(r+1,len(D)):
            t=D[i][j]/D[r][j]
            D[i]=[v-t*w for v,w in zip(D[i],D[r])]
        r+=1
    if r!=len(E):raise ValueError('rank',C,r)
    if any(w<=0 for z,s,w in C['states']):raise ValueError('state mass')
    if any(sum(w for z,s,w in C['states'] if z==p)!=k for p in P):raise ValueError('state mass by port')
    load={g:0 for g in H}
    for z,s,w in C['states']:
        q=dict(zip(H,map(int,s),strict=True));R={0}
        for _ in range(9):
            for g,t in q.items():
                if t and R.intersection(g):R.update(g)
        if len(R)!=9:raise ValueError('connected',q)
        for i in range(9):
            if sum(t for g,t in q.items() if i in g)%2!=(i in P-{z}):
                raise ValueError('parity',i,q)
        for g,t in q.items():load[g]+=w*(2-t%2 if g in U else t)
    if any(t>4*k*H[g] for g,t in load.items()):raise ValueError('budget',load)
    hist[L]+=1
    for g,t in y.items():
        if not (set(g)&P):continue
        if load[g]!=4*k*t:raise ValueError('port saturation',g)
    if L==8:
        if k!=2 or not any(w==F(1,8) and set(g)&P for g,w in y.items()):
            raise ValueError('expected eighth obstruction')
        print('eighth extreme rank',r,'minimum equally weighted states',3*k)
if hist!={4:43,6:11,8:1}:raise ValueError('orbit counts',hist)
print('PASS',len(cases),'exact certificates by denominator',hist)
