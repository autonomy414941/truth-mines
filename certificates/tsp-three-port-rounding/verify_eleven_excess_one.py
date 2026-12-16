"""Independent, integer law replay and exact coverage comparison for support twelve."""
from collections import Counter
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from sys import argv,executable
from subprocess import run
from tempfile import TemporaryDirectory
from gzip import open as gzopen
import json
from canonical_eleven import canon

U=[(3,4),(5,6),(7,8),(9,10)]
P={0,1,2}; n=11
p=Path(__file__).parent
with TemporaryDirectory() as tmp:
    run([executable,'-E','-B','-O',str(p/'eleven_excess_one.py')],cwd=tmp,check=True)
    L=json.loads((Path(tmp)/'eleven-excess-one-labels.json').read_text())
if len(L)!=8020:raise ValueError('candidate presentation count')
expected={}
for S in L:
    Y=tuple((a,b,F(w)) for a,b,w in S)
    k,stab,d=canon(Y)
    if k in expected and expected[k]!=(stab,d):raise ValueError('stabilizer ambiguity')
    expected[k]=stab,d
hist=Counter(d for stab,d in expected.values())
if hist!={4:2312,6:463,8:28} or sum(2304//s for s,d in expected.values())!=6356736:
    raise ValueError('enumeration outcome',hist)

with gzopen(p/'eleven-excess-one-laws.json.gz','rt',encoding='utf-8') as f:
    data=json.load(f)
if '--test-missing' in argv:data.pop()
seen=set()
for E in data:
    Y={(a,b):F(w) for a,b,w in E['support']}
    if len(Y)!=12 or any(not 0<=a<b<11 or not 0<w<1 for (a,b),w in Y.items()) or set(U)&Y.keys():
        raise ValueError('support')
    if any(sum(w for g,w in Y.items() if i in g)!=1 for i in range(n)):raise ValueError('degree')
    for mask in range(1,16):
        A={i for j,g in enumerate(U) if mask>>j&1 for i in g}
        if sum(w for (a,b),w in Y.items() if (a in A)!=(b in A))<2:
            raise ValueError('cut')
    key,stab,den=canon(tuple((a,b,w) for (a,b),w in Y.items()))
    if key in seen or expected.get(key)!=(stab,den):raise ValueError('unexpected law orbit')
    seen.add(key)
    k=E['k']
    if type(k) is not int or k<=0 or not E['states']:raise ValueError('empty law')
    G=Y|{e:F(1) for e in U}; counts={g:0 for g in G};mode=[0]*3
    for z,v,w in E['states']:
        if z not in P or type(w) is not int or w<=0:raise ValueError('weight')
        Q=dict(zip(G,map(int,v),strict=True));R={0}
        while True:
            before=len(R)
            for g,m in Q.items():
                if m and R.intersection(g):R.update(g)
            if len(R)==before:break
        if len(R)!=n:raise ValueError('connectivity')
        if any(sum(v for g,v in Q.items() if i in g)%2!=(i in P-{z}) for i in range(n)):
            raise ValueError('parity')
        for g,v in Q.items():counts[g]+=w*(2-v%2 if g in U else v)
        mode[z]+=w
    if mode!=[k]*3 or any(w>4*k*G[g] for g,w in counts.items()):
        raise ValueError('weight or budget')
if seen!=expected.keys():raise ValueError('missing laws',len(expected)-len(seen))
print('PASS all 2803 eleven-slot extreme orbits with twelve residual edges')
