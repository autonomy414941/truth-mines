"""Independent, integer law replay and exact coverage comparison for support thirteen."""
from collections import Counter
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from sys import argv,executable
from gzip import open as gzopen
from subprocess import run
from tempfile import TemporaryDirectory
import json
from canonical_thirteen import canon

U=[(i,i+1) for i in range(3,13,2)]
P={0,1,2}; n=13
p=Path(__file__).parent
with TemporaryDirectory() as work:
    run([executable,'-E','-B','-O',str(p/'thirteen_two_factor.py')],cwd=work,check=True)
    with (Path(work)/'thirteen-two-factor-labels.jsonl').open() as f:L=[json.loads(line) for line in f]
if len(L)!=7672:raise ValueError('candidate presentation count')
expected={}
for S in L:
    Y=tuple((a,b,F(w)) for a,b,w in S)
    k,stab,d=canon(Y)
    if k in expected and expected[k]!=(stab,d):raise ValueError('stabilizer ambiguity')
    expected[k]=stab,d
hist=Counter(d for stab,d in expected.values())
if hist!={4:176} or sum(23040//s for s,d in expected.values())!=3778560:
    raise ValueError('enumeration outcome',hist)

with gzopen(p/'thirteen-two-factor-laws.json.gz','rt',encoding='utf-8') as f:data=json.load(f)
if '--test-missing' in argv:data.pop()
def rank(A):
    A=[[int(x) for x in row] for row in A]
    from math import gcd
    r=0
    for j in range(13):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k]
        for k in range(r+1,len(A)):
            a,b=A[r][j],A[k][j]
            if not b:continue
            u=[a*y-b*x for x,y in zip(A[r],A[k])]
            g=gcd(*u) or 1
            A[k]=[v//g for v in u]
        r+=1
    return r
seen=set()
for E in data:
    Y={(a,b):F(w) for a,b,w in E['support']}
    if len(Y)!=13 or any(not 0<=a<b<13 or not 0<w<1 for (a,b),w in Y.items()) or set(U)&Y.keys():
        raise ValueError('support')
    if any(sum(w for g,w in Y.items() if i in g)!=1 for i in range(n)):raise ValueError('degree')
    active=[[int(i in g) for g in Y] for i in range(n)]
    for mask in range(1,32):
        A={i for j,g in enumerate(U) if mask>>j&1 for i in g}
        q=[int((a in A)!=(b in A)) for a,b in Y]
        cut=sum(w*j for w,j in zip(Y.values(),q))
        if cut<2:raise ValueError('cut')
        if cut==2:active.append(q)
    if rank(active)!=13:raise ValueError('not extreme')
    key,stab,den=canon(tuple((a,b,w) for (a,b),w in Y.items()))
    if key in seen or expected.get(key)!=(stab,den):raise ValueError('unexpected law orbit')
    seen.add(key)
    k=E['k']
    if type(k) is not int or k<=0 or not E['states']:raise ValueError('empty law')
    G=Y|{e:F(1) for e in U}; counts={g:0 for g in G};mode=[0]*3
    for z,v,w in E['states']:
        if z not in P or type(w) is not int or w<=0:raise ValueError('weight')
        Q=dict(zip(G,map(int,v),strict=True));R={0}
        if any(t not in (0,1,2) for t in Q.values()):raise ValueError('multiplicity')
        if any(Q[g]==0 for g in U):raise ValueError('unit omitted')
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
print('PASS replay',len(seen),'/',len(expected))
