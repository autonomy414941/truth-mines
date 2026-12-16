"""Independent, integer law replay and exact coverage comparison for support fourteen."""
from collections import Counter
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from sys import argv,executable
from gzip import open as gzopen
from subprocess import Popen,run
from tempfile import TemporaryDirectory
import json
from canonical_eleven import canon

U=[(3,4),(5,6),(7,8),(9,10)]
P={0,1,2}; n=11
p=Path(__file__).parent
hist_ref={4:3852,6:2630,8:872,10:227,12:8,14:4}
coverage_n=7593
label_n=17440128
expected={}
if '--regenerate' in argv:
    with TemporaryDirectory() as work:
        for f in ('expand_eleven_maximal_kernels.py','canonical_eleven_maximal_supports.py'):
            run([executable,'-E','-B','-O',str(p/f)],cwd=work,check=True)
        workers=[Popen([executable,'-E','-B','-O',str(p/'eleven_excess_three.py'),str(i),'2'],cwd=work)
                 for i in range(2)]
        if any(job.wait() for job in workers):raise ValueError('regeneration failed')
        L=[json.loads(line) for q in sorted(Path(work).glob('eleven-excess-three-labels-*.jsonl')) for line in q.open()]
    if len(L)!=11434:raise ValueError('candidate presentation count')
    for S in L:
        Y=tuple((a,b,F(w)) for a,b,w in S)
        k,stab,d=canon(Y)
        if k in expected and expected[k]!=(stab,d):raise ValueError('stabilizer ambiguity')
        expected[k]=stab,d
    if Counter(d for s,d in expected.values())!=hist_ref or sum(2304//s for s,d in expected.values())!=label_n:
        raise ValueError('regeneration outcome')
with gzopen(p/'eleven-excess-three-laws.json.gz','rt',encoding='utf-8') as f:
    data=json.load(f)
if '--test-missing' in argv:data.pop()
def rank(A):
    A=[[int(x) for x in row] for row in A]
    from math import gcd
    r=0
    for j in range(14):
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
seen={}
for E in data:
    Y={(a,b):F(w) for a,b,w in E['support']}
    if len(Y)!=14 or any(not 0<=a<b<11 or not 0<w<1 for (a,b),w in Y.items()) or set(U)&Y.keys():
        raise ValueError('support')
    if any(sum(w for g,w in Y.items() if i in g)!=1 for i in range(n)):raise ValueError('degree')
    active=[[int(i in g) for g in Y] for i in range(n)]
    for mask in range(1,16):
        A={i for j,g in enumerate(U) if mask>>j&1 for i in g}
        q=[int((a in A)!=(b in A)) for a,b in Y]
        cut=sum(w*j for w,j in zip(Y.values(),q))
        if cut<2:raise ValueError('cut')
        if cut==2:active.append(q)
    if rank(active)!=14:raise ValueError('not extreme')
    key,stab,den=canon(tuple((a,b,w) for (a,b),w in Y.items()))
    if key in seen or (expected and expected.get(key)!=(stab,den)):raise ValueError('unexpected law orbit')
    seen[key]=stab,den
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
if len(seen)!=coverage_n or (expected and seen!=expected):raise ValueError('missing laws',coverage_n-len(seen))
if Counter(d for s,d in seen.values())!=hist_ref or sum(2304//s for s,d in seen.values())!=label_n:
    raise ValueError('replay outcome')
print('PASS all 7593 fourteen-edge extreme orbits')
if expected:print('PASS complete fourteen-edge candidate regeneration')
