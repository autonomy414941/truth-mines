"""Exact counting of unit-containing faces' extreme points from smaller cores."""
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial,lcm
from pathlib import Path
from runpy import run_path
from io import StringIO
from sys import argv
from subprocess import run
from tempfile import TemporaryDirectory

e=lambda a,b:(min(a,b),max(a,b))
def pairs(n):return [(i,i+1) for i in range(3,n,2)]
def order(n):return sorted(set(combinations(range(n),2))-set(pairs(n)))
@lru_cache(maxsize=None)
def aut(n):
    U=pairs(n)
    return [p+tuple(v for q,r in zip(Q,f) for v in q[::1-2*r])
            for p in permutations(range(3)) for Q in permutations(U)
            for f in product(range(2),repeat=len(U))]
@lru_cache(maxsize=None)
def action(n):
    E=order(n); I={g:i for i,g in enumerate(E)}
    return [tuple(I[e(p[a],p[b])] for a,b in E) for p in aut(n)]

def group(n,V):
    R={}
    while V:
        d,v=next(iter(V))
        O={(d,tuple(v[j] for j in a)) for a in action(n)}
        if not O<=V:raise ValueError('orbit closure')
        V.difference_update(O)
        k=min(O)
        R[k]=len(O)
    return R

def weak(m,k):
    if k==1:
        yield (m,)
        return
    for t in range(m+1):
        for z in weak(m-t,k-1):yield (t,)+z

def expansions(core,size):
    D=Counter(); L=Counter()
    for n,C in core.items():
        if n>=size:continue
        t=(size-n)//2
        U=pairs(n); I={g:i+3 for i,g in enumerate(U)}
        for (d,x) in C:
            A=[]
            for p,q in zip(aut(n),action(n)):
                if tuple(x[j] for j in q)!=x:continue
                A.append(p[:3]+tuple(I[e(p[a],p[b])] for a,b in U))
            seen=set()
            for y in weak(t,3+len(U)):
                if y in seen:continue
                orbit={tuple(y[i] for i in p) for p in A}
                if len(A)%len(orbit):raise ValueError('non-dividing orbit')
                st=len(A)//len(orbit)
                full=6*factorial((size-3)//2)*2**((size-3)//2)
                if full%st:raise ValueError('non-dividing stabilizer')
                seen.update(orbit);D[d]+=1;L[d]+=full//st
    return D,L

core={3:{(2,(1,1,1)):1}}
# With only one prescribed pair the cut rule is automatic. The sole unit-free
# degree-one extreme is a half pentagon, and the fixed pair must not be adjacent.
pent={e(3,0),e(0,4),e(4,1),e(1,2),e(2,3)}
core[5]={(2,tuple(int(g in pent) for g in order(5))):1}
# U,V=3,4; a,b,c=0,1,2.
G=[(3,0),(0,4),(4,1),(1,2),(2,3),(3,4)]
W=[(1,1,1,0,1,0),(1,0,1,1,0,1),(0,1,0,1,1,1)]
if tuple(map(sum,zip(*W)))!=(2,2,2,2,2,2):
    raise ValueError('pentagon caps')
for z,q in enumerate(W):
    if any(sum(w for g,w in zip(G,q) if i in g)%2!=(i<3 and i!=z) for i in range(5)):
        raise ValueError('pentagon parity')
    R={0}
    for _ in range(5):
        for g,w in zip(G,q):
            if w and R.intersection(g):R.update(g)
    if len(R)!=5:raise ValueError('pentagon connectivity')

p=Path(__file__).parent
with redirect_stdout(StringIO()):
    data=run_path(str(p/'verify_three_port_seven_full.py'))
V7={(lcm(*(w.denominator for w in v)),tuple(int(w*lcm(*(a.denominator for a in v))) for w in v))
     for v in data['V']}
V9=set()
with TemporaryDirectory() as tmp:
    path=Path(tmp)/'nine.tsv'
    run([str(Path(argv[1]).resolve()),str(path)],check=True)
    for line in path.read_text().splitlines():
        d,*v=map(int,line.split());V9.add((d,tuple(v)))
for n,V in [(7,V7),(9,V9)]:
    cut=group(n,{(d,v) for d,v in V if d in v})
    chk=Counter(d for d,v in cut); chkl=Counter()
    for (d,v),m in cut.items():chkl[d]+=m
    pred=expansions(core,n)
    if pred!=(chk,chkl):raise ValueError('expansion cross-check',n,pred,chk,chkl)
    nc=group(n,{(d,v) for d,v in V if d not in v})
    core[n]=nc
    print('cross-check',n,dict(sorted(chk.items())),dict(sorted(chkl.items())),
          'unit-free',dict(sorted(Counter(d for d,v in nc).items())))
O,L=expansions(core,11)
if O!={2:300,4:800,6:144,8:6} or L!={2:616320,4:1814400,6:331776,8:13824}:
    raise ValueError('11 expansion counts',O,L)
print('PASS 1250 unit-containing eleven-slot extreme orbits with 2776320 labeled points')
