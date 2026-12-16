"""Exact independent replay for canonical K4 mixed laws."""
from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
from collections import Counter
from math import lcm
import json
import lzma
import subprocess
from tempfile import TemporaryDirectory
from sys import argv

D=Path(__file__).parent
J=[(2,4),(2,5),(3,4),(3,5),(4,5)]
def candidates(V):
    seen=set()
    for L in range(2,8):
        n=L+5
        P=[2,*range(6,n),3]
        P=[tuple(sorted(e)) for e in zip(P,P[1:])]
        C=[]
        for h in V:
            if h[7] and L==2:continue
            for e in (P[1:-1] if h[7] else [None]):
                W={e:1-d for e,d in zip(J,h)}
                W.update({a:1-(h[5] if j==0 else h[6] if j==L-1 else h[7] if a==e else 0) for j,a in enumerate(P)})
                deg=Counter()
                for a,w in W.items():
                    for v in a:deg[v]+=w
                g={v:2-S for v,S in sorted(deg.items()) if S!=2}
                if min(g.values())<0 or sum(g.values())!=2:
                    raise ValueError('invalid terminal profile')
                for F0 in product((0,1),repeat=len(g)):
                    C.append((sum(d for f,d in zip(F0,g.values()) if f==0),W|{(f,v):d for f,(v,d) in zip(F0,g.items())}))
        for i,j in product(range(len(C)),repeat=2):
            a,A=C[i]; b,B=C[j]
            if i==j and a==1:
                X=A
            elif a<1<b:
                t=(1-a)/(b-a)
                X={x:(1-t)*A.get(x,0)+t*B.get(x,0) for x in A.keys()|B.keys()}
            else:continue
            if any(X[e]==X[f]==1 for e,f in zip(P[1:-2],P[2:-1])):continue
            G=tuple(sorted((e,w) for e,w in X.items() if w))
            R=tuple(q for q,(e,w) in enumerate(G) if e in P[1:-1] and w==1)
            Q=(G,R)
            if Q in seen:continue
            seen.add(Q)
            q=lcm(*(F(w).denominator for e,w in G))
            yield n,tuple(e for e,x in G),tuple(int(q*x) for e,x in G),q

def verify(n,E,X,q,law):
    load=Counter()
    term=[Counter(),Counter()]
    count=Counter()
    for mode,S,p in law:
        if mode not in (0,1) or len(S)!=len(E):
            raise ValueError('state syntax')
        S=tuple(map(int,S));p=F(p)
        if any(v not in (0,1,2) for v in S) or p<=0:
            raise ValueError('invalid multiplicity')
        count[mode]+=p
        Q=[0]*n;reach={0}
        for j,((a,b),z,w) in enumerate(zip(E,S,X,strict=True)):
            if w==q and a>=2 and not z:
                raise ValueError('unit core edge missing')
            Q[a]+=z;Q[b]+=z;load[j]+=p*z
            if a<2:
                term[mode][j]+=p*z
                if mode==0 and z==1:
                    raise ValueError('terminal even multiplicity')
        for _ in range(n):
            for (a,b),z in zip(E,S,strict=True):
                if z and reach.intersection((a,b)):
                    reach.update((a,b))
        if len(reach)!=n or Q[:2]!=[2-mode]*2 or any(t%2 for t in Q[2:]):
            raise ValueError('connectedness or parity')
    if count!={0:F(1,3),1:F(2,3)}:
        raise ValueError('mode mass')
    for j,((a,b),w) in enumerate(zip(E,X,strict=True)):
        if load[j]>F(4*w,3*q) or (a<2 and any(D[j]!=F(2*w,3*q) for D in term)):
            raise ValueError('budget or canonical labels')

def complement():
    E=tuple(sorted([(0,2),(0,3),(1,4),(1,5)]+[(a,b) for a in range(2,6) for b in range(a+1,6)]))
    law=[]
    for a,b in product((2,3),(4,5)):
        ar=5-a; br=9-b
        P={(0,a),(1,br),tuple(sorted((a,ar))),tuple(sorted((ar,b))),tuple(sorted((b,br)))}
        law.append((1,''.join('1' if e in P else '0' for e in E),F(1,6)))
        law.append((0,''.join('2' if e in ((0,a),(1,b)) else '1' if 2<=e[0]<=3 and e[1]>=4 else '0' for e in E),F(1,12)))
    verify(6,E,[1]*len(E),2,law)

def obstruction():
    E=((2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5))
    x=(F(1,8),F(7,8),F(9,16),F(1,2),F(1,2),F(15,16),F(1,2))
    alpha=(1,1,14,2,14)
    beta=(13,1,14,2,2)
    Y=dict(zip(E,x,strict=True))|{(0,j):F(a,32) for j,a in enumerate(alpha,2)}|{(1,j):F(a,32) for j,a in enumerate(beta,2)}
    for mask in range(1,1<<6):
        cut=sum(w for (a,b),w in Y.items() if ((mask>>a)^(mask>>b))&1)
        if cut<(1 if (mask&1)^((mask>>1)&1) else 2):
            raise ValueError('obstruction path infeasible')
    c=dict(zip(E,(1,-1,0,0,-1,-1,0),strict=True))
    costs=[]
    for P in permutations(range(2,7)):
        if P[0]>P[-1]:continue
        G=[tuple(sorted(e)) for e in zip(P,P[1:])]
        if all(e in c for e in G):
            costs.append(sum(c[e] for e in G))
    if len(costs)!=14 or min(costs)!=-2 or sum(c[e]*w for e,w in zip(E,x,strict=True))!=F(-35,16):
        raise ValueError('Hamilton decomposition witness')

if argv[1:] not in ([],['--test-missing']):
    raise SystemExit('unknown argument')
laws=json.loads(lzma.decompress((D/'canonical-k4-single-laws.xz').read_bytes()))
if argv[1:]:laws.pop()
if len(laws)!=6596:
    raise ValueError('truncated law catalogue')
with TemporaryDirectory() as d:
    a=Path(d)/'k4-single-deficit'
    subprocess.run(['c++','-std=c++20','-O2',str(D/'k4_single_core_vertices.cpp'),'-o',str(a)],check=True)
    v=subprocess.run([str(a)],check=True,capture_output=True,text=True)
if 'nonsingular bases 26496 vertices 24' not in v.stderr:
    raise ValueError('aggregate deficit enumeration')
V=[]
for l in v.stdout.splitlines():
    A=list(map(int,l.split()))
    V.append(tuple(F(t,A[-1]) for t in A[:-1]))
if len(V)!=24 or sum(all(w.denominator==1 for w in r) for r in V)!=16:
    raise ValueError('aggregate degree vertices')
C=list(candidates(V))
if len(C)!=6596:
    raise ValueError('template coverage')
for (n,E,X,q),law in zip(C,laws,strict=True):
    verify(n,E,X,q,law)
complement()
obstruction()
print('PASS all 6596 exact K4 canonical laws with every unit core edge mandatory')
