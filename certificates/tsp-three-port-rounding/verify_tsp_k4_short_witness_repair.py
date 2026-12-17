from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import json

def ck(q,m):
    if not q:raise ValueError(m)
D=json.loads(Path(__file__).with_name('tsp-k4-short-witness-repair.json').read_text())
I=tuple(range(8));T=tuple(D['phase']);S=list(map(tuple,D['wires']));P=list(map(tuple,D['perms']))
def group(E):
    G=[]
    for f in product(range(2),repeat=4):
        m=list(I)
        for (a,b),bit in zip(E,f):
            if bit:m[a],m[b]=m[b],m[a]
        G.append(tuple(m))
    return G
H0=[(0,1),(2,3),(4,5),(6,7)]
H1=[(1,2),(3,4),(5,6),(7,0)]
R={I}
for A in (H0,H1,H0):R={tuple(f[j] for j in p) for f,p in product(group(A),R)}
ck(len(R)==2576 and T not in R,'fixed phase witness')
for z in S:
    # Incidence of mark pairs must be one alternating eight-cycle.
    conjugate=[None]*8
    for a,b in H0:conjugate[z[a]]=z[b];conjugate[z[b]]=z[a]
    j=0;U=set()
    for _ in range(4):
        U.add(j);j=conjugate[j];U.add(j);j^=1
    ck(len(U)==8,'nonwinding cable')
for j in range(8):
    z=j
    for p,c in zip(P,S):z=c[p[z]]
    ck(z==j,'repair fails to close')
for p in P[1:]:
    ck(all(p[j]//2==3-j//2 for j in I),'nonrepair profile')
use=[F(0)]*16;mass=F(0);marg={}
for w,A,B,bit,O in D['law']:
    w=F(w);mass+=w
    ck(w>0 and len(A)==len(B) and len(A) in (1,2) and len(O)<=1,'state')
    ck(all(8<=a<16 for a in A) and all(0<=b<8 for b in B),'labels')
    ck(sorted(P[0][a-8] for a in A)==B,'induced subset')
    for g,L in enumerate((A,B)):marg[g,tuple(L)]=marg.get((g,tuple(L)),F(0))+w
    T=set(A+B);odd={i for i in range(16) if (bit+sum(v<=i for v in T))%2}
    ck(all(0<=j<16 and j%2==0 and j not in odd for j in O),'omission')
    for i in range(16):
        if i not in O:use[i]+=w*(1 if i in odd else 2)
ck(mass==1 and all(z<=(F(7,6) if j%2==0 else F(4,3)) for j,z in enumerate(use)),'caps')
for g,V in enumerate((range(8,16),range(8))):
    for r,p0 in ((1,F(1,12)),(2,F(1,84))):
        ck(all(marg.get((g,L),0)==p0 for L in combinations(V,r)),'marginals')
print('PASS three-factor winding-four phase obstruction and nonblock repair')
