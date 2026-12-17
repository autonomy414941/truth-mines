from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import json

def ck(q,m):
    if not q:raise ValueError(m)

laws=json.loads(Path(__file__).with_name('tsp-k23-common-gate.json').read_text())
J=[];N=0
for W,law in zip([(1,1,1,0,0),(1,1,0,1,0)],laws,strict=True):
    ports=[sorted(2*j+d for j,b in enumerate(W) if b==s for d in (0,1))
           for s in (0,1)]
    marg={};joint={};p=F(0);use=[F(0)]*10
    for w,A,B,bit,O in law:
        w=F(w);p+=w;N+=1
        ck(w>0 and len(A)==len(B) and len(A) in (1,2),'state')
        for s,S in enumerate((A,B)):
            ck(S==sorted(set(S)) and all(0<=i<len(ports[s]) for i in S),'labels')
            marg[s,tuple(S)]=marg.get((s,tuple(S)),F(0))+w
        joint[tuple(A),tuple(B)]=joint.get((tuple(A),tuple(B)),F(0))+w
        T={ports[0][j] for j in A}|{ports[1][j] for j in B}
        odd={i for i in range(10) if (bit+sum(v<=i for v in T))%2}
        ck(O is None or (0<=O<10 and O%2==0 and O not in odd),'omission')
        for i in range(10):
            if i!=O:use[i]+=w*(1 if i in odd else 2)
    ck(p==1 and all(z<=F(4,3)*(1 if i%2 else 1-F(1,4+2*W[i//2]))
                    for i,z in enumerate(use)),'cap')
    for s,m in product(range(2),(1,2)):
        S=list(combinations(range(len(ports[s])),m))
        z=(F(2,3) if m==1 else F(1,3))/len(S)
        ck(all(marg.get((s,A),0)==z for A in S),'marginal')
    J.append(joint)
ck(J[0]==J[1] and N==93,'common gate')
# The order-two/order-three linear parts generate every linear map
# after three steps, while the six-state winding-three steps reach
# every permutation after exactly five.
V=list(product(range(2),repeat=2))
G2=[tuple(V.index((b,a^(e&b))) for a,b in V) for e in (0,1)]
V=list((a,b) for a,b in product(range(3),repeat=2) if a!=b)
G3=[tuple(V.index((b,3-a-b if S[b] else a)) for a,b in V)
    for S in product(range(2),repeat=3)]
for G,n,w in [(G2,3,6),(G3,5,720)]:
    R={tuple(range(len(G[0])))}
    for _ in range(n):R={tuple(p[i] for i in z) for p,z in product(G,R)}
    ck(len(R)==w,'pure-run reachability')
print('PASS shared winding-two/three gate and pure-run reachability')
