from fractions import Fraction as F
from itertools import combinations,product,permutations
from pathlib import Path
import json

def ck(q,m):
    if not q:raise ValueError(m)

laws=json.loads(Path(__file__).with_name('tsp-k23-flip-complement-gate.json').read_text())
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
ck(J[0]==J[1] and N==222,'common gate')

def flip(A,i):
    return tuple(sorted(x^1 if x//2==i else x for x in A))
J0=J[0]
for m in (1,2):
    for A,B in product(combinations(range(4),m),combinations(range(6),m)):
        z=J0.get((A,B),0)
        ck(all(J0.get((flip(A,i),B),0)==z for i in range(2)) and
           all(J0.get((A,flip(B,i)),0)==z for i in range(3)),'endpoint invariance')
        if m==2:
            ck(J0.get((tuple(j for j in range(4) if j not in A),B),0)==z,
               'pair complement invariance')

for k in (2,3):
    V=[(a,b) for a,b in product(range(k),repeat=2) if k==2 or a!=b]
    if k==2:
        S=[tuple(V.index((b,a^(e&b)^d)) for a,b in V)
           for e,d in product((0,1),repeat=2)]
        sizes=[2,2,2,2]
    else:
        S=[tuple(V.index((b,3-a-b if t[b] else a)) for a,b in V)
           for t in product((0,1),repeat=3)]
        sizes=[1,4,6,6]
    R={tuple(range(len(V)))}
    for n,N in enumerate(sizes,1):
        R={tuple(p[i] for i in z) for p,z in product(S,R)}
        found={p for p in permutations(range(k))
               if any(all(V[z[i]][1]==p[a] for i,(a,b) in enumerate(V))
                      for z in R)}
        ck(len(found)==N,'mark transport reachability')
print('PASS symmetric mixed gate and shortened pure-run reachability')
