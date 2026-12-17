from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import json,sys

def ck(q,m):
    if not q:raise ValueError(m)
maps=[(2,3,0,1),(2,3,1,0),(3,2,0,1),(3,2,1,0)]
SP=list(combinations(range(4),2)); seen=set()
for fixture,W in [('grouped',[1,1,0,0]),('alternating',[1,0,1,0])]:
    p=Path(__file__).with_name(f'tsp-{fixture}-phase-compatible-connected.json')
    f=json.loads(p.read_text())
    L,R=[sorted(2*i+d for i,w in enumerate(W) for d in (0,1) if w==t)
         for t in (0,1)]
    for perm,V,law in f:
        perm=tuple(perm); ck(perm in maps,'singleton')
        image=[set(perm[i] for i in A) for A in SP]
        opt=[tuple(SP.index(tuple(sorted(B if not f0 else set(range(4))-B))) for B in image)
             for f0 in (0,1)]
        ck(tuple(V) in opt,'pair permutation')
        c=opt.index(tuple(V));k=(fixture,perm,c)
        ck(k not in seen,'duplicate');seen.add(k)
        use=[F(0)]*8;prob=F(0);marg={}
        if '--negative' in sys.argv and len(seen)==1:law[0][0]=str(2*F(law[0][0]))
        for w,A,B,bit,O in law:
            w=F(w);prob+=w
            ck(w>0 and len(A)==len(B) and len(A) in (1,2) and len(O)<=1,'state')
            ck(sorted(set(A))==A and sorted(set(B))==B and set(A)<=set(L) and set(B)<=set(R),'labels')
            for j,Z in enumerate((A,B)):marg[j,tuple(Z)]=marg.get((j,tuple(Z)),F(0))+w
            X=tuple(L.index(a) for a in A);Y=tuple(R.index(b) for b in B)
            ck(Y==(perm[X[0]],) if len(X)==1 else Y==SP[V[SP.index(X)]],'matching')
            T=set(A+B); odd={i for i in range(8) if (bit+sum(v<=i for v in T))%2}
            ck(all(i not in odd and 0<=i<8 and i%2==0 for i in O),'omission')
            for i in range(8):
                if i not in O:use[i]+=w*(1 if i in odd else 2)
        ck(prob==1 and all(v<=(1 if i%2==0 else F(4,3)) for i,v in enumerate(use)),'cap')
        for j,S in enumerate((L,R)):
            for m,p0 in ((1,F(1,6)),(2,F(1,18))):
                ck(all(marg.get((j,A),0)==p0 for A in combinations(S,m)),'marginal')
expected={(name,P,c) for name,P,c in product(['grouped','alternating'],maps,(0,1))
          if P!=maps[-1] or c!=0}
ck(seen==expected,'coverage')
print('PASS grouped and alternating winding-two phase laws all 14 profiles')
