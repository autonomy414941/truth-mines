from fractions import Fraction as F
from itertools import permutations,combinations
from pathlib import Path
import sys,json

def ck(q,m):
    if not q:raise ValueError(m)

def ports(W):
    groups=[set(),set()];port=[]
    for i,z in enumerate(W):
        for b,c in enumerate(z):
            for _ in range(c):
                groups[b].update([len(port),len(port)+1])
                port.extend([2*i,2*i+1])
    return groups,port

D=json.loads(Path(__file__).with_name('tsp-bridge-k2-k2-alternating-connected.json').read_text())
seen=set()
for W,P,L in D:
    ck(W==[[0,1],[1,0],[0,1],[1,0]] and tuple(P) not in seen,'profile')
    seen.add(tuple(P))
    groups,R=ports(W);M={};total=F(0);use=[F(0)]*8
    a,b=list(map(sorted,groups))
    if '--negative' in sys.argv and len(seen)==1:L[0][0]=str(2*F(L[0][0]))
    for w,A,B,bit,Z in L:
        w=F(w);total+=w
        ck(w>0 and len(A)==len(B) and len(A) in (1,2) and len(Z)<=1,'state')
        for g,O in enumerate((A,B)):
            ck(O==sorted(set(O)) and set(O)<=groups[g],'seam subset')
            M[g,tuple(O)]=M.get((g,tuple(O)),F(0))+w
        if len(A)==1:ck(B[0]==b[P[a.index(A[0])]],'permutation')
        T={v for v in R if sum(R[i]==v for i in A+B)%2}
        U={i for i in range(8) if (bit+sum(v<=i for v in T))%2}
        ck(all(0<=i<8 and i%2==0 and i not in U for i in Z),'omission')
        for i in range(8):
            if i not in Z:use[i]+=w*(1 if i in U else 2)
    ck(total==1 and all(u<=F(1) if i%2==0 else u<=F(4,3)
                        for i,u in enumerate(use)),'cap')
    for g,S in enumerate((a,b)):
        for k in (1,2):
            C=list(combinations(S,k));p=(F(2,3) if k==1 else F(1,3))/len(C)
            ck(all(M.get((g,c),0)==p for c in C),'marginal')
ck(seen==set(permutations(range(4))),'completion')
print('PASS alternating winding-two bridge all 24 singleton permutations')
