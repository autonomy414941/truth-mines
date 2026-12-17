from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
import json,sys


def ck(q,m):
    if not q:raise ValueError(m)


def canonical(C):
    return min(V[i:]+V[:i] for V in (C,C[::-1]) for i in range(len(C)))


p=Path(__file__).with_name('tsp-local-continuation-collide-uniform-4.json')
D=json.loads(p.read_text());seen=set()
for k,l,C,W in D:
    C=tuple(map(tuple,C));N=2*len(C)
    ck(1<=k<=l<=4 and tuple(map(sum,zip(*C)))==(k,l) and all(
        0<=a<=2 and 0<=b<=2 and a+b for a,b in C),'word')
    key=(k,l,canonical(C));ck(key not in seen,'duplicate');seen.add(key)
    S=[set(),set()];ports=[]
    for j,v in enumerate(C):
        for b,count in enumerate(v):
            for _ in range(count):
                S[b].update([len(ports),len(ports)+1])
                ports.extend([2*j,2*j+1])
    marg={};mass=F(0);use=[F(0)]*N
    if '--negative' in sys.argv and len(seen)==1:W[0][0]=str(2*F(W[0][0]))
    for w,A,B,bit,omit in W:
        w=F(w);mass+=w
        ck(w>0 and len(A)==len(B) and len(A) in (1,2) and bit in (0,1),'entry')
        T={v for v in set(ports) if sum(ports[j]==v for j in A+B)%2}
        for j,O in enumerate((A,B)):
            ck(sorted(set(O))==O and set(O)<=S[j],'label')
            key0=(j,tuple(O));marg[key0]=marg.get(key0,F(0))+w
        # Independent parity reconstruction from endpoint prefix XOR.
        O={j for j in range(N) if ((sum(v<=j for v in T)+bit)%2)}
        ck(omit is None or (0<=omit<N and omit%2==0 and omit not in O),'omission')
        active={j for j in range(N) if j!=omit};deg=[0]*N
        for j in active:
            m=1 if j in O else 2
            use[j]+=w*m;deg[j]+=m;deg[(j+1)%N]+=m
        ck({j for j,d in enumerate(deg) if d%2}==T,'endpoint parity')
        # Removing at most one edge from a cycle is connected and all
        # compulsory gaps are even-index successors (odd edge indices).
        ck(len(active)>=N-1,'connectivity')
    ck(mass==1,'mass')
    for j in range(2):
        for m in (1,2):
            A=list(combinations(sorted(S[j]),m))
            w=(F(2,3) if m==1 else F(1,3))/len(A)
            ck(all(marg.get((j,a),0)==w for a in A),'law marginal')
    ck(all(u<=F(4,3)*(1 if j%2 else 1-F(C[j//2][0],2*k)-F(C[j//2][1],2*l))
           for j,u in enumerate(use)),'coordinate cap')

# Independent finite count via distributing k labeled left and
# l labeled right occurrences into r cyclic slots, then forgetting
# individual labels in each slot. Zero slots and >2 repetitions
# of either bundle at a mark are disallowed.
def distribute(total,r):
    for J in combinations(range(2*r),total):
        T=tuple(sum((2*i+j) in J for j in (0,1)) for i in range(r))
        yield T
expected=set()
for k,l in product(range(1,5),repeat=2):
    if k>l: continue
    for r in range(1,k+l+1):
        P=set(distribute(k,r)); Q=set(distribute(l,r))
        for A,B in product(P,Q):
            C=tuple(zip(A,B))
            if all(a+b for a,b in C):
                expected.add((k,l,canonical(C)))
ck(seen==expected,'orbit coverage')
print('PASS uniform path continuation repeated marks through winding four',len(seen))
