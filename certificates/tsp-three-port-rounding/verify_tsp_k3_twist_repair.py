from fractions import Fraction as F
from itertools import combinations, product, permutations
from pathlib import Path
import json,sys


def ck(q,m):
    if not q:raise ValueError(m)

p=Path(__file__).with_name('tsp-k3-twist-repair-used.json')
D=json.loads(p.read_text())
words={(1,1,1,0,0,0)}
seen=set()
for W,P,B,law in D:
    W=tuple(b for _,b in W)

    ck(W in words and sorted(P)==list(range(6)),'profile')
    k=(W,tuple(P));ck(k not in seen,'duplicate');seen.add(k)
    C=list(combinations(range(6),2))
    ck(B==[C.index(tuple(sorted(P[j] for j in A))) for A in C],'induced transport')
    ports=[sorted(2*j+d for j in range(6) if W[j]==b for d in (0,1))
           for b in (0,1)]
    use=[F(0)]*12;mass=F(0);marg={}
    if '--negative' in sys.argv and len(seen)==1:law[0][0]=str(2*F(law[0][0]))
    for w,L,R,bit,O in law:
        w=F(w);mass+=w
        ck(w>0 and len(L)==len(R) and len(L) in (1,2) and len(O)<=1,'state')
        for j,S in enumerate((L,R)):
            ck(S==sorted(set(S)) and set(S)<=set(ports[j]),'labels')
            marg[j,tuple(S)]=marg.get((j,tuple(S)),F(0))+w
        ck(sorted(P[ports[0].index(a)] for a in L)==[ports[1].index(b) for b in R],
           'phase subset')
        T=set(L+R);odd={j for j in range(12) if (bit+sum(v<=j for v in T))%2}
        ck(all(0<=j<12 and j%2==0 and j not in odd for j in O),'omission')
        for j in range(12):
            if j not in O:use[j]+=w*(1 if j in odd else 2)
    ck(mass==1 and all(z<=(F(10,9) if i%2==0 else F(4,3))
                       for i,z in enumerate(use)),'coordinate cap')
    for j in (0,1):
        for m,d in ((1,F(1,9)),(2,F(1,45))):
            ck(all(marg.get((j,A),0)==d for A in combinations(ports[j],m)),'marginal')

ck(len(seen)==95,'number of repair profiles')
valid={a for _,a in seen}
basic=list(product(range(2),repeat=3))
basic=[tuple(2*(2-j)+(b^t[j]) for j,b in product(range(3),range(2))) for t in basic]
flips=[tuple(2*j+(b^t[j]) for j,b in product(range(3),range(2))) for t in product(range(2),repeat=3)]
def match(pi):
    C={}
    for a in range(3):
        M=[b for b in range(3) if b!=pi[a]]
        for i,b in enumerate(M):
            E=[c for c in range(3) if pi[c]!=b]
            C[2*a+i]=2*b+E.index(a)
    return tuple(C[j] for j in range(6))
def inv(P):
    Q=[None]*6
    for i,j in enumerate(P):Q[j]=i
    return tuple(Q)
N=0
C=[match(p) for p in permutations(range(3))]
for u,v,w in product(C,repeat=3):
    opts=[]
    for b,c in product(basic,repeat=2):
        opts.append(inv(tuple(w[c[v[b[u[t]]]]] for t in range(6))))
    for x,y in product(flips,repeat=2):
        ck(any(tuple(x[o[y[t]]] for t in range(6)) in valid for o in opts),
           'uncovered physical wiring')
        N+=1
ck(N==13824,'wiring count')
print('PASS 95 exact twist-repair laws on all 13824 normalized grouped wirings')
