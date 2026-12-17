from fractions import Fraction as F
from itertools import combinations, product, permutations
from pathlib import Path
import json,sys


def ck(q,m):
    if not q:raise ValueError(m)

p=Path(__file__).with_name('tsp-k4-aligned-phase.json')
D=json.loads(p.read_text())
def canonical(W):
    return max(V[i:]+V[:i] for V in (W,W[::-1]) for i in range(len(V)))
words={canonical(tuple(0 if i in J else 1 for i in range(8)))
       for J in combinations(range(8),4)}
bad=(1,1,0,1,0,0,1,0)
seen=set()
for W,P,B,law in D:
    W=tuple(b for _,b in W)
    z=tuple(P[2*i]//2 for i in range(4))
    want=(0,3,2,1) if W==bad else (3,2,1,0)
    ck(W in words and sorted(P)==list(range(8)) and z==want,'profile')
    k=(W,tuple(P));ck(k not in seen,'duplicate');seen.add(k)
    C=list(combinations(range(8),2))
    ck(B==[C.index(tuple(sorted(P[j] for j in A))) for A in C],'induced transport')
    ports=[sorted(2*j+d for j in range(8) if W[j]==b for d in (0,1))
           for b in (0,1)]
    use=[F(0)]*16;mass=F(0);marg={}
    if '--negative' in sys.argv and len(seen)==1:law[0][0]=str(2*F(law[0][0]))
    for w,L,R,bit,O in law:
        w=F(w);mass+=w
        ck(w>0 and len(L)==len(R) and len(L) in (1,2) and len(O)<=1,'state')
        for j,S in enumerate((L,R)):
            ck(S==sorted(set(S)) and set(S)<=set(ports[j]),'labels')
            marg[j,tuple(S)]=marg.get((j,tuple(S)),F(0))+w
        ck(sorted(P[ports[0].index(a)] for a in L)==[ports[1].index(b) for b in R],
           'phase subset')
        T=set(L+R);odd={j for j in range(16) if (bit+sum(v<=j for v in T))%2}
        ck(all(0<=j<16 and j%2==0 and j not in odd for j in O),'omission')
        for j in range(16):
            if j not in O:use[j]+=w*(1 if j in odd else 2)
    ck(mass==1 and all(z<=(F(7,6) if i%2==0 else F(4,3))
                       for i,z in enumerate(use)),'coordinate cap')
    for j in (0,1):
        for m,d in ((1,F(1,12)),(2,F(1,84))):
            ck(all(marg.get((j,A),0)==d for A in combinations(ports[j],m)),'marginal')

expected=set()
for W in words:
    p=(0,3,2,1) if W==bad else (3,2,1,0)
    for f in product((0,1),repeat=4):
        expected.add((W,tuple(2*p[i]+(d^f[i]) for i,d in product(range(4),range(2)))))
ck(seen==expected and len(seen)==128,'profile coverage')

V=tuple(product(range(4),range(2)))
J={z:i for i,z in enumerate(V)}
S=[]
for f in product((0,1),repeat=4):
    S.append(tuple(J[((b+(e^f[b]))%4,e^f[b])] for b,e in V))
twists={tuple(J[((r+b)%4,e)] if s==0 else J[((r-b)%4,1-e)]
              for b,e in V) for r,s in product(range(4),range(2))}
R={tuple(range(8))}
for q in range(1,8):
    R={tuple(p[i] for i in z) for p,z in product(S,R)}
    if q in (6,7):
        ck(twists<=R,'phase targets')
    if q==7:ck(len(R)==40320,'full phase group')
print('PASS all 128 aligned winding-four laws and phase targets at length six onward')
