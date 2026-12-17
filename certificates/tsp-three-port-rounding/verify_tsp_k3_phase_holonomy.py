from fractions import Fraction as F
from itertools import combinations, product, permutations
from pathlib import Path
import json,sys


def ck(q,m):
    if not q:raise ValueError(m)

p=Path(__file__).with_name('tsp-k3-phase-compatible.json')
D=json.loads(p.read_text())
words={(1,1,1,0,0,0),(1,1,0,1,0,0),(1,0,1,0,1,0)}
seen=set()
for W,P,B,law in D:
    W=tuple(b for _,b in W)
    if tuple(P[2*i]//2 for i in range(3))!=(2,1,0):continue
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
maps={tuple(2*(2-i)+(d^a[i]) for i,d in product(range(3),range(2))) for a in product(range(2),repeat=3)}
ck(seen==set(product(words,maps)),('missing profile',seen-set(product(words,maps)),set(product(words,maps))-seen))

# For each step choose one of the two matchings between the incoming
# and outgoing residual labels at each of the three current marks.
V=tuple((a,b) for b in range(3) for a in range(3) if a!=b)
D=[]
for S in product((False,True),repeat=3):
    M={}
    for b in range(3):
        A=[a for a in range(3) if a!=b]
        B=A[::-1] if S[b] else A
        for a,c in zip(A,B):
            M[a,b]=(b,c)
    D.append(tuple(V.index(M[v]) for v in V))
targets={p:tuple(V.index((p[a],p[b])) for a,b in V) for p in permutations(range(3))}
power={tuple(range(6))}
for q in range(1,6):
    power={tuple(p[i] for i in z) for p,z in product(D,power)}
    if q in (2,4,5):ck(tuple(range(6)) in power,'identity length')
    if q in (4,5):ck(all(z in power for z in targets.values()),'missing twist')
    if q==3:
        ck({p for p,z in targets.items() if z not in power}
           =={(1,2,0),(2,0,1)},'three-cycle obstruction')
print('PASS winding-three phase laws on 24 profiles and all mark twists')
