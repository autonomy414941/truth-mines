from fractions import Fraction as F
from itertools import combinations, product, permutations
from pathlib import Path
import json,sys


def ck(q,m):
    if not q:raise ValueError(m)

p=Path(__file__).with_name('tsp-k5-all-phase.json')
D=json.loads(p.read_text())
def canonical(W):
    return max(V[i:]+V[:i] for V in (W,W[::-1]) for i in range(len(V)))
words={canonical(tuple(0 if i in J else 1 for i in range(10)))
       for J in combinations(range(10),5)}
bad=(1,1,1,0,1,0,0,0,1,0)
seen=set()
for W,P,B,law in D:
    W=tuple(b for _,b in W)
    z=tuple(P[2*i]//2 for i in range(5))
    want=(1,2,3,4,0) if W==bad else (4,3,2,1,0)
    ck(W in words and sorted(P)==list(range(10)) and z==want,'profile')
    k=(W,tuple(P));ck(k not in seen,'duplicate');seen.add(k)
    C=list(combinations(range(10),2))
    ck(B==[C.index(tuple(sorted(P[j] for j in A))) for A in C],'induced transport')
    ports=[sorted(2*j+d for j in range(10) if W[j]==b for d in (0,1))
           for b in (0,1)]
    use=[F(0)]*20;mass=F(0);marg={}
    if '--negative' in sys.argv and len(seen)==1:law[0][0]=str(2*F(law[0][0]))
    for w,L,R,bit,O in law:
        w=F(w);mass+=w
        ck(w>0 and len(L)==len(R) and len(L) in (1,2) and len(O)<=1,'state')
        for j,S in enumerate((L,R)):
            ck(S==sorted(set(S)) and set(S)<=set(ports[j]),'labels')
            marg[j,tuple(S)]=marg.get((j,tuple(S)),F(0))+w
        ck(sorted(P[ports[0].index(a)] for a in L)==[ports[1].index(b) for b in R],
           'phase subset')
        T=set(L+R);odd={j for j in range(20) if (bit+sum(v<=j for v in T))%2}
        ck(all(0<=j<20 and j%2==0 and j not in odd for j in O),'omission')
        for j in range(20):
            if j not in O:use[j]+=w*(1 if j in odd else 2)
    ck(mass==1 and all(z<=(F(6,5) if i%2==0 else F(4,3))
                       for i,z in enumerate(use)),'coordinate cap')
    for j in (0,1):
        for m,d in ((1,F(1,15)),(2,F(1,135))):
            ck(all(marg.get((j,A),0)==d for A in combinations(ports[j],m)),'marginal')

expected=set()
for W in words:
    p=(1,2,3,4,0) if W==bad else (4,3,2,1,0)
    for f in product((0,1),repeat=5):
        expected.add((W,tuple(2*p[i]+(d^f[i]) for i,d in product(range(5),range(2)))))
ck(seen==expected and len(seen)==512,'profile coverage')


# For either adjacent-pair subgroup one may cut the alternating
# ten-cycle to a path and use the odd-even sorting network.
for x in product(range(2),repeat=10):
    y=list(x)
    for t in range(10):
        for j in range(t%2,9,2):
            if y[j]>y[j+1]:y[j],y[j+1]=y[j+1],y[j]
    ck(y==sorted(x),'zero-one sorting principle check')

def matchings(V):
    if not V:
        yield ()
        return
    a=V[0]
    for b in V[1:]:
        for E in matchings([j for j in V if j not in (a,b)]):
            yield ((a,b),*E)
I=bytes(range(10))
def forms(E):
    for bits in product(range(2),repeat=5):
        z=list(I)
        for (a,b),flip in zip(E,bits):
            if flip:z[a],z[b]=z[b],z[a]
        yield bytes.maketrans(I,bytes(z))
def nb(E):
    r=[0]*10
    for a,b in E:r[a]=b;r[b]=a
    return r
def connected(p,q):
    j=0;V=set()
    for _ in range(5):
        V.add(j);j=p[j];V.add(j);j=q[j]
    return len(V)==10 and j==0
H0=tuple((i,i+1) for i in range(0,10,2))
H1=tuple((i,(i+1)%10) for i in range(1,10,2))
B={I.translate(h).translate(g) for h,g in product(forms(H0),forms(H1))}
ck(len(B)==1024,'first two layers')
R=[]
for E in matchings(list(I)):
    if connected(nb(H1),nb(E)):
        R.append(len({p.translate(t) for p,t in product(B,forms(E))}))
ck(len(R)==384 and min(R)==18336,'normalized three-layer bound')
N=3628800;H=32;r=min(R);t=0;diameter=5
while r<=N//2:
    r+=H*((r*(N-r)+N*diameter*H-1)//(N*diameter*H))
    t+=1
ck(t==29 and r==1940640,'two-layer growth threshold')
print('PASS 512 winding-five phase laws and arbitrary closure from 122 factors')
