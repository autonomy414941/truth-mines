from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import json
def ck(q,m):
    if not q:raise ValueError(m)
P=json.loads(Path(__file__).with_name('tsp-bridge-k2-k2-dual.json').read_text())
ck(P['sideword']==[[0,1],[0,1],[1,0],[1,0]] and P['permutation']==list(range(4)), 'profile')
y=list(map(F,P['dual_y']));z=list(map(F,P['dual_z']))
left=[4,5,6,7];right=[0,1,2,3]
labels=[*(tuple([0,(i,)]) for i in left),*(tuple([1,(i,)]) for i in right),
        *((0,a) for a in combinations(left,2)),*((1,b) for b in combinations(right,2))]
V=dict(zip(labels,y))
ck(len(y)==20 and len(z)==8 and all(t<=0 for t in z) and
   sum(-a*(F(1) if i%2 else F(3,4)) for i,a in enumerate(z))<=1,'dual cap')
m=0
for A,B in [*(((a,),(b,)) for a,b in zip(left,right)),
            *product(combinations(left,2),combinations(right,2))]:
    T=set(A+B)
    for bit in range(2):
        odd={i for i in range(8) if (bit+sum(j<=i for j in T))%2}
        evenmarks={i for i in range(0,8,2) if i not in odd}
        for k in range(1+len(A)):
            for Z in combinations(sorted(evenmarks),k):
                if k==2 and not 0<sum(Z[0]<j<=Z[1] for j in A+B)<len(A+B):continue
                u=[0 if i in Z else 1 if i in odd else 2 for i in range(8)]
                ck(V[0,A]+V[1,B]+sum(t*v for t,v in zip(z,u))<=0,'dual inequality')
                m+=1
ck(m==306 and sum(y[:8])/6+sum(y[8:])/18==F(13,9),'bound or coverage')
print('PASS grouped winding-two dual 13/9 over all 306 local states')
