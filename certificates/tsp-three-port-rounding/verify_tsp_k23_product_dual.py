from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import json

def ck(q,m):
    if not q:raise ValueError(m)
D=json.loads(Path(__file__).with_name('tsp-grouped-k23-product-dual.json').read_text())
ck(D['profile']==[0,0,1,1,1],'profile')
Y=list(map(F,D['y']));Z=list(map(F,D['z']))
L=list(range(4));R=list(range(4,10))
orders=[]
for s in [1,2]:
    for side,G in enumerate((L,R)):
        P=list(combinations(G,s));w=(F(2,3) if s==1 else F(1,3))/len(P)
        orders += [(side,A,w) for A in P]
Y0={(s,A):q for (s,A,_),q in zip(orders,Y)}
Y1={p:q for p,q in zip(product(L,R),Y[len(orders):])}
ck(len(Y1)==24 and len(Z)==10 and all(z<=0 for z in Z),'dual dimensions or sign')
X=[F(1) if j%2 else F(3,4) if j<4 else F(5,6) for j in range(10)]
ck(sum(-z*x for z,x in zip(Z,X))<=1,'dual cap')
N=0
for s in (1,2):
    for A,B in product(combinations(L,s),combinations(R,s)):
        T=set(A+B)
        for q in (0,1):
            U={i for i in range(10) if (q+sum(t<=i for t in T))%2}
            for o in [None]+[j for j in range(0,10,2) if j not in U]:
                v=[0 if j==o else 1 if j in U else 2 for j in range(10)]
                ck(Y0[0,A]+Y0[1,B]+(Y1[A[0],B[0]] if s==1 else 0)+sum(z*m for z,m in zip(Z,v))<=0,
                   'dual violation')
                N+=1
value=sum(y*w for y,(_,_,w) in zip(Y,orders))+sum(Y1.values())/36
ck(N==798 and value==F(D['lower'])==F(27,20),'coverage or bound')
print('PASS mixed grouped product dual 27/20 over all 798 local states')
