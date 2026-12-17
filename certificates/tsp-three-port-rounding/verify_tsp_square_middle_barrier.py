from itertools import product
from fractions import Fraction as F
import sys
N=12
E=[(2*l+a,2*((l+1)%6)+b) for l in range(6) for a,b in product(range(2),repeat=2)]
X=list(map(F,'1 0 1/2 1 0 1/2 1 0 1 0 1/2 1 1/2 0 0 1 1/2 1 1/2 1/2 1 0 0 1/2'.split()))
Q=[i for i,z in enumerate(X) if z]
T=[
 ([2,3,5,6,8,11,12,15,16,18],[0,17]),
 ([10,11,12,15,17,19],[0,2,3,6,8,20]),
 ([2,5,11,15,19,23],[3,6,8,17,18,20]),
 ([3,6,8,10,11,15,19,23],[0,16,17,20]),
 ([0,3,5,6,8,10,16,17,20,23],[11,15]),
 ([0,3,5,6,8,10,18,19,20,23],[11,12])
]
def check(x,msg):
 if not x:raise ValueError(msg)
if '--negative' in sys.argv:T[0]=T[1]
for v in range(N):
 check(sum(x for e,x in zip(E,X,strict=True) if v in e)==2,'subtour degree')
 check(sum(x for i,(e,x) in enumerate(zip(E,X,strict=True)) if i//4%2 and v in e)<=1,'port cap')
for z in range(1,1<<(N-1)):
 check(sum(x for (a,b),x in zip(E,X,strict=True) if bool(z>>a&1)!=bool(z>>b&1))>=2,'subtour cut')
for i in (1,3,5):check(sum(X[4*i:4*i+4])==F(3,2),'bundle mass')
A=[[(v^a^b,j) for j,(a,b) in enumerate(E) if v in (a,b) and j in Q] for v in range(N)]
H=set()
def go(v,W,S):
 if len(W)==N:
  for k,j in A[v]:
   if k==0:H.add(tuple(sorted(S+[j])))
 else:
  for a,j in A[v]:
   if a not in W:go(a,W|{a},S+[j])
go(0,{0},[])
b=E.index((9,11))
check(len(H)==2 and X[b]==F(1,2) and all(b in S for S in H),'Hamilton obstruction')
Y=[0]*len(E)
for F0,M0 in T:
 W={0};D=[0]*N
 for j in F0+M0+M0:
  a,b=E[j];D[a]+=1;D[b]+=1;Y[j]+=1
 for i in range(N):
  for j in F0+M0:
   a,b=E[j]
   if a in W or b in W:W.update((a,b))
 check(len(W)==N and all(d%2==0 for d in D),'Eulerian support')
check(all(F(n,6)<=4*x/3 for n,x in zip(Y,X,strict=True)),'Eulerian coordinate cap')
print('PASS intermediate square ring: Hamilton obstruction, six-state Euler repair')
