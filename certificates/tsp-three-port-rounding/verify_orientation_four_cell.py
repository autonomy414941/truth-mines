"""Exact joint boundary-and-bundle vertex enumeration; SciPy discovery only."""
from fractions import Fraction as F
from itertools import combinations,product
from sys import argv
from pathlib import Path
import json
T=list(product((1,2),(0,1),(0,1)))
E=list(product((0,1),repeat=2))
I=[]
for j in range(12):
 I.append((tuple(-int(i==j) for i in range(12)), F(0)))
I.append((tuple(int(s==2) for s,h,k in T)+(0,)*4,F(1,3)))
for i,w in product((1,2),(0,1)):
 a=tuple(int((t[0]==1 and t[i]==w) or (t[0]==2 and t[i]==1)) for t in T)
 b=tuple(F((1 if w else -1)*4*int(e[i-1]==0),3) for e in E)
 I.append((a+b,F(4,3) if w else F(0)))
I.extend((tuple([0]*8+[-int((a==b)==same) for a,b in E]),F(-1,4)) for same in (0,1))
N=[(1,)*8+(0,)*4+(1,),(0,)*8+(1,)*4+(1,)]
def exact(A):
 n=len(A)
 A=[list(map(F,row)) for row in A]
 for j in range(n):
  k=next((k for k in range(j,n) if A[k][j]),None)
  if k is None:return
  A[j],A[k]=A[k],A[j]
  s=A[j][j];A[j]=[x/s for x in A[j]]
  for k,row in enumerate(A):
   if k==j or not row[j]:continue
   a=row[j];A[k]=[x-a*y for x,y in zip(row,A[j])]
 return tuple(row[-1] for row in A)
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
X=set()
for J in combinations(I,10):
 x=exact(N+[r+(b,) for r,b in J])
 if x is not None and all(dot(x,r)<=b for r,b in I):X.add(x)
if len(X)!=216:raise ValueError('boundary-bundle vertices',len(X))
with Path(__file__).with_name('orientation-four-cell-certificates.json').open() as f:
 certs=json.load(f)
if '--test-missing' in argv:certs.pop()
seen=set()
for Q,law in certs:
 x=tuple(map(F,Q))
 if x not in X or x in seen:raise ValueError('incorrect vertex')
 seen.add(x)
 C=[F(1,3)]*2+[F(4,3)*p for p in x[8:]]
 mass=[F(0)]*8;load=[F(0)]*6
 for i,q,w in law:
  w=F(w)
  if type(i) is not int or not 0<=i<8 or w<=0:raise ValueError('type or mass')
  s,h,k=T[i]
  if len(q)!=4 or any(type(j) is not int or not 0<=j<=2 for j in q) or sum(q)!=s:
   raise ValueError('internal multiplicities')
  ev=tuple(int(sum(m for e,m in zip(E,q,strict=True) if e[j]==0)%2==h0) for j,h0 in enumerate((h,k)))
  mass[i]+=w
  for j,t in enumerate(ev+tuple(q)):load[j]+=w*t
 if tuple(mass)!=x[:8] or any(a>b for a,b in zip(load,C,strict=True)):
  raise ValueError('mass or budget')
if seen!=X:raise ValueError('missing vertex',len(X-seen))
print('PASS all 216 joint boundary and four-cell bundle vertices')
