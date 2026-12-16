import sys
from itertools import combinations,permutations,product
from fractions import Fraction as F
from functools import lru_cache
BUDGET=3 if '--test-impossible' in sys.argv else 4
P={0,1,2}; U={(3,4),(5,6)}
e=lambda a,b:tuple(sorted((a,b)))
E=sorted(set(combinations(range(7),2))-U); I={e:i for i,e in enumerate(E)}
mask=lambda J:sum(1<<I[g] for g in J if g in I)
D=[mask(g for g in E if i in g) for i in range(7)]
C=[(mask(combinations(sorted((*p,z)),2)),F(1)) for p in sorted(U) for z in sorted(set(range(7))-set(p))]
C+=[(mask(combinations(sorted(P),2)),F(1,2))]
def inds(s):
 while s:
  a=s&-s;yield a.bit_length()-1;s-=a
@lru_cache(maxsize=None)
def adjacent(s,c):
 # All minors are smaller than the modulus by Hadamard, each row norm <=sqrt(6).
 p=1000000007;J=list(inds(s));n=len(J)
 A=[[int(row>>j&1) for j in J] for row in D+[C[i][0] for i in inds(c)]]
 if len(A)<n-1:return False
 r=0
 for j in range(n):
  z=next((k for k in range(r,len(A)) if A[k][j]),None)
  if z is None:continue
  A[r],A[z]=A[z],A[r];iv=pow(A[r][j],-1,p)
  for k in range(r+1,len(A)):
   if A[k][j]:
    q=A[k][j]*iv%p
    for i in range(j+1,n):A[k][i]=(A[k][i]-q*A[r][i])%p
  r+=1
  if r==n-1:return True
 return False
V={}
for p in permutations(range(7)):
 for k in (3,5,7):
  H={e(p[i],p[(i-1)%k]):F(1,2) for i in range(k)}
  H.update({e(p[i],p[i+1]):F(1) for i in range(k,7,2)})
  if H.keys()&U:continue
  V[tuple(H.get(g,F(0)) for g in E)]=(mask(H),0)
counts=[len(V)]
for k,(row,b) in enumerate(C):
 L=[];R=[];N={}
 for v,(s,c) in V.items():
  d=b-sum(v[j] for j in inds(row))
  if d>=0:N[v]=(s,c|((1<<k) if not d else 0))
  if d>0:L.append((v,s,c,d))
  if d<0:R.append((v,s,c,-d))
 for v,a,c,d in L:
  for w,b,h,t in R:
   if adjacent(a|b,c&h):
    f=d/(d+t);N[tuple(x+f*(y-x) for x,y in zip(v,w))]=(a|b,(c&h)|(1<<k))
 V=N;counts.append(len(V))
print('sweep counts',counts,flush=True)
A=[[I[e(p[u],p[v])] for u,v in E] for a in permutations(P)
 for b in permutations(range(3,7)) if {e(b[0],b[1]),e(b[2],b[3])}==U for p in [a+b]]
seen=set();failed=[];orb=0
for v in sorted(V):
 if v in seen:continue
 seen.update(tuple(v[j] for j in a) for a in A);orb+=1
 H={g:w for g,w in zip(E,v) if w}|{g:F(1) for g in sorted(U)}
 S={1:[],2:[],4:[]};caps=[BUDGET*w for w in H.values()]
 for q in product(*(range(min(2,int(c))+1) for c in caps)):
  par=0;r=1
  for (u,w),z in zip(H,q):
   if z&1:par^=(1<<u)|(1<<w)
  tag=par^7
  if tag not in S:continue
  for _ in range(7):
   for (u,w),z in zip(H,q):
    if z and ((r>>u|r>>w)&1):r|=(1<<u)|(1<<w)
  if r==127:S[tag].append(q)
 W=next((T for T in product(*S.values()) if
  all((sum(a) if g not in U else sum(2-z%2 for z in a))<=c
      for g,c,a in zip(H,caps,zip(*T)))),None)
 if W is None:failed.append(H)
 print('orbit',[(g,str(w)) for g,w in H.items()],W,flush=True)
print('orbits',orb,'failed',failed)
if seen!=set(V):raise ValueError('orbit closure')
from collections import Counter
denoms=Counter(max(w.denominator for w in v) for v in V)
for v,(s,c) in V.items():
 if any(sum(v[j] for j in inds(row))!=1 for row in D):raise ValueError('degree')
 if any(w<0 for w in v):raise ValueError('negative')
 if s!=sum(1<<j for j,w in enumerate(v) if w):raise ValueError('support')
 if c!=sum(1<<k for k,(row,b) in enumerate(C) if sum(v[j] for j in inds(row))==b):
  raise ValueError('active cut labels')
 for A_ in range(1,127):
  cut=lambda g:((A_>>g[0])^(A_>>g[1]))&1
  h=sum(cut(g)*w for g,w in zip(E,v))+sum(cut(g) for g in U)
  if h<(1 if 0<(A_&7)<7 else 2):raise ValueError('full cut')
if len(V)!=384 or orb!=13 or failed or denoms!={2:312,4:72}:raise ValueError('completion',denoms)
print('PASS',len(V),'labeled vertices, 13 robust orbits; denominators:',denoms)
