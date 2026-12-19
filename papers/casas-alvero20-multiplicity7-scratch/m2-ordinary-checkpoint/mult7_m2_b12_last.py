from itertools import combinations
from math import lcm
from functools import lru_cache
from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=HasseDDRing(2*self.e,self.K,self.pol,precision=20)').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
F='mult7-m2-balg-0-fields.out'
with open(F) as f:
 d,N,*row=map(int,next(f).split());F=tuple(row[:d+1]);B=tuple(row[d+1:]);Z=(0,)*d;O=(1,*Z[1:]);P={tuple(v[1:]):v[0] for l in f if (v:=list(map(int,l.split())))}
R0=HasseDDRing(1,1,F,precision=20)
rs=[Z,O,B]+[v for v in P if v not in (O,B)]
def fr(x):
 y=O;k=19
 while k:
  if k&1:y=R0.fmul(y,x)
  x=R0.fmul(x,x);k//=2
 return y
@lru_cache(None)
def rootdeg(r):
 y=fr(r);n=1
 while y!=r:y=fr(y);n+=1
 return n
@lru_cache(None)
def basis(r):
 n=rootdeg(r);v=[O]
 for j in range(n):v.append(R0.fmul(v[-1],r))
 def Co(x):
  a=[[v[j][i] for j in range(n)]+[x[i]] for i in range(d)]
  for j in range(n):
   h=next(h for h in range(j,d) if a[h][j]);a[j],a[h]=a[h],a[j]
   t=pow(a[j][j],-1,19);a[j]=[x*t%19 for x in a[j]]
   for h in range(d):
    if h!=j:
     t=a[h][j];a[h]=[(x-t*y)%19 for x,y in zip(a[h],a[j])]
  assert all(not x[-1] for x in a[n:])
  return tuple(x[-1] for x in a[:n])
 P=tuple(-x%19 for x in Co(v[n]))+(1,)
 return P,Co
phi=[rs.index(fr(x)) for x in rs];seen=set();C=Counter()
for l in open('mult7-m2-b12-last.out'):
 M,_,G,n,*v=map(int,l.split());ks=v[:n];p=tuple(v[n:])
 T=tuple(rs[j] for j in p)
 if not any(P.get(x,0)>1 for x in T):continue
 z=p;u=tuple(phi[i] for i in p)
 while u!=p:z=min(z,u);u=tuple(phi[i] for i in u)
 key=(M,z)
 if key in seen:continue
 seen.add(key)
 def visits(i,L,A):
  if i==n:yield L;return
  x=T[i]
  if x==Z:yield from visits(i+1,L+[None],A);return
  a=A.get(x,0)
  for h in range(min(P[x],a+1)):yield from visits(i+1,L+[(x,h)],{**A,x:max(a,h+1)})
 dd=lcm(*(rootdeg(x) for x in T))
 if dd==1:ff=(0,1);co=lambda x:(x[0],)
 elif dd==d:ff=F;co=lambda x:x
 else:ff,co=basis(next(x for x in T if rootdeg(x)==dd))
 R=HasseDDRing(10,G,ff,precision=20)
 for L in visits(0,[],{}):
  U=list(dict.fromkeys(j for j in L if j is not None));rr=[co(x) for x,j in U]
  W=dict(zip(ks,[U.index(x) if x is not None else None for x in L]))
  R.hasse_mark=W[7];R.pairs=[(i,j) for i,j in combinations(range(len(U)),2) if rr[i]==rr[j]]
  off=[11]+[12]*len(U)+[11]*(1+len(R.pairs))
  X=[R.monomial(x,0) for x in rr];V=R.evaluation(M,W,X,[1]*len(U),7)
  if any(any(R.digit(y,j)) for y,o in zip(V,off) for j in range(o+1)):C['initial']+=1;continue
  try:
   a=rk(R,M,W,[1]*len(U),rr,off,6,7)
   if a=='not-singular':a=R.reject(M,W,[1]*len(U),rr,off,12,7)
  except (AssertionError,StopIteration):a='engine'
  good=isinstance(a,tuple) and (isinstance(a[0],int) and isinstance(a[1],tuple) or a==(1,2) or a[0]=='half-next' and a[1]==2)
  C['excl' if good else 'open']+=1
  if not good:print('open',M,G,ff,L,a,flush=True)
 print('now',M,dict(C),flush=True)
print(dict(C),flush=True)
