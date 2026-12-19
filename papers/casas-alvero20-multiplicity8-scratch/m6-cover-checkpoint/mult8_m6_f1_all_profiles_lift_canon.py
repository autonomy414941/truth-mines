from itertools import combinations
from collections import Counter
import sys
from pivot_lift_unit import UnitRing
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=(UnitRing(2*self.e,self.unit,self.pol,precision=20) if hasattr(self,"unit") else HasseDDRing(2*self.e,self.K,self.pol,precision=20))').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
I=[x.split() for x in open('mult8-m6-f1-all-profiles-index')]
s=447;ks=[8,9,10,11,12,13,15,16];seen=set();C=Counter()
def rows():
 for l in open('mult8-m6-f1-all-profiles-fields.out'):
  if l.startswith(('large ','field-failed ')):
   print('field-gap',l.strip(),flush=True);continue
  ix,d,*s=map(int,l.split());yield ix,d,s
start=int(sys.argv[1]) if len(sys.argv)>1 else 0;end=int(sys.argv[2]) if len(sys.argv)>2 else len(I)
for ix,d,V in rows():
 if not start<=ix<end:continue
 F=tuple(V[:d+1]);VV=V[d+1:];assert len(VV)==19*d
 coll=[tuple(VV[i:i+d]) for i in range(0,len(VV),d)];a,b,c,du,e,f,g=coll[:7];Q=coll[7:];Z=(0,)*d;O=(1,*Z[1:])
 B=[a,b,c,du,e,f,g,f]
 R0=UnitRing(1,O,F,precision=20);K=R0.fadd(Z,Q[-1],13)
 def fr(x):
  if not any(x[1:]):return x
  y=O;k=19
  while k:
   if k&1:y=R0.fmul(y,x)
   x=R0.fmul(x,x);k//=2
  return y
 org=tuple(B+Q);orbit=[org]
 v=tuple(fr(x) for x in org)
 while v!=org:
  orbit.append(v);assert len(orbit)<=d
  v=tuple(fr(x) for x in v)
 key=(F,min(orbit))
 if key in seen:continue
 seen.add(key)
 def ev(P,x):
  y=Z
  for q in reversed(P):y=R0.fadd(R0.fmul(y,x),q)
  return y
 if any(ev(Q,r)!=Z for r in B if r!=Z):
  C['impossible']+=1;continue
 mult={}
 for r in set(B):
  M=Q[:];k=0
  while M and ev(M,r)==Z:
   k+=1;M=[R0.fadd(Z,q,i) for i,q in enumerate(M) if i]
  mult[r]=k
 def visits(i,L,b0):
  if i==8:yield L;return
  r=B[i];k=b0.get(r,0)
  if r==Z and i:yield from visits(i+1,L+[None],b0)
  for j in range(min(mult[r],k+1)):
   yield from visits(i+1,L+[(r,j)],{**b0,r:max(k,j+1)})
 R=UnitRing(5,K,F,precision=20) if any(K[1:]) else HasseDDRing(5,K[0],F,precision=20)
 for L in visits(0,[],{}):
  U=list(dict.fromkeys(t for t in L if t is not None));W=dict(zip(ks,[U.index(t) if t is not None else None for t in L]));rr=[a for a,j in U]
  R.pairs=[(i,j) for i,j in combinations(range(len(U)),2) if rr[i]==rr[j]]
  R.hasse_mark=W[8];offs=[6]+[11]*len(U)+[10]*(1+len(R.pairs))
  try:
   z=rk(R,s,W,[1]*len(U),rr,offs,7,8)
   if z=='not-singular':z=R.reject(s,W,[1]*len(U),rr,offs,7,8)
  except (AssertionError,StopIteration):z='engine'
  ok=isinstance(z,tuple) and (isinstance(z[0],int) and isinstance(z[1],tuple) or z==(1,2) or z[0]=='half-next' and z[1]==2)
  C[(d,ok)]+=1
  if not ok:print('open',ix,I[ix],F,K,L,z,flush=True)
 print('profile',ix,d,dict(C),flush=True)

