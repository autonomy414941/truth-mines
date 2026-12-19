from math import comb
from itertools import combinations
from pivot_lift_unit import UnitRing
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=UnitRing(2*self.e,self.unit,self.pol)').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
s=447;ks=[k for k in range(8,19) if s>>(k-8)&1]
coef=[0]*20
for i in range(18,1,-1):
 if i<8 or i in ks:coef[i]=(-comb(20,i)//19-sum(comb(j,i)*coef[j] for j in range(i+1,19)))%19
g6=(comb(20,14)//19+sum(comb(j,14)*coef[j] for j in range(14,19)))%19
Z=(0,0);O=(1,0);u=(0,1);mod=lambda x:x%19
for F,A,gg in [((1,0,1),[(17,3),(17,3),(17,16),(3,0),(10,9),O],(mod(1+6*(10-1)),mod(6*9))),
                 ((1,0,1),[(3,0),(3,0),(5,4),(7,0),(7,0),O],(3,0)),
                 ((1,0,1),[(3,0),(3,0),(5,4),(8,0),(7,0),O],(3,0))]:
 R=UnitRing(1,O,F)
 q=[Z]*6+[O]
 for i in reversed(range(6)):
  y=O
  for j in range(i+1,7):y=R.fmul(y,A[i]);q[i]=R.fadd(q[i],R.fmul(y,q[j]),-comb(8+j,8+i))
 l=Z
 for y in q:l=R.fadd(l,y,-1)
 K=R.fadd(Z,l,g6)

 def val(q,x):
  y=Z
  for h in reversed(q):y=R.fadd(R.fmul(y,x),h)
  return y
 Q=q+[Z]*4+[l]
 B=A+[gg,O];mul={}
 for x in set(B)-{Z}:
  assert val(Q,x)==Z
  D=Q[:];m=0
  while D and val(D,x)==Z:
   m+=1;D=[R.fadd(Z,y,i) for i,y in enumerate(D) if i]
  mul[x]=m
 def layouts(i,k,W):
  if i==len(B):yield W;return
  x=B[i]
  if x==Z:yield from layouts(i+1,k,W+[None]);return
  for j in range(min(k.get(x,0)+1,mul[x])):
   yield from layouts(i+1,{**k,x:max(k.get(x,0),j+1)},W+[(x,j)])
 R=UnitRing(5,K,F)
 for L in layouts(0,{},[]):
  U=list(dict.fromkeys(x for x in L if x is not None));rr=[x for x,j in U];W={k:U.index(x) if x in U else None for k,x in zip(ks,L)}
  R.hasse_mark=W[8];R.pairs=[(i,j) for i,j in combinations(range(len(U)),2) if rr[i]==rr[j]]
  off=[6]+[11]*len(U)+[10]*(len(R.pairs)+1)
  res=rk(R,s,W,[1]*len(U),rr,off,5,8)
  if res=='not-singular':res=R.reject(s,W,[1]*len(U),rr,off,5,8)
  print(F,L,res,flush=True)
