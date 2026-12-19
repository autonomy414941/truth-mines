from itertools import product
from m5_native_ring import FastExt,Field
from pivot_lift_hasse_dd import HasseDDRing
from weighted_pivot import initial_forms
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
class ExtRing(HasseDDRing):
 def __init__(self,e,K,pol,precision):
  super().__init__(e,1,pol,precision)
  self.kappa=K
 def mul(self,a,b):
  e,d,M=self.e,self.d,self.M
  lo=[[0]*(2*d-1) for _ in range(e)];hi=[[0]*(2*d-1) for _ in range(e)]
  for i,u in enumerate(a):
   if not u:continue
   q,k=divmod(i,d)
   for j,v in enumerate(b):
    if not v:continue
    r,l=divmod(j,d);(lo if q+r<e else hi)[(q+r)%e][k+l]+=u*v
  def reduce(s):
   for j in range(2*d-2,d-1,-1):
    w=s[j]%M
    if w:
     for k,p in enumerate(self.pol[:-1]):s[j-d+k]-=w*p
   return [w%M for w in s[:d]]
  out=[]
  for a,b in zip(lo,hi):
   for j,u in enumerate(reduce(b)):
    if u:
     for k,v in enumerate(self.kappa):a[j+k]+=19*u*v
   out.extend(reduce(a))
  return tuple(out)
ks=[7,8,9,10,11,12,16]
inner=[18,4,16,3,9,1]
cases=[(2,0,pow(2*64%19,-1,19),inner+[1])]
for r in [0,3,4,9,16,18]:
 amp=(-pow(6*(r-1)%19,-1,19))%19
 cases.append((1,r,1,[(x*amp)%19 for x in inner+[r]]))
for den,tag,K,raw in cases:
 R=FastExt(2,(K,),(0,1),precision=7) if den==2 else ExtRing(1,(1,),(0,1),precision=14)
 rr=list(dict.fromkeys(x for x in raw if x));W={k:(rr.index(w) if w else None) for k,w in zip(ks,raw)}
 R.hasse_mark=W[7];R.pairs=[]
 F=lambda V:R.evaluation(575,W,V,[1]*len(rr),7)
 off=[4 if den==2 else 2]+[den+6]*len(rr)+[den+5]
 V=[R.monomial((x,),0) for x in rr]
 for n in range(1,6):
  assert all(not any(R.digit(y,j)) for y,i in zip(F(V),off) for j in range(i+n))
  B=[R.digit(y,i+n) for y,i in zip(F(V),off)];J=[]
  for j in range(len(V)):
   U=V[:];U[j]=R.add(U[j],R.monomial((1,),n));J.append([R.fadd(R.digit(y,i+n),w,-1) for y,i,w in zip(F(U),off,B)])
  I,C,A=solve(R,list(map(list,zip(*J))),B)
  if len(I)!=len(V) or C is None:print(den,tag,n,len(I),len(V),C,flush=True);break
  V=[R.add(x,R.monomial(w,n)) for x,w in zip(V,C)]
 else:print('open',den,tag)
