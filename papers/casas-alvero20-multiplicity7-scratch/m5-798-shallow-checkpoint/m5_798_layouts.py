from weighted_pivot import initial_forms
from pivot_lift_hasse_dd import HasseDDRing
from itertools import product
R=HasseDDRing(1,1,(1,0,1));a=(1,0);z=(0,0)
add=R.fadd;mul=R.fmul
def sc(i,x=a):return add(z,x,i)
def pw(x,i):
 w=a
 for _ in range(i):w=mul(w,x)
 return w
palette=[z]+[v for v in product(range(19),repeat=2) if pw(v,12)==a]
assert len(palette)==13
H,Q=initial_forms(798,{8:0,9:1,10:2,11:3,15:4,16:5},[1]*7,8,16,7)
def ev(H,n,V):
 out=z
 for (w,p,e),k in H.items():
  if w==8+n and p==1 and not e[-1]:
   val=a
   for x,j in zip(V,e):val=mul(val,pw(x,j))
   out=add(out,val,k)
 return out
def F(n,c,d,e,u):return ev(H,n,[z,c,d,e,u,e])
def T(n,c,d,e,u):
 v=[z,c,d,e,u,e]
 return add(ev(Q,n,v),ev(H,n,v),-14)
def vel(x):return sc(8,mul(x,add(a,x,-1)))
def dF2(c,d,e,u):
 # Derivative of 2(u-d)(u+d-2e) along the universal t-shift.
 x=add(u,d,-1);y=add(add(u,d),e,-2)
 dx=add(vel(u),vel(d),-1);dy=add(add(vel(u),vel(d)),vel(e),-2)
 return sc(2,add(mul(x,dy),mul(y,dx)))
from collections import Counter
C=Counter(); samples={}
for c,d,e,u in product(palette,repeat=4):
 if any(F(2,c,d,e,u)):continue
 C['H2']+=1
 if u!=d and any(e):C['nonalias e nonzero']+=1
 if any(add(F(3,c,d,e,u),dF2(c,d,e,u))):continue
 C['H3+vel']+=1
 s='T3 nonzero' if any(T(3,c,d,e,u)) else 'T3 zero'
 C[s]+=1
 print('LAY',c,d,e,u,T(3,c,d,e,u),flush=True)
 if s not in samples:samples[s]=(c,d,e,u,T(3,c,d,e,u))
print(dict(C));print(samples)
