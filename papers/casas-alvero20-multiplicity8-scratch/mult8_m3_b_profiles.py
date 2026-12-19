import sympy as S
from itertools import product
from weighted_pivot import initial_forms,show
from pivot_lift import Ring
Q2=(-7,-1,1);Q5=(-9,8,-5,-3,-7,1)
blocks=[]
for pol in (Q2,Q5):
 d=len(pol)-1;R=Ring(1,1,pol);t=(0,1)+(0,)*(d-2)
 def pwr(x,n):
  y=R.one[:d]
  while n:
   if n&1:y=R.fmul(y,x)
   x=R.fmul(x,x);n//=2
  return y
 blocks.append([pwr(t,19**i) for i in range(d)])
rs=[(0,)*6,(1,0,0,0,0,0),(10,0,0,0,0,0)]
rs.extend((x[0],x[1],0,0,0,0) for x in blocks[0]);rs.extend((x[0],0,*x[1:]) for x in blocks[1])
for s in (183,727,1127,1591):
 ks=[k for k in range(8,19) if s>>(k-8)&1];U=dict(zip(ks,range(len(ks))))
 H,T=initial_forms(s,U,[1]*(len(ks)+1),8,9,8)
 L=show(H,9)
 C=[L.get(tuple(int(i==j) for j in range(len(ks)+1)),0) for i in range(len(ks))]
 ok=[]
 for tt in product(range(len(rs)),repeat=len(ks)-3):
  if next((j for j in tt if j in (3,4)),3)!=3 or next((j for j in tt if j>=5),5)!=5:continue
  w=(0,1,2,*tt)
  if any(sum(c*rs[j][i] for c,j in zip(C,w))%19 for i in range(6)):continue
  ok.append(tt)
 print(s,ks,ok,flush=True)
