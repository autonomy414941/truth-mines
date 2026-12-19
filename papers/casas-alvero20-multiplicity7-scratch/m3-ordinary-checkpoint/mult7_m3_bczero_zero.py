from math import comb
from itertools import product
from pivot_lift_hasse_dd import HasseDDRing
from collections import Counter
ee=open('mult7_m2_b12_half_all.py').read()
exec(ee[:ee.index('def powr')])
p=lambda x:x%19
M=2599;G=4;k=20;ks=[7,8,9,12,16,18];q=[1,0,0,0,2,0]
C=[0]*20;U=[0]*20
for i in range(18,1,-1):
 if i>=7 and i not in ks:continue
 x=q[ks.index(i)] if i in ks else 0
 c0=-comb(20,i)//19
 C[i]=p(c0-sum(comb(j,i)*C[j] for j in range(i+1,19)))
 U[i]=p((20-i)*c0*x-sum(comb(j,i)*(U[j]+(j-i)*C[j]*x) for j in range(i+1,19)))
d=lambda l:p(comb(20,l)//19+sum(comb(j,l)*C[j] for j in range(l,19)))
dd=lambda l:p(sum(comb(j,l)*U[j] for j in range(l,19)))
v=dd(10);u=dd(11);w=d(12)
assert d(10)==G and d(11)==17*G%19
A=p(-8*G);B=p(5*G-7*v);C=p(-5*G-u-v-w+5*v*v*pow(G,-1,19))
D=p(B*B-4*A*C)
print('sigma,tau,g5',v,u,w,'quadratic',A,B,C,'disc',D)
sq=[z for z in range(19) if z*z%19==D]
if sq:F=(0,1);rts=[(p((-B+t)*pow(2*A,-1,19)),) for t in sq]
else:
 F=(1,0,1);s=next(z for z in range(19) if z*z%19==-D%19);rts=[(p(-B*pow(2*A,-1,19)),p(t*pow(2*A,-1,19))) for t in (s,-s)]
assert D!=0
R=HasseDDRing(9,1,F,precision=4);O=R.one[:R.d];Z=R.zero[:R.d]
def sc(x,n):return R.fadd(Z,x,n)
V0=[R.monomial(sc(O,1),0),R.monomial(sc(O,2),0)]
W={7:0,8:None,9:None,12:None,16:1,18:None}
R.hasse_mark=0;R.pairs=[]
def eq(V):
 H,A,B,N=R.evaluation(M,W,V,[1,1],7)
 return [H,A,R.add(R.add(B,A,-1),R.mul(N,R.monomial(sc(O,10),1))),N]
da=p(-(5*v+6*(17*G)-5*G)*pow(12*G,-1,19))
for z in rts:
 V=[R.add(V0[0],R.monomial(sc(O,da),1)),R.add(V0[1],R.monomial(z,1))]
 Off=[10,12,13,11]
 print("initial",z,[[ (h,R.digit(a,h)) for h in range(o+2) if any(R.digit(a,h))] for a,o in zip(eq(V),Off)])
 assert all(not any(R.digit(a,h)) for a,o in zip(eq(V),Off) for h in range(o+2))
 # First normalized H1/E/H7 order here is determined. Resolve the next digits with two full-rank columns.
 for n in range(2,8):
  h=[R.digit(a,o+n) for a,o in zip(eq(V),Off)]
  cols=[]
  for j in range(2):
   T=V[:];T[j]=R.add(T[j],R.monomial(O,n))
   cols.append([R.fadd(R.digit(a,o+n),b,-1) for a,o,b in zip(eq(T),Off,h)])
  try:r,C2,Q=solve(R,list(map(list,zip(*cols))),h)
  except Exception: raise
  assert len(r)==2,r
  if C2 is None:
   print('exact rejection',z,n,h);break
  V=[R.add(a,R.monomial(c,n)) for a,c in zip(V,C2)]
 else:print('OPEN',z)
