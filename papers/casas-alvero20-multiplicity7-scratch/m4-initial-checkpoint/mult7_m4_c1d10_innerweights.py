from itertools import product
from collections import Counter
from weighted_pivot import initial_forms
from mult7_fast_field import HasseDDRing
f=open('mult7-m4-c1d10-fields.out');d,*P=map(int,next(f).split());Z=(0,)*d;O=(1,*Z[1:]);R=HasseDDRing(1,1,P)
def sc(c,x=O):return R.fadd(Z,x,c)
def power(x,k):
 y=O
 for i in range(k):y=R.fmul(y,x)
 return y
D=sc(10);roots=[Z,O,D]+[p for l in f if (p:=tuple(map(int,l.split()))) not in (O,D)]
assert len(roots)==10
from math import comb
import sympy as sy
a,b,u=sy.symbols('a b u');su=-9*b*b-2*b
p=sy.Poly(sy.resultant(a*a+12*a+7*su,4*(a*a+a*b+b*b)+15*(a+b)+su,a),b,modulus=19)
pp=sy.Poly(sy.resultant(p.as_expr(),u-su,b),u,modulus=19)
allowed=sy.Poly(pp.as_expr()*u*(u-10),u,modulus=19)
def ep(pol,v):
 s=Z
 for c in pol.all_coeffs():s=R.fadd(R.fmul(s,v),O,int(c))
 return s
@__import__('functools').lru_cache(None)
def pool_for(weights):
 U=set()
 for low in (0,7,11):
  C=10 if low==11 else 0
  V=(-4*low**3-15*low*low-C*low)%19
  f2=FastField2(1,1,(1,0,1))
  OO=(1,0);ZZ=(0,0)
  def scale(a,x=OO):return f2.fadd(ZZ,x,a)
  P=[ZZ]
  for i in range(19):
   for j in range(19):
    x=(i,j);z=ZZ
    for t in (4,15,C,V):z=f2.fadd(f2.fmul(z,x),OO,t)
    if z==ZZ and x not in P:P.append(x)
  for y in product(P,repeat=len(weights)):
   W=ZZ
   for a,x in zip(weights,y):W=f2.fadd(W,x,a)
   r=scale(-1,W)
   if r[1]==0:U.add((r[0],1))
   else:U.add(((r[0]*r[0]+r[1]*r[1])%19,(-2*r[0])%19,1))
 T=FastField2(1,1,(6,2,8,1));O3=(1,0,0);Z3=(0,0,0);b=(0,1,0)
 def A(c,x=O3):return T.fadd(Z3,x,c)
 b2=T.fmul(b,b);u=T.fadd(A(-9,b2),b,-2)
 aa=A(-33);aa=T.fadd(aa,b,4);bb=T.fadd(T.fadd(A(4,b2),b,15),u,-27)
 a=A(-1,T.fmul(bb,T.finv(aa)))
 r=T.fadd(T.fadd(O3,a,-1),b,-1)
 for seq in product((Z3,a,b,r),repeat=len(weights)):
  W=Z3
  for c,x in zip(weights,seq):W=T.fadd(W,x,-c)
  if W[1:]==(0,0):U.add((W[0],1))
 return U
from mult7_fast_field import HasseDDRing as FastField2
for M,g in [(367,17),(1455,10),(2255,6),(3183,7)]:
 ks=[k for k in range(7,19) if M>>(k-7)&1];n=len(ks)
 H,E=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*(n+1),8,13,7)
 alpha=[H.get((9,1,tuple(int(i==j) for i in range(n+1))),0) for j in range(n)]
 def ev(P,w,j,r):
  q=Z
  for (W,t,A),c in P.items():
   if t==1 and W==w and A[-1]==j:
    u=O
    for x,k in zip(r,A):u=R.fmul(u,power(x,k))
    q=R.fadd(q,u,c)
  return q
 vels=[]
 for x in roots:
  if x==Z:vels.append(Z);continue
  D0=R.fadd(R.fadd(sc(12*14,power(x,11)),power(x,3),4),power(x,2),12)
  S0=R.fadd(R.fadd(sc(-4,power(x,12)),power(x,3),-11),power(x,2),15)
  vels.append(sc(-1,R.fmul(S0,R.finv(D0))))
 assert vels[1]==Z and vels[2]==O
 C=Counter()
 j=w=0
 for t in product(range(10),repeat=n-4):
  ix=(0,0,1,2,*t);x=[roots[i] for i in ix]
  if any(sum(c*v[j] for c,v in zip(alpha,x))%19 for j in range(d)):continue
  inner=(sum(1 for c,i in zip(alpha[4:],ix[4:]) if c and not i))
  # q3 and q2 variation from H10/H9 at fixed c=1,d=10.
  s4=ev(E,13,4,x);g5=ev(E,13,5,x);K=sc(14*g)
  q31=R.fadd(sc(-11*10,s4),g5,-66*10**2)
  q21=R.fadd(R.fadd(sc(-10,q31),s4,-55),g5,-220)
  def Y(t):
   return R.fadd(R.fadd(R.fadd(R.fadd(R.fmul(K,power(t,13)),R.fmul(q21,power(t,2))),R.fmul(q31,power(t,3))),R.fmul(s4,power(t,4))),R.fmul(g5,power(t,5)))
  S=R.fadd(Y(D),Y(O),-pow(10,12,19))
  L=tuple(sum(c*vels[i][j] for c,i in zip(alpha,ix))%19 for j in range(d))
  kind=(inner,bool(any(L)),bool(any(S)))
  C[kind]+=1
  if inner==0 and not any(L):
   Y0=Y(O)
   uT=sc(-pow((10-10**12)%19,-1,19)*pow(g,-1,19),S)
   dw0=Z;dw2=Z
   for al,ii in zip(alpha,ix):
    if not al or ii==0:continue
    r=roots[ii];D0=R.fadd(R.fadd(sc(12*14,power(r,11)),power(r,3),4),power(r,2),12)
    H0=R.fadd(R.fadd(sc(66*14,power(r,10)),power(r,2),6),r,12)
    S0=R.fadd(R.fadd(sc(-48,power(r,11)),power(r,2),-33),r,30)
    V0=R.fadd(r,power(r,12),-1)
    W2=R.fadd(R.fadd(R.fmul(H0,R.fmul(vels[ii],vels[ii])),R.fmul(S0,vels[ii])),V0,17)
    W0=R.fadd(R.fadd(sc(pow(g,-1,19),R.fadd(Y(r),R.fmul(power(r,12),Y0),-1)),R.fmul(V0,uT)),Z)
    inv=R.finv(D0)
    dw0=R.fadd(dw0,R.fmul(W0,inv),-al)
    dw2=R.fadd(dw2,R.fmul(W2,inv),-al)
   C0=R.fadd(dw0,ev(H,10,0,x))
   verdict='open'
   if not any(dw2) and any(C0):verdict='H1'
   elif any(dw2):
    ww=sc(-1,R.fmul(C0,R.finv(dw2)))
    if not any(ww):verdict='drift-zero'
    else:
     un=R.fadd(sc(17),R.fmul(uT,R.finv(ww)))
     if any(ep(allowed,un)):verdict='low-obstruction'
   print('next',M,*ix,verdict,flush=True)
  else:
   ww=tuple(c for c,j,k in zip(alpha,ix,ks) if j==0 and k>=11 and c)
   assert ww
   keep=[]
   for pp in pool_for(ww):
    v=Z
    for c in reversed(pp):v=R.fadd(R.fmul(v,L),O,c)
    if v==Z:keep.append(pp)
   print('weighted-inner',M,*ix,ww,'open' if keep else 'reject',keep,flush=True)

 print(M,dict(C),flush=True)
