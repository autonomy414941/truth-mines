import sympy as S
from mult7_fast_field import HasseDDRing as F
from weighted_pivot import initial_forms
d=S.symbols('d');f=S.Poly(d**5+d**4+2*d**3-2*d*d-7*d+4,d,modulus=19)
ks=[7,8,9,10,11,15,16];H,_=initial_forms(799,dict(zip(ks,range(len(ks)))),[1]*8,7,10,7)
print(S.factor_list(f))
for g,n in S.factor_list(f)[1]:
 P=tuple(int(g.nth(k))%19 for k in range(g.degree()+1));N=len(P)-1
 R=F(1,1,P);z=(0,)*N;a=(1,)+z[1:];ad=R.fadd;mu=R.fmul
 sc=lambda n,x=a:ad(z,x,n)
 D=(0,1)+z[2:] if N>1 else sc(-P[0])
 def pw(x,k):
  y=a
  for j in range(k):y=mu(y,x)
  return y
 def ev(xs,x):
  y=z
  for j,k in enumerate(xs):y=ad(y,pw(x,j),k)
  return y
 C=ev([6,-2,4,2,9],D)
 U=ad(ad(ad(sc(7),pw(C,2),-2),mu(C,D),4),D,-2)
 V=ad(ad(ad(sc(3),pw(D,2)),pw(C,3),7),mu(C,pw(D,2)),-2)
 if not any(U) or not any(C) or not any(D):print('invalid');continue
 E=mu(sc(-1,V),R.finv(U))
 q4=sc(-2,E);q3=ad(sc(8,pw(D,2)),mu(D,E),3)
 q2=ad(ad(ad(sc(-5,pw(C,3)),mu(E,pw(C,2)),-4),mu(C,pw(D,2)),-4),mu(mu(C,D),E),8)
 K=ad(ad(ad(sc(-16),q4,-1),q3,-1),q2,-1)
 def Q(x):return ad(ad(ad(ad(mu(K,pw(x,12)),pw(x,5),16),mu(q4,pw(x,4))),mu(q3,pw(x,3))),mu(q2,pw(x,2)))
 def QD(x):return ad(ad(ad(ad(sc(12,mu(K,pw(x,11))),pw(x,4),80),mu(q4,pw(x,3)),4),mu(q3,pw(x,2)),3),mu(q2,x),2)
 assert all(not any(Q(x)) for x in (a,C,D,E))
 W=[z,a,C,D,E,D,E,z]
 H3=z
 for (w,p,ex),v in H.items():
  if w!=10:continue
  y=a
  for x,k in zip(W,ex):y=mu(y,pw(x,k))
  H3=ad(H3,y,v)
 U0=ad(ad(z,E,2),D,-1)
 print('case',N,C,D,E,K,q2,'derivatives',[QD(x) for x in (D,E)],'reflection',Q(U0), 'H3',H3,flush=True)
