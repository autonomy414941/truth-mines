import sympy as S
from mult7_fast_field import HasseDDRing as F
b,x=S.symbols('b x')
q1=3*b**4+b*b;K=-8*(q1+9);q0=-K-q1-5
P=S.Poly(b*(K*b**12-3*b**5+8*b**3+q1*b+q0),b,modulus=19)
for f,j in S.factor_list(P)[1]:
 N=f.degree()
 if N==1:continue
 m=tuple(int(f.nth(i))%19 for i in range(N+1));R=F(1,1,m);z=(0,)*N;a=(1,)+z[1:];b=(0,1)+z[2:]
 mu=R.fmul;ad=R.fadd;sc=lambda k,x=a:ad(z,x,k)
 b2=mu(b,b);q1=ad(sc(3,mu(b2,b2)),b2)
 K=sc(-8,ad(q1,sc(9)));q0=ad(ad(sc(-5),K,-1),q1,-1)
 if not any(K):continue
 print('CASE',N,int(not any(q0)),*m,*[q for v in (b,z,z,K,q0) for q in v])
