import sympy as S
from mult7_fast_field import HasseDDRing as Field
x,b,d,A=S.symbols('x b d A')
G=[S.sympify(l) for l in open('m5-799-ainner-c-e-profile.log').read().splitlines()[1:]]
assert len(G)==4
for f,n in S.factor_list(S.Poly(G[-1],A,modulus=19))[1]:
 P=tuple(int(f.nth(i))%19 for i in range(f.degree()+1));N=len(P)-1;R=Field(1,1,P);z=(0,)*N;a=(1,)+z[1:]
 alpha=(0,1)+z[2:] if N>1 else ((-P[0])%19,)
 def ev(q):
  P=S.Poly(q,A,modulus=19);y=z
  for k in range(P.degree(),-1,-1):y=R.fadd(R.fmul(y,alpha),a,int(P.nth(k)))
  return y
 Dr=ev(S.diff(G[2],d));D0=ev(G[2].subs(d,0))
 if not any(Dr):
  print('degenerate',N,alpha,D0,flush=True);continue
 D=R.fadd(z,R.fmul(D0,R.finv(Dr)),-1)
 B=R.fadd(R.fadd(z,ev(G[0].subs({b:0,d:0})),-1),D,-4)
 add=R.fadd;mul=R.fmul;sc=lambda k,x=a:add(z,x,k)
 q3=sc(-11,D);q2=alpha;q1=add(add(sc(-9,mul(q2,B)),mul(q3,mul(B,B)),-45),mul(B,mul(B,B)),-165);q0=add(add(add(sc(-330),q3,-120),q2,-36),q1,-8)
 q=[q0,q1,q2,q3,a]
 def evp(x,Q=q):
  y=z
  for c in Q[::-1]:y=add(c,mul(y,x))
  return y
 assert (not any(B) or not any(evp(B))) and (not any(D) or not any(evp(D))) and not any(evp(a))
 deriv=evp(D,[q1,sc(2,q2),sc(3,q3),sc(4)])
 print('PROFILE',N,int(not any(q0)),int(not any(deriv)),*P,*[v for w in (B,D,*q) for v in w],flush=True)
