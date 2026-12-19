import sympy as S
from math import comb
x,y,d,e=S.symbols('x y d e');F=S.GF(19)
P=lambda z,v:S.Poly(z,v,modulus=19)
L=lambda j:P(x**j-1-8*j*(x**12-1),x).exquo(P((x-1)**2,x)).as_expr()
q4=2*e**2-4*e
d3=d**3-3*d**2-3*d*e**2+6*d*e
for a in (9,):
 M={j:(comb(7+j,7)*a**j-1+8*j)%19 for j in range(1,7)}
 A={j:L(j).subs(x,a)%19 for j in range(1,7)}
 v=pow(M[1],-1,19);R={j:(A[j]-A[1]*v*M[j])%19 for j in range(2,7)}
 assert not R[2]
 print(a,R,flush=True)
 q={3:-pow(R[3],-1,19)*(R[4]*q4+R[5]*13-R[6]),4:q4,5:13,6:-1}
 B=L(2)-v*M[2]*L(1);C=sum((L(j)-v*M[j]*L(1))*q[j] for j in q)
 U=lambda z:B.subs(x,z)
 V=lambda z:C.subs(x,z)
 D=U(e);N=-V(e); T=lambda z:U(z)*N+V(z)*D
 q[2]=N; q={k:(z*D if k!=2 else z) for k,z in q.items()};q[1]=-v*sum(M[j]*z for j,z in q.items())
 roots=[(d,d3+pow(R[3],-1,19)*(R[4]*q4+R[5]*13-R[6])),(y,sum(comb(7+j,9)*z*y**(j-2) for j,z in q.items() if j>=2)),(y,sum(comb(7+j,8)*z*y**(j-1) for j,z in q.items()))]
 G=[]
 for z,g in roots:
  U0=S.Poly((z-1)**2*T(z),z,domain=F.poly_ring(e)); V0=S.Poly(g,z,domain=F.poly_ring(e)); r=P(U0.resultant(V0),e)
  G.append(r);print('RES',r.degree(),flush=True)
 H=S.gcd(S.gcd(*G[:2]),G[2])
 if H.is_zero: print('ALL');continue
 for k in (P(D,e),P(e-1,e)):
  h=S.gcd(H,k)
  while h.degree()>0:H=H.exquo(h);h=S.gcd(H,k)
 print('LIVE',H.degree(),S.factor_list(H), 'DEN',P(D,e).degree(),S.factor_list(S.gcd(P(D,e),P(N,e))),flush=True)
