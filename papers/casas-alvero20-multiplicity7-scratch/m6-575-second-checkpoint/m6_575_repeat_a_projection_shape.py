import sympy as S
from math import comb
x,d,e=S.symbols('x d e');P=lambda t:S.Poly(t,x,modulus=19)
A=[P(x**j-1-8*j*(x**12-1)).exquo(P((x-1)**2)) for j in range(1,7)]
M=[P(comb(7+j,7)*x**j-1+8*j) for j in range(1,7)]
D=A[0]*M[1]-A[1]*M[0]
print('D',D.as_expr(),S.factor_list(D))
q6=-1;q5=13;q4=2*e**2-4*e;q3=d**3-3*d**2-3*d*e**2+6*d*e
q=[q3,q4,q5,q6]
R=S.expand(sum(p.as_expr()*v for p,v in zip(A[2:],q)))
S0=S.expand(sum(p.as_expr()*v for p,v in zip(M[2:],q)))
N1=S.expand(-R*M[1].as_expr()+S0*A[1].as_expr())
N2=S.expand(-A[0].as_expr()*S0+M[0].as_expr()*R)
AA=lambda j,t:A[j-1].as_expr().subs(x,t)
T=lambda t:S.Poly(S.expand(AA(1,t)*N1+AA(2,t)*N2+D.as_expr()*sum(AA(i,t)*v for i,v in zip(range(3,7),q))),x,d,e,modulus=19)
U,V=T(d),T(e)
F=S.GF(19).poly_ring(x,d);P1=S.Poly(U.as_expr(),e,domain=F);P2=S.Poly(V.as_expr(),e,domain=F)
print('d/e prior to saturation:',U.total_degree(),V.total_degree(),len(U.terms()),len(V.terms()),flush=True)
for f in (D,S.Poly(N1,x,d,e,modulus=19),S.Poly(N2,x,d,e,modulus=19),U,V):
 print('terms',len(f.terms()),flush=True)
 for z,p in f.terms():print(*(z if len(z)==3 else (z[0],0,0)),int(p)%19,flush=True)
