import sympy as S
d,e,x=S.symbols('d e x');F=S.GF(19)
q2=-2*(4+3*e+14*d**2+10*d*e)
q3=17*d**2+4*d*e;q4=10*e
K=-(q2+q3+q4+15)
D=lambda x,n:sum(x**j for j in range(n))
# Q(X)=X^2(X-1)E(X); handle d=1 and e=1 separately.
E=lambda x: K*D(x,10)+q3+q4*D(x,2)+15*D(x,3)
P=S.Poly(E(d),e,domain=F.poly_ring(d));Q=S.Poly(E(e),e,domain=F.poly_ring(d))
R=S.Poly(P.resultant(Q),d,modulus=19)
print('projection',R.degree(),[(g.degree(),m) for g,m in S.factor_list(R)[1]])
for v,y in ((d,e),(e,d)):
 T=S.Poly(E(y).subs(v,1),y,modulus=19)
 print('unit',v,[(g.degree(),m) for g,m in S.factor_list(T)[1]])
for v,y in ((d,e),(e,d)):
 T=S.Poly(E(y).subs(v,1),y,modulus=19)
 for g,m in S.factor_list(T)[1]:print('unitfactor',int(v==d),g.degree(),*(int(g.nth(j))%19 for j in range(1+g.degree())))
for g,m in S.factor_list(R)[1]:print('factor',g.degree(),*(int(g.nth(j))%19 for j in range(1+g.degree())))
for p in (E(d),E(e)):
 T=S.Poly(p,e,d,modulus=19);print('terms',len(T.terms()))
 for (a,b),c in T.terms():print(a,b,int(c)%19)
