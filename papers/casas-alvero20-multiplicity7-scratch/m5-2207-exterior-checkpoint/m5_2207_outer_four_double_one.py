import sympy as S
b,c=S.symbols('b c');F=S.GF(19)
q2=6*c**3+c**2-c
D=lambda x,n:sum(x**j for j in range(n))
A=lambda x:7*D(x,12)+1
B=lambda x:16*D(x,12)+D(x,2)
C=lambda x:250*D(x,12)+2*D(x,3)+10*D(x,4)+15*D(x,5)
q1=4*b**4+3*b**3+5*b**2+10*q2*b
Q=lambda t:A(t)*q1+B(t)*q2+C(t)
P=S.Poly((b-1)*Q(b),b,domain=F.poly_ring(c));Q2=S.Poly((c-1)*Q(c),b,domain=F.poly_ring(c))
# Do not include c=1 in a two-variable fiber with a vanishing c equation.
R=S.Poly(P.resultant(S.Poly(Q(c),b,domain=F.poly_ring(c))),c,modulus=19)
print('projection',R.degree(),[(g.degree(),m) for g,m in S.factor_list(R)[1]])
print('c1',[(g.degree(),m) for g,m in S.factor_list(S.Poly(((b-1)*Q(b)).subs(c,1),b,modulus=19))[1]])
for a in (R.as_expr(),((b-1)*Q(b)).subs(c,1)):
 y=c if a==R.as_expr() else b
 for g,m in S.factor_list(S.Poly(a,y,modulus=19))[1]:print('factor',int(y==c),g.degree(),*(int(g.nth(i))%19 for i in range(g.degree()+1)))
