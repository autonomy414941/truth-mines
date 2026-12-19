import sympy as S
b,c=S.symbols('b c')
q2=-5*c**3-4*c**2+4*c
K0=235+16*q2
D=lambda x,n:sum(x**j for j in range(n))
A=lambda x:7*D(x,12)+1
C=lambda x:K0*D(x,12)+q2*D(x,2)+11*D(x,3)-2*D(x,4)+16*D(x,5)
q1b=3*b**4+7*b**3-b**2+10*b*q2
for mode,H in [('grouped',q2+5),('repeat',A(1)*q1b+C(1))]:
 p=S.Poly(H.subs(b,1),c,modulus=19)
 q=S.Poly((A(c)*q1b+C(c)).subs(b,1),c,modulus=19)
 print('BONE',mode,S.factor_list(S.gcd(p,q)),p.eval(1)%19)
QQ=S.Poly((A(b)*q1b+C(b)).subs(c,1),b,modulus=19)*(S.Poly(b-1,b,modulus=19))
for g,n in S.factor_list(QQ)[1]:
 def ff(p):
  h=S.Poly(p,b,modulus=19).rem(g);return [int(h.nth(i))%19 for i in range(g.degree())]
 if not any(ff(b)):continue
 q1=q1b.subs(c,1);K=K0.subs(c,1)+7*q1;q0=-K-q1+5-11+2-16
 if not any(ff(K)):continue
 print('CASE',g.degree(),int(not any(ff(q0))),*(int(g.nth(i))%19 for i in range(g.degree()+1)),*ff(b),*ff(1),*ff(1),*ff(1),*ff(1),*ff(K),*ff(q0))
