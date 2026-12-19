import sympy as S
x,b,c=S.symbols('x b c')
R=S.GF(19).poly_ring(c)
C=x-1-8*(x**12-1)
with open('m5-798-crit-split-r-special.in','w') as f:
 for d in (0,1):
  q2=-5*c**3-4*c*c+(8*d-4*d*d)*c
  q1=3*b**4+7*b**3+(d*d-2*d)*b*b+10*q2*b
  p=-3*x**5-2*x**4+(8*d*d+3*d)*x**3+q2*x*x
  T=p-p.subs(x,1)-8*S.diff(p,x).subs(x,1)*(x**12-1)
  Q=T+C*q1
  A=S.Poly(b*Q.subs(x,b),b,domain=R);B=S.Poly(c*Q.subs(x,c),b,domain=R)
  Z=S.Poly(A.resultant(B),c,modulus=19);print(d,Z.degree(),[(q.degree(),m) for q,m in S.factor_list(Z)[1]])
  for F,m in S.factor_list(Z)[1]:print(d,F.degree(),*(int(F.nth(i))%19 for i in range(F.degree()+1)),file=f)
print(S.factor(C,modulus=19))
