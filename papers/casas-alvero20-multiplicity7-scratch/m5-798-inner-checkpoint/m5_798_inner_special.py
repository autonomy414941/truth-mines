import sympy as S
b,x=S.symbols('b x')
for d in [0,2]:
 q2=-9-4*d*d+8*d
 q1=3*b**4+7*b**3+(d*d-2*d)*b*b+10*q2*b
 p=-3*x**5-2*x**4+(8*d*d+3*d)*x**3+q2*x*x
 K=pow((1-2**12)%19,-1,19)*(q1+p.subs(x,2)-p.subs(x,1))
 q0=-K-p.subs(x,1)-q1
 Qb=K*b**12+p.subs(x,b)+q1*b+q0
 g=S.gcd(S.Poly(b*Qb,b,modulus=19),S.Poly(K,b,modulus=19))
 for f,n in S.factor_list(g)[1]:
  print(d,f.degree(),*(int(f.nth(i))%19 for i in range(f.degree()+1)))
