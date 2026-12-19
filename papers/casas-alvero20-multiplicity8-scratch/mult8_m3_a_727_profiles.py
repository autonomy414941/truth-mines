import sympy as S
x,z=S.symbols('x z')
for b,c in [(0,0),(13,0),(1,0),(16,16),(14,14),(1,13),(1,4),(0,1),(15,1),(1,1),(1,18)]:
 q2=-11*c;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165;l=-(1+q2+q1+q0)
 Q=lambda x:x*(l*x**11+x**3+q2*x*x+q1*x+q0)
 rows=(S.Poly(Q(x),x,z,modulus=19),S.Poly(Q(2*c+8*x+10*z),x,z,modulus=19))
 # Over ZZ before reduction: only 144-degree resultant with constants <20.
 out=S.resultant(*(p.as_expr() for p in rows),x)
 g=S.gcd(S.Poly(Q(z),z,modulus=19),S.Poly(out,z,modulus=19))
 print(b,c,[(f.as_expr(),m) for f,m in g.factor_list()[1]],flush=True)
 for f,m in g.factor_list()[1]:
  if f.degree()==1:
   t=-f.nth(0)%19
   P=S.gcd(S.Poly(Q(x),x,modulus=19),S.Poly(Q(2*c+8*x+10*t),x,modulus=19))
   print('  ',t,[(u.as_expr(),e) for u,e in P.factor_list()[1]],flush=True)
