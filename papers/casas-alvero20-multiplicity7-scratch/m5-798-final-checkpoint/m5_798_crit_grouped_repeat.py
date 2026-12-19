import sympy as S
x,e,b,j=S.symbols('x e b j');GF=S.GF(19)
C=x-1-8*(x**12-1)
Ce=C.subs(x,e)
for z,n in [(e,0),(e+j*(1-e),1)]:
 red=lambda q:S.Poly(S.rem(q,j*j-3,j),x,e,j,modulus=19).as_expr()
 q2=-5*z**3-4*z*z*e-4*z+8*z*e
 p=-3*x**5-2*e*x**4+(8+3*e)*x**3+q2*x*x
 T=red(p-p.subs(x,1)-8*S.diff(p,x).subs(x,1)*(x**12-1))
 E=T.subs(x,e)
 if n:
  Z=red(Ce*T.subs(x,z)-C.subs(x,z)*E)
  norm=S.Poly(red(Z*Z.subs(j,-j)),e,modulus=19)
  print('nonzero eta norm',[(u.degree(),m) for u,m in S.factor_list(norm)[1]],flush=True)
  print('c=0 condition',S.factor(3*(1-e)**2-e**2,modulus=19),flush=True)
  for u,m in S.factor_list(norm*S.Poly(3*(1-e)**2-e**2,e,modulus=19))[1]:
   with open("m5-798-crit-grouped-repeat.in","a") as w:print(1,u.degree(),*(int(u.nth(k))%19 for k in range(u.degree()+1)),file=w)
  continue
 q1=3*b**4+7*b**3*e+(1-2*e)*b**2+10*q2*b
 f=S.Poly(Ce*q1+E,b,domain=GF.poly_ring(e))
 g=S.Poly(b*(Ce*T.subs(x,b)-C.subs(x,b)*E),b,domain=GF.poly_ring(e))
 R=S.Poly(f.resultant(g),e,modulus=19)
 print('eta 0',R.degree(),[(u.degree(),m) for u,m in S.factor_list(R)[1]],flush=True)
 print('eta 0 denominator exception',S.factor(S.gcd(S.Poly(Ce,e,modulus=19),S.Poly(E,e,modulus=19)).as_expr(),modulus=19),flush=True)
 for u,m in S.factor_list(R)[1]:
  with open('m5-798-crit-grouped-repeat.in','a') as w:print(0,u.degree(),*(int(u.nth(k))%19 for k in range(u.degree()+1)),file=w)
 q2=-5;q1=3*b**4+7*b**3-b*b+7*b
 p=-3*x**5-2*x**4+11*x**3+q2*x*x+q1*x
 Q=p-p.subs(x,1)-8*S.diff(p,x).subs(x,1)*(x**12-1)
 for u,m in S.factor_list(S.Poly(b*Q.subs(x,b),b,modulus=19))[1]:
  with open('m5-798-crit-grouped-repeat-special.in','a') as w:print(u.degree(),*(int(u.nth(k))%19 for k in range(u.degree()+1)),file=w)
