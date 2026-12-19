import sympy as S
t,k,c,h=S.symbols('t k c h')
for a,z in ((1,c),(0,1)):
 U=[-6*a+7*z,a,6*a+14*z,z]
 Q=k*t**11+5*t*t+7*U[0]*t+h
 p=S.Poly(Q.subs(t,1),h)
 H=-p.nth(0)
 Q=Q.subs(h,H)
 eq=[x*Q.subs(t,x) for x in U]
 J=S.groebner(eq,k,c,modulus=19) if a else S.groebner(eq,k,modulus=19)
 print(a,[p.total_degree() for p in J.polys],list(J),flush=True)
 if a:
  for g,n in S.Poly(J.polys[-1].as_expr(),c,modulus=19).factor_list()[1]:
   print(g.as_expr(),n,flush=True)
