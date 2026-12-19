import sympy as S
b,c,x=S.symbols('b c x');field=S.GF(19)
q2=-5*c**3-4*c
q1=3*b**4+b*b+10*q2*b
p=-3*x**5+8*x**3+q2*x*x+q1*x
Q=p-p.subs(x,1)*x**12
F=S.Poly(b*Q.subs(x,b),b,domain=field.poly_ring(c));G=S.Poly(c*Q.subs(x,c),b,domain=field.poly_ring(c))
r=S.Poly(F.resultant(G),c,modulus=19)
print('resultant',r.degree(),[(q.degree(),n) for q,n in S.factor_list(r)[1]])
with open('m5-798-crit-zero-e0.in','w') as w:
 for q,n in S.factor_list(r)[1]:print(q.degree(),*(int(q.nth(i))%19 for i in range(q.degree()+1)),file=w)
for C,D in [(0,1),(1,0),(1,1)]:
 q2=-5*C**3-4*C*D*D;q1=3*b**4+b*b*D*D+10*q2*b
 p=-3*x**5+8*D*D*x**3+q2*x*x+q1*x
 bb=S.Poly(b*(p.subs(x,b)-p.subs(x,1)*b**12),b,modulus=19)
 print('special',C,D,[(q.degree(),n) for q,n in S.factor_list(bb)[1]],flush=True)
 with open('m5-798-crit-zero-e0-special.in','a') as w:
  for q,n in S.factor_list(bb)[1]:print(C,D,q.degree(),*(int(q.nth(i))%19 for i in range(q.degree()+1)),file=w)
