import sympy as S
x,z=S.symbols('x z')
P=lambda z:S.Poly(z,x,modulus=19)
for name,b,c,w in [('b=c=0',0,0,1),('b=1,c=0',1,0,-6),('b=0,c=1',0,1,-9),('b=c=1',1,1,-2)]:
 u=10*c;v=90*b*c-45*b*b
 g=P(x**3-u*x*x+v*x-w)
 assert b==0 or g.eval(b)==0
 assert c==0 or g.eval(c)==0
 print(name,g.as_expr(),S.factor_list(g), 'repeated', S.gcd(g,g.diff()).degree())
m=S.Poly(13*z*z+5*z+10,z,modulus=19).monic()
print('distinct index polynomial',m.as_expr(),m.is_irreducible)
third=10-z-1
for test in (third,third-1,third-z):
 print(test, S.Poly(test,z,modulus=19).rem(m).as_expr())
