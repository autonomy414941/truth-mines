import sympy as s
b,c,d,x=s.symbols('b c d x')
q3=-11*d;q2=15*c*d+2*c*c;q1=-9*q2*b+d*b*b+6*b**3
for j,f in enumerate((b,c,d)):
 D={v:0 for v in (b,c,d)[:j]};D[f]=1
 Z=(b,c,d)[j+1:]
 r3=q3.subs(D);r2=q2.subs(D);r1=q1.subs(D);L=-1-r3-r2
 R=L*x**10+x*x+r3*x+r2
 E=[r1]+[y*R.subs(x,y) for y in Z]
 if Z:
  G=s.groebner(E,*Z,modulus=19,order='lex')
  print(j,list(G),flush=True)
 else:print(j,E,flush=True)
