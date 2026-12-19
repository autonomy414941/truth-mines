import sympy as S
b,d,t=S.symbols('b d t');c=-11*b-7*d
for s,A,B in [(657,17*b+9*d,5),(1297,17*b+18*c+d,4)]:
 Q=(8*A+44*B)*t**11+B*t*t+A*t-9*A-45*B
 J=S.groebner([y*Q.subs(t,y) for y in (b,c,d)],b,d,modulus=19)
 print(s,[g.total_degree() for g in J.polys],list(J) if len(J.polys)<9 else '',flush=True)
