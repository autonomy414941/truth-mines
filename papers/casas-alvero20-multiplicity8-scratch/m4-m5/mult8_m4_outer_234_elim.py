from pathlib import Path
import sympy as S
from math import comb
b,c,d,t=S.symbols('b c d t')
a,b0,e,f,R0=S.sympify(Path('mult8-m4-outer-linear-data').read_text())
R=S.Poly(R0,b,c,modulus=19)
A=[1,b,c,d];q=[0]*4+[1]
for i in reversed(range(4)):
 q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,5)),b,c,d,modulus=19).as_expr()
Q=S.Poly(-sum(q)*t**11+sum(z*t**i for i,z in enumerate(q)),t,b,c,d,modulus=19)
for u in [1,b,c]:
 Q=Q.div(S.Poly(t-u,t,b,c,d,modulus=19))[0]
J=S.Poly(Q.as_expr().subs(t,d),d,b,c,modulus=19);m=J.degree(d);A0=S.Poly(a,b,c,modulus=19);B0=S.Poly(-b0,b,c,modulus=19)
ap=[S.Poly(1,b,c,modulus=19)];bp=ap[:]
for i in range(m):ap.append(ap[-1]*A0);bp.append(bp[-1]*B0)
D=S.Poly(0,b,c,modulus=19)
for j in range(m+1):
 L=S.Poly.from_dict({(x,y):v for (k,x,y),v in J.terms() if k==j},(b,c),modulus=19)
 D+=L*ap[m-j]*bp[j]
print('degrees',R.degree(b),R.degree(c),D.degree(b),D.degree(c),len(D.terms()),flush=True)
for z in (S.Poly(b,b,c,modulus=19),S.Poly(c,b,c,modulus=19),S.Poly(b-1,b,c,modulus=19),S.Poly(c-1,b,c,modulus=19),S.Poly(b-c,b,c,modulus=19)):
 while D.rem(z).is_zero:D=D.exquo(z)
print('after simple boundaries',D.degree(b),D.degree(c),len(D.terms()),flush=True)
# Evaluate at b and eliminate c.
out=[R.degree(c),R.degree(b),D.degree(c),D.degree(b)]
for P in [R,D]:
 for i in range(P.degree(c)+1):
  for j in range(P.degree(b)+1):out.append(int(P.coeff_monomial(b**j*c**i))%19)
Path('mult8-m4-outer-234.in').write_text(' '.join(map(str,out))+'\n')
