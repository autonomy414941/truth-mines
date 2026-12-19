from pathlib import Path
from math import comb
import sympy as S
e,c,z,t=S.symbols('e c z t')
for k in [6,13]:
 g=1+k*(e-1)
 q=[0,0,0,z,11*e+4*e*e,5,1]
 q[2]=S.Poly(-sum(comb(8+j,10)*q[j]*c**(j-2) for j in range(3,7)),e,c,z,modulus=19).as_expr()
 l=-sum(q)
 Q=S.Poly(l*t**11+sum(v*t**j for j,v in enumerate(q)),t,e,c,z,modulus=19)
 P=Q.exquo(S.Poly(t*t*(t-1),t,e,c,z,modulus=19)).as_expr()
 def step(P,a):
  Q=S.Poly(P-P.subs(t,a),t,e,c,z,modulus=19).exquo(S.Poly(t-a,t,e,c,z,modulus=19))
  return S.Poly(P.subs(t,a),z).all_coeffs(),Q.as_expr()
 (A,B),P=step(P,e);(D,F),P=step(P,g);(H,J),P=step(P,c)
 R=S.Poly(A*F-B*D,e,c,modulus=19);N=S.Poly(A*J-B*H,e,c,modulus=19)
 print(k,R.degree(e),R.degree(c),N.degree(e),N.degree(c),flush=True)
 data=[R.degree(c),R.degree(e),N.degree(c),N.degree(e)]
 for T in [R,N]:
  for i in range(T.degree(c)+1):
   for j in range(T.degree(e)+1):data.append(int(T.coeff_monomial(c**i*e**j))%19)
 Path(f'mult8-m6-f1-a0-{k}.in').write_text(' '.join(map(str,data))+'\n')
 Path(f'mult8-m6-f1-a0-{k}-data').write_text(str([A,B,D,F,H,J]))
