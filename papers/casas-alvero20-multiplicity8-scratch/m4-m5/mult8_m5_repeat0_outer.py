from pathlib import Path
from math import comb
from itertools import product
import sympy as S
b,c,z,t,u=S.symbols('b c z t u')
def poly(B,C,norm=1):
 V=tuple(sorted({B,C}-{0,1},key=str))
 q=[0]*3+[z,0,1];A=[0,B,C,0,0]
 for i in (2,1):q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,6)),*V,z,modulus=19).as_expr()
 l=-sum(q)
 Q=S.Poly(l*t**11+sum(v*t**i for i,v in enumerate(q)),t,*V,z,modulus=19)
 H=S.Poly(sum(comb(8+i,8)*v for i,v in enumerate(q)) if norm==1 else q[1],*V,z,modulus=19)
 P=Q.exquo(S.Poly(t-1,t,*V,z,modulus=19)).as_expr()
 return q,l,P,H
q,l,P,H=poly(b,c)
A,B=S.Poly(H.as_expr(),z).all_coeffs();E,F=S.Poly(P.subs(t,b),z).all_coeffs()
G0=S.Poly(P-P.subs(t,b),t,b,c,z,modulus=19).exquo(S.Poly(t-b,t,b,c,z,modulus=19)).as_expr()
G,J=S.Poly(G0.subs(t,c),z).all_coeffs()
R=S.Poly(A*F-B*E,b,c,modulus=19);N=S.Poly(A*J-B*G,b,c,modulus=19)
print('degrees',R.degree(b),R.degree(c),N.degree(b),N.degree(c),flush=True)
out=[R.degree(c),R.degree(b),N.degree(c),N.degree(b)]
for P in [R,N]:
 for i in range(P.degree(c)+1):
  for j in range(P.degree(b)+1):out.append(int(P.coeff_monomial(b**j*c**i))%19)
Path('mult8-m5-repeat0-outer.in').write_text(' '.join(map(str,out))+'\n')
Path('mult8-m5-repeat0-outer-data').write_text(str([A,B,E,F,G,J]))
for b0,c0 in product(range(3),repeat=2):
 q,l,P,H=poly(*[(0,1,u)[i] for i in (b0,c0)])
 A,B=S.Poly(H.as_expr(),z).all_coeffs()
 if max(b0,c0)<2:print(b0,c0,A,B,flush=True);continue
 E,F=S.Poly(P.subs(t,u),z).all_coeffs()
 R=S.Poly(A*F-B*E,u,modulus=19)
 print(b0,c0,[(f.degree(),m) for f,m in R.factor_list()[1]],flush=True)
 Path(f'mult8-m5-repeat0-outer-special{b0}{c0}.txt').write_text(str([A,B,E,F,R.as_expr()]))
q,l,P,H=poly(1,c,norm=0)
A,B=S.Poly(H.as_expr(),z).all_coeffs();E,F=S.Poly(P.subs(t,c),z).all_coeffs()
R=S.Poly(A*F-B*E,c,modulus=19)
print('inner b=1',[(f.degree(),m) for f,m in R.factor_list()[1]],flush=True)
Path('mult8-m5-repeat0-inner-data').write_text(str([A,B,E,F,R.as_expr()]))
