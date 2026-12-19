from pathlib import Path
from math import comb
from itertools import product
import sympy as S
u,z,t=S.symbols('u z t');p=19
for B,C in product(range(3),repeat=2):
 b,c=[(0,1,u)[j] for j in [B,C]]
 q=[0]*3+[z,6,1];A=[0,b,c,0,1]
 for i in (2,1):q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,6)),u,z,modulus=p).as_expr()
 l=-7*sum(j*q[j] for j in range(1,6));q[0]=-l-sum(q)
 Q=S.Poly(l*t**11+sum(v*t**i for i,v in enumerate(q)),t,u,z,modulus=p)
 P=Q.exquo(S.Poly((t-1)**2,t,u,z,modulus=p)).as_expr()
 J=Q.rem(S.Poly(t*t-2*t+10*z,t,u,z,modulus=p));a0,b0=S.Poly(J.as_expr(),t).all_coeffs()
 W=S.Poly(z*(b0*b0+2*a0*b0+10*z*a0*a0),z,u,modulus=p)
 if B<2 and C<2:
  N=S.Poly(W.as_expr(),z,modulus=p)
  print(B,C,[(f.degree(),k) for f,k in N.factor_list()[1]],flush=True)
  Path(f'mult8-m5-repeat1-special{B}{C}.txt').write_text(str([0,0,N.as_expr(),W.as_expr()]))
  continue
 A0,B0=S.Poly(P.subs(t,u),z).all_coeffs()
 M=W.degree(z);a=S.Poly(A0,u,modulus=p);d=S.Poly(-B0,u,modulus=p)
 P1=[S.Poly(1,u,modulus=p)];P2=P1[:]
 for j in range(M):P1.append(P1[-1]*a);P2.append(P2[-1]*d)
 N=S.Poly(0,u,modulus=p)
 for j in range(M+1):
  x=S.Poly.from_dict({(i,):v for (m,i),v in W.terms() if m==j},u,modulus=p)
  N+=x*P1[M-j]*P2[j]
 print(B,C,[(f.degree(),k) for f,k in N.factor_list()[1]],flush=True)
 Path(f'mult8-m5-repeat1-special{B}{C}.txt').write_text(str([A0,B0,N.as_expr(),W.as_expr()]))
