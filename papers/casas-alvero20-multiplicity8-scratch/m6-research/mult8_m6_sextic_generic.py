from pathlib import Path
from math import comb
import sympy as S
b,c,e,d,t,z=S.symbols('b c e d t z')
q=[0]*3+[z,11*e+4*e*e,5,1];A=[0,b,c,0,0,0]
for i in (2,1):q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,7)),b,c,e,z,modulus=19).as_expr()
q[0]=-sum(q);Q=S.Poly(sum(v*t**i for i,v in enumerate(q)),t,b,c,e,z,modulus=19)
P=Q.exquo(S.Poly(t-1,t,b,c,e,z,modulus=19)).as_expr()
def step(P,a):
 G=S.Poly(P.subs(t,a),z)
 H=S.Poly(P-P.subs(t,a),t,b,c,e,d,z,modulus=19).exquo(S.Poly(t-a,t,b,c,e,d,z,modulus=19))
 return G.nth(1),G.nth(0),H.as_expr()
A,B,P=step(P,e)
a0,b0,P=step(P,b);a1,b1,P=step(P,c);a2,b2,P=step(P,d)
S0=[A*b0-B*a0,A*b1-B*a1,A*(d**3-3*d*d+4*q[4]*d)-13*B,A*b2-B*a2]
S1=[]
for P in S0:
 G=S.Poly(P,b,c,e,d,modulus=19)
 for g in [b,c,d,e]+[x-y for i,x in enumerate((1,b,c,d,e)) for y in (1,b,c,d,e)[i+1:]]+[A]:
  F=S.Poly(g,b,c,e,d,modulus=19)
  if G.is_zero or F.is_zero:continue
  while G.rem(F).is_zero:G=G.exquo(F)
 S1.append(G)
 print(G.total_degree(),len(G.terms()),flush=True)
Path('mult8-m6-sextic-generic.in').write_text('\n'.join(str(G.as_expr()).replace('**','^') for G in S1)+'\n')
