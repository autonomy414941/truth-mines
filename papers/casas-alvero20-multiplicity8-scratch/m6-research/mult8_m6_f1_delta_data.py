import sympy as S
from pathlib import Path
from math import comb
import sys
t,e,c,z=S.symbols('t e c z')
k=int(sys.argv[1]);g=1+k*(e-1) if k else 1
u,v=(e,g) if k else (1,e)
q=[0,0,0,z,11*e+4*e*e,5,1]
q[2]=S.Poly(-sum(comb(8+j,10)*q[j]*c**(j-2) for j in range(3,7)),e,c,z,modulus=19).as_expr()
L=sum(t**j for j in range(11));N=sum(q[j]*sum(t**i for i in range(j)) for j in range(2,7))
def dd(P):
 return S.Poly(P-P.subs(t,u),t,e,c,z,modulus=19).exquo(S.Poly(t-u,t,e,c,z,modulus=19)).as_expr().subs(t,v)
D=S.Poly(dd(L),e,modulus=19)
H=S.Poly(dd(N),z);A,B=H.nth(1),H.nth(0)
J=S.Poly(L.subs(t,c)-L.subs(t,u),e,c,modulus=19)
W=N.subs(t,u)-N.subs(t,c)
def subst(P):
 U=S.Poly(P,z);assert U.degree()<=1
 return A*U.nth(0)-B*U.nth(1)
Lnum=subst(W)
q=[0,0,*[J.as_expr()*subst(x) for x in q[2:]]]
q[1]=-J.as_expr()*subst(N.subs(t,u))-Lnum*L.subs(t,u)
q[0]=-Lnum-sum(q)
Q=Lnum*t**11+sum(x*t**i for i,x in enumerate(q))
O=[Q]+[sum(comb(8+i,j)*q[i]*t**(8+i-j) for i in range(j-8,7)) for j in (8,9,11)]+[q[1],q[3],A,J.as_expr(),c,c-1,c-e,c-g]
O=[S.Poly(x,t,c,e,modulus=19) for x in O]
factors=D.factor_list()[1];print(len(factors))
for f,m in factors:
 print(f.degree(),*[int(f.nth(j))%19 for j in range(f.degree()+1)])
 for p in O:
  B={}
  for (i,j,k),d in p.terms():
   B[i,j]=B.get((i,j),0)+d*e**k
  B={ij:S.Poly(x,e,modulus=19)%f for ij,x in B.items()}
  T=[(i,j,list(int(poly.nth(h))%19 for h in range(f.degree()))) for (i,j),poly in B.items() if not poly.is_zero]
  print(len(T))
  for i,j,x in T:print(i,j,*x)
