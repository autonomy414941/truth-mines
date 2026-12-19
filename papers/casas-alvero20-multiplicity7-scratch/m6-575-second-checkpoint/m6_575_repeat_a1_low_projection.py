import sympy as S
from math import comb
d,e,c,b,x=S.symbols('d e c b x');F=S.GF(19)
q=[0]*6+[-1];W=[1,b,c,d,e,1]
for i in range(5,0,-1):
 q[i]=-sum((comb(7+j,7+i)%19)*q[j]*W[i]**(j-i) for j in range(i+1,7))
K=-8*sum(j*q[j] for j in range(1,7))
R=sum((comb(7+j,7)-1)*q[j] for j in range(1,7))-K
# R=0 is H7(a=1)=0 using Q(1)=0. Linear in q1.
q1dummy=S.Symbol('A')
Rlinear= -sum(q[1:])+sum(comb(7+j,7)*q[j] for j in range(1,7))-K
assert S.expand(R-Rlinear)==0
q[0]=-K-sum(q)
Q=lambda z:K*z**12+sum(q[j]*z**j for j in range(7))
def pol(f,X,Z):return S.Poly(f,X,domain=F.poly_ring(*Z))
for g,v in [(d,e),(e,d)]:
 for val in (0,1):
  su={g:val}
  U=pol(R.subs(su),b,[c,v]);V=pol(Q(v).subs(su),b,[c,v]);Wc=pol(Q(c).subs(su),b,[c,v]);Wb=pol(Q(b).subs(su),b,[c,v])
  A=U.resultant(V);B=U.resultant(c*Wc);C=U.resultant(b*Wb)
  # All three pair conditions are necessary. Keep independent equations for reconstruction.
  A=S.Poly(A,c,domain=F.poly_ring(v));B=S.Poly(B,c,domain=F.poly_ring(v));C=S.Poly(C,c,domain=F.poly_ring(v))
  if A.is_zero:
   # Unit values of v are trivial and handled separately; identically zero elsewhere is flagged.
   print(g,val,'ZERO first fiber',flush=True);continue
  X=S.Poly(A.resultant(B),v,modulus=19);Y=S.Poly(A.resultant(C),v,modulus=19)
  Z=S.gcd(X,Y)
  if Z.is_zero:print(g,val,'zero projection',flush=True);continue
  while Z.degree()>0:
   G=S.gcd(Z,S.Poly(v*(v-1),v,modulus=19))
   if G.degree()==0:break
   Z=Z.exquo(G)
  print(g,val,'projection',Z.degree(),[(t.degree(),m) for t,m in S.factor_list(Z)[1]],flush=True)
