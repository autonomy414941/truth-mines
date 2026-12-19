import sympy as S
from math import comb
from itertools import product
t=S.symbols('t');e=15;g=(1+13*(e-1))%19;f=1
for c in [5,17]:
 for z in range(19):
  q=[0,0,0,z,(11*e+4*e*e)%19,5,1]
  q[2]=-sum(comb(8+j,10)*q[j]*c**(j-2) for j in range(3,7))%19
  for L,u in product(range(1,19),range(19)):
   q[1]=u;q[0]=(-L-sum(q[1:]))%19
   if any((L*x**11+sum(q[j]*x**j for j in range(7)))%19 for x in [e,g,c]):continue
   Q=S.Poly(L*t**11+sum(q[j]*t**j for j in range(7)),t,modulus=19)
   def p(k):return S.gcd(Q,S.Poly(sum(comb(8+j,k)*q[j]*t**(8+j-k) for j in range(k-8,7)),t,modulus=19))
   print(e,g,c,z,L,q,[p(i).as_expr() for i in [8,9,11]],Q.factor_list()[1],flush=True)

from pivot_lift_hasse_dd import HasseDDRing
mask=447;ks=[8,9,10,11,12,13,15,16]
for L,A in [(1,[12,12,5,12,15,1,12,1]),(13,[12,15,17,17,15,1,12,1])]:
 U=list(dict.fromkeys(A));R=HasseDDRing(5,L*13%19,(0,1),precision=20);R.hasse_mark=0;R.pairs=[]
 w=dict(zip(ks,[U.index(x) for x in A]));print(L,A,R.reject(mask,w,[1]*len(U),[(x,) for x in U],[6]+[11]*len(U)+[10],8,8))

