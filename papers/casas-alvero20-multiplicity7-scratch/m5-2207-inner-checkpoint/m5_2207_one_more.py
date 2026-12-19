import sympy as S
from math import comb
x,y=S.symbols('x y')
for j in range(1,5):
 V=[1]+[y if i==j else 0 for i in range(1,5)]
 q=[0]*5+[15]
 for i in range(4,0,-1):
  for k in range(i+1,6):q[i]-=comb(7+k,7+i)*q[k]*V[i]**(k-i)
 K=S.expand(sum((comb(7+k,7)-1)*q[k] for k in range(1,6)))
 q[0]=-K-sum(q[1:])
 Q=K*x**12+sum(q[k]*x**k for k in range(6));yEq=S.Poly(Q.subs(x,y),y,modulus=19)
 roots=S.factor_list(yEq)[1]
 print(j,'projection',[(p.degree(),m) for p,m in roots],'zeroK',S.factor_list(S.gcd(yEq,S.Poly(K,y,modulus=19))), 'q0zero', S.factor_list(S.gcd(yEq,S.Poly(q[0],y,modulus=19))),flush=True)
 for p,m in roots:
  print('FACTOR',j,p.degree(),*(int(p.nth(k))%19 for k in range(1+p.degree())))
