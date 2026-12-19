import sympy as S
from math import comb
for n in range(1,4):
 X=S.symbols(f'x:{n}');t=S.symbols('t');g=[0]*n+[1]
 for j in reversed(range(n)):
  g[j]=-sum(comb(9+i,9+j)*g[i]*X[j]**(i-j) for i in range(j+1,n+1))
 Q=sum(g[j]*t**j for j in range(n+1))
 for j in range(n):
  sub=dict.fromkeys(X[:j],0);sub[X[j]]=1
  E=[(x*Q.subs(t,x)).subs(sub) for x in X]
  V=X[j+1:]
  print(n,j,list(S.groebner(E,*V,modulus=19)) if V else [int(v)%19 for v in E],flush=True)
