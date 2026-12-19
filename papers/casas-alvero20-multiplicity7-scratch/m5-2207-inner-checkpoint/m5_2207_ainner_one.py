import sympy as S
from math import comb
x,b,c,y=S.symbols('x b c y')
for n in (2,3):
 v=[1,b,c];q=[0]*n+[1]
 for i in range(n-1,-1,-1):q[i]=-sum(comb(7+k,7+i)*q[k]*v[i]**(k-i) for k in range(i+1,n+1))
 E=sum(q[i]*x**i for i in range(n+1));g=S.groebner([E.subs(x,1),b*E.subs(x,b)]+([c*E.subs(x,c)] if n==3 else []),b,c,modulus=19)
 assert list(g)==[1],g
 print(n,'unit ideal')
E=lambda x:13*x**8+15*x+10
P=lambda x:x*E(x)
g=S.gcd(S.Poly(P(x),x,modulus=19),S.Poly(P(7+13*x),x,modulus=19))
assert g==S.Poly(x-1,x,modulus=19) and S.diff(E(x),x).subs(x,1)%19
print('e-only unique, simple shared residue u=r=e=1',g)
