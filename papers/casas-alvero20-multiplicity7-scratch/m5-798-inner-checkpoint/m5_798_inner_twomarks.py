from math import comb
from itertools import product
from fractions import Fraction
import sympy as S
a,b=S.symbols('a b');P=lambda x:S.Poly(x,b,a,domain=S.ZZ);ks=[8,9,10,11,15,16]
def valuation(c,k):
 c=int(c);v=0
 while c%k==0:c//=k;v+=1
 return v
def slopes(f):
 if f.is_zero:return ['zero']
 H=[]
 for (j,),c in reversed(f.terms()):
  p=(j,valuation(c,19))
  while len(H)>1 and Fraction(p[1]-H[-1][1],p[0]-H[-1][0])<=Fraction(H[-1][1]-H[-2][1],H[-1][0]-H[-2][0]):H.pop()
  H.append(p)
 return [-Fraction(y[1]-x[1],y[0]-x[0]) for x,y in zip(H,H[1:])]
def case(mark):
 W=dict(zip(ks,mark));A=[P(0)]*21;A[20]=P(1)
 for k in range(18,1,-1):
  if k>=7 and k not in W:continue
  x=P(1+W.get(k,0));r=P(1)
  for j in range(k+1,21):r*=x;A[k]-=comb(j,k)*A[j]*r
 H=P(19)+sum((j-1)*A[j] for j in range(2,19))
 def E(x):return sum(sum(comb(j,i)*A[j] for j in range(i,21))*P(x**(i-7)) for i in range(7,21))
 Ea=E(a)
 if not any(x is b for x in mark):
  K=S.gcd(S.Poly(H.as_expr(),a,domain=S.ZZ),S.Poly(Ea.as_expr(),a,domain=S.ZZ))
 else:
  D=(E(a)-E(b)).exquo(P(a-b));H0=H.as_expr();E0=Ea.as_expr();D0=D.as_expr()
  R=S.Poly(S.resultant(E0,H0,b),a,domain=S.ZZ)
  T=S.Poly(S.resultant(E0,D0,b),a,domain=S.ZZ)
  K=S.gcd(R,T)
 print([str(x) for x in mark],K.degree(),slopes(K),flush=True)
for d,e,u,r in product((a,b),repeat=4):
 if e is not r:case([a,0,d,e,u,r])
for c,d,e,u,r in product((0,b),repeat=5):case([a,c,d,e,u,r])
