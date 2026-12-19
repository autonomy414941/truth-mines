from math import comb
from fractions import Fraction
import sympy as S
a,b=S.symbols('a b')
p=lambda z:S.Poly(z,b,a,domain=S.ZZ)
def val(c):
 c=int(c);v=0
 while c%19==0:c//=19;v+=1
 return v
def slopes(f):
 if f.is_zero:return 'identically zero'
 L=[]
 for (j,),c in reversed(f.terms()):
  z=(j,val(c))
  while len(L)>1 and Fraction(z[1]-L[-1][1],z[0]-L[-1][0])<=Fraction(L[-1][1]-L[-2][1],L[-1][0]-L[-2][0]):L.pop()
  L.append(z)
 return [(-Fraction(y[1]-x[1],y[0]-x[0]),y[0]-x[0]) for x,y in zip(L,L[1:])]
for M in [3106,3114]:
 ks=[k for k in range(7,19) if M>>(k-7)&1];A=[p(0) for j in range(21)];A[20]=p(1)
 for k in range(18,1,-1):
  if k>=7 and k not in ks:continue
  r=p(1 if k<7 else 1+(b if k==17 else a));x=p(1)
  for j in range(k+1,21):
   x=x*r;A[k]-=comb(j,k)*A[j]*x
 H=p(19)+sum((j-1)*A[j] for j in range(2,19));C=[sum(comb(j,i)*A[j] for j in range(i,21)) for i in range(7,21)]
 def E(x):return sum(c*p(x**i) for i,c in enumerate(C))
 Ea,Eb=E(a),E(b)
 print(M,'degrees',[(q.degree(a),q.degree(b)) for q in (H,Ea,Eb)],flush=True)
 for label,h,q,z in [('only b',H.as_expr().subs(a,0),Eb.as_expr().subs(a,0),b),('only a',H.as_expr().subs(b,0),Ea.as_expr().subs(b,0),a),('alias',H.as_expr().subs(b,a),Ea.as_expr().subs(b,a),a)]:
  G=S.gcd(S.Poly(h,z),S.Poly(q,z))
  print(label,G.degree(),slopes(G),flush=True)
 d=(Ea-Eb).exquo(p(a-b))
 R1=S.Poly(S.resultant(Ea.as_expr(),H.as_expr(),b),a,domain=S.ZZ)
 print('H resultant',R1.degree(),slopes(R1),flush=True)
 R2=S.Poly(S.resultant(Ea.as_expr(),d.as_expr(),b),a,domain=S.ZZ)
 G=S.gcd(R1,R2)
 print('joint',G.degree(),slopes(G),flush=True)
 print('factors',[(p.degree(),k) for p,k in G.factor_list()[1]],flush=True)

