from math import comb
from fractions import Fraction
import sympy as S
a,b=S.symbols('a b')
p=lambda z:S.Poly(z,b,a,domain=S.ZZ)
def v(c):
 c=int(c);q=0
 while c%19==0:c//=19;q+=1
 return q
def slopes(f):
 if f.is_zero:return ['zero-polynomial']
 hull=[]
 for (j,),c in reversed(f.terms()):
  pt=(j,v(c))
  while len(hull)>1 and Fraction(pt[1]-hull[-1][1],pt[0]-hull[-1][0])<=Fraction(hull[-1][1]-hull[-2][1],hull[-1][0]-hull[-2][0]):hull.pop()
  hull.append(pt)
 return [(-Fraction(t[1]-s[1],t[0]-s[0]),t[0]-s[0]) for s,t in zip(hull,hull[1:])]
for M in (798,):
 for mood in ('interval',):
  ks=[k for k in range(7,19) if M>>(k-7)&1]
  B=[p(0) for j in range(21)];B[20]=p(1)
  for k in range(18,1,-1):
   if k>=7 and k not in ks:continue
   x=p(1 if k<7 else 1+a if k==8 or (mood=='boundary' and k!=15) else 1+b);r=p(1)
   for j in range(k+1,21):
    r*=x
    B[k]-=comb(j,k)*B[j]*r
  H=p(19)+sum((j-1)*B[j] for j in range(2,19))
  C=[sum(comb(j,i)*B[j] for j in range(i,21)) for i in range(7,21)]
  def E(x):return sum(c*p(x**i) for i,c in enumerate(C))
  Ea,Eb=E(a),E(b);Diff=(Ea-Eb).exquo(p(a-b))
  print(M,mood,'degrees',[(q.degree(a),q.degree(b)) for q in (H,Ea,Eb,Diff)],flush=True)
  for nm,key,w in [('center-b',b,a),('center-a',a,b),('alias',b,a)]:
   x=0 if nm.startswith('center') else w
   Z=Eb if nm=='center-a' else Ea
   K=S.gcd(S.Poly(H.as_expr().subs(key,x),w,domain=S.ZZ),S.Poly(Z.as_expr().subs(key,x),w,domain=S.ZZ))
   print(nm,K.degree(),slopes(K),flush=True)
  A=S.Poly(S.resultant(Ea.as_expr(),H.as_expr(),b),a,domain=S.ZZ)
  B=S.Poly(S.resultant(Ea.as_expr(),Diff.as_expr(),b),a,domain=S.ZZ)
  K=S.gcd(A,B)
  print('joint',K.degree(),slopes(K),flush=True)
  assert not K.is_zero
