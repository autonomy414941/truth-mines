import sympy as S
from sympy import QQ,ZZ
from itertools import product
from time import monotonic
import sys
s,x=S.symbols('s x')
a,b,c=(1+s)**2,s**2*(1+s)**2,s**2
P=(a,b,c)
W0n=(a*b+a*c+b*c)**3
W0d=a+b+c
def B(h):return S.cancel((h*c)**3/(h+c))
def Part(h):return S.cancel(h**5*c**2/(h*h-c*c))
def Small(h):return [0,*[sign*r for r in (B(h),h**3*c**2,c**3*h**2) for sign in (-1,1)]]
tests = []
for i,A in enumerate(Small(a)):
 for j,Bv in enumerate(Small(b)):
  if i==j==0:continue
  tests.append((f'S{i}{j}', 'sum', A, Bv))
for i,h in enumerate((a,b),1):
 for j,A in enumerate([Part(h),S.cancel((c/h)**3*Part(h))],1):
  tests.append((f'P{i}{j}', 'single', A, None))
 tests.append((f'C{i}', 'corner', B(h), None))
def EW(v):
 A,B,C=v
 T=x*x*(1+x)**2
 D=S.expand((A+B)*T+C*(x*x-(1+x)**2))
 H=S.expand(A*B*x*(1+x)+B*C*(1+x)+A*C*x)
 E=S.Poly(x*D+A*(T-x*x)-(B+C)*(1+x)**2,x,s,domain=ZZ)
 return E,H**3,S.expand(D*x*(1+x))
def Expr(test,n,d):
 tag,kind,A,B=test
 if kind=='sum':
  u,v=S.fraction(S.cancel(A)); r,z=S.fraction(S.cancel(B))
  F=v*z
  e=(n*F-d*(u*z+r*v))**3-27*u*r*F**2*n*d*d
 elif kind=='single':
  u,v=S.fraction(S.cancel(A))
  e=n*v-d*u
 else:
  u,v=S.fraction(S.cancel(A))
  e=(n*v)**2-56*n*v*d*u+676*(d*u)**2
 return e
def getres(i,test):
 if i==0:
  return S.Poly(Expr(test,W0n,W0d),s,domain=ZZ)
 order=tuple(P[j] for j in ([1,0,2],[0,1,2],[0,2,1])[i-1])
 E,n,d=EW(order)
 q=S.Poly(Expr(test,n,d),x,s,domain=ZZ)
 r=E.resultant(q)
 assert r.gens==(s,)
 return r
def clean(r):
 r=r.primitive()[1]
 for root in (0,-1,1):
  q=S.Poly(s-root,s,domain=ZZ)
  while r.degree()>0 and not r.eval(root):r=r.exquo(q)
 return r
def check(i,test):
 start=monotonic()
 r=clean(getres(i,test))
 assert not r.is_zero,(i,test)
 rr=r.ground_roots()
 print(i,test[0],r.degree(),dict(rr),round(monotonic()-start,3),flush=True)
 return rr
if __name__=='__main__':
 for i in ([int(sys.argv[1])] if len(sys.argv)>1 else range(4)):
  for test in tests:
   if len(sys.argv)>2 and test[0]!=sys.argv[2]:continue
   check(i,test)
