#!/usr/bin/env python3
"""Exact signs of the comparable-modulus mixed vertex limits."""
from fractions import Fraction as F
from itertools import product
class A:
 def __init__(self,a=0):self.v={0:F(a)} if a else {}
 @classmethod
 def atom(cls,k):
  x=cls();x.v={k:F(1)};return x
 @classmethod
 def f(cls,a):return a if isinstance(a,cls) else cls(a)
 def __add__(a,b):
  b=A.f(b);x=A();d=a.v.copy()
  for k,v in b.v.items():d[k]=d.get(k,0)+v
  x.v={k:v for k,v in d.items() if v};return x
 __radd__=__add__
 def __neg__(a):
  x=A();x.v={k:-v for k,v in a.v.items()};return x
 def __sub__(a,b):return a+-A.f(b)
 def __rsub__(a,b):return A.f(b)+-a
 def __mul__(a,b):
  b=A.f(b);x=A();d={}
  for i,u in a.v.items():
   for j,v in b.v.items():
    k=i^j;h=i&j
    d[k]=d.get(k,0)+u*v*(2 if h&1 else 1)*(3 if h&2 else 1)*(-1 if h&4 else 1)
  x.v={k:v for k,v in d.items() if v};return x
 __rmul__=__mul__
 def inv(a):
  u=a;v=A(1)
  for bit in (1,2,4):
   c=A();c.v={k:(-x if k&bit else x) for k,x in u.v.items()}
   u=u*c;v=v*c
  assert set(u.v)<={0} and u.v.get(0)
  return v*(1/u.v[0])
 def __truediv__(a,b):return a*A.f(b).inv()
 def __rtruediv__(a,b):return A.f(b)*a.inv()
 def __pow__(a,n):
  if n<0:return a.inv()**(-n)
  u=A(1)
  for _ in range(n):u=u*a
  return u
 def re(a):
  x=A();x.v={k:v for k,v in a.v.items() if k<4};return x
 def im(a):
  x=A();x.v={k-4:v for k,v in a.v.items() if k>=4};return x
 def range(a):
  assert all(k<4 for k in a.v)
  br=[(F(1),F(1)),(F("1.41421356237309504"),F("1.41421356237309506")),
      (F("1.73205080756887728"),F("1.73205080756887730")),
      (F("2.44948974278317809"),F("2.44948974278317811"))]
  for k,n in [(1,2),(2,3),(3,6)]:
   assert br[k][0]**2<n<br[k][1]**2
  return (sum(v*br[k][v<0] for k,v in a.v.items()),sum(v*br[k][v>0] for k,v in a.v.items()))
r2,r3,I=(A.atom(k) for k in [1,2,4])
cases=0
bound=100
for tau,s,r,w,sA,g,sg in product((1,-1),repeat=7):
 for d,ds in [(2-r3,(r2*r3-r2)/2),(A(1),A(1)),(2+r3,(r2*r3+r2)/2)]:
  T=sg*ds*(1+g*I)/r2;T2=g*I*d
  assert not (T*T-T2).v
  if (I*s*(1+T2)**3+tau*r*(1-T2)**3).v:continue
  c1=2*T.re()/3
  xi=tau*(T.im()+(1/T2).im()/2)/3
  lam=-tau*r*T*(1-T2)/(2*(1+T2)**2)+tau*w*(1/T2-c1)/8
  Bp=T2-2*c1+1/T2
  HH=2*I*s*T*(3+T2)/(1-T2)**3-2*tau*r*T*(3-T2)/(1+T2)**3
  P=2*HH*xi*(-sA*(2*lam-Bp)/4+4*lam)/((I+tau)**2*(1-1/T**3)**2)
  lo,hi=P.im().range()
  cases+=1
  assert lo>F(1,50) or hi<-F(1,50)
  bound=min(bound,abs(lo),abs(hi))
assert cases==192
print(cases,'cases: lower bound on |imaginary part|',float(bound))
