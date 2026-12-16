from fractions import Fraction as F
import re,sys
from pathlib import Path
class I:
 def __init__(self,a,b=None):
  self.a,self.b=(a.a,a.b) if isinstance(a,I) else (F(a),F(a if b is None else b))
 def __add__(z,y):
  y=I(y);return I(z.a+y.a,z.b+y.b)
 __radd__=__add__
 def __neg__(z):return I(-z.b,-z.a)
 def __sub__(z,y):return z+-I(y)
 def __rsub__(z,y):return I(y)+-z
 def __mul__(z,y):
  y=I(y);w=[a*b for a in (z.a,z.b) for b in (y.a,y.b)]
  return I(min(w),max(w))
 __rmul__=__mul__
 def __truediv__(z,y):
  y=I(y);assert y.a*y.b>0,y;return z*I(1/y.b,1/y.a)
 def __rtruediv__(z,y):return I(y)/z
 def __pow__(z,n):
  if n==0:return I(1)
  if n==1:return z
  if n%2:return z*(z**(n-1))
  a,b=z.a*z.a,z.b*z.b
  return I(min(a,b) if z.a*z.b>=0 else 0,max(a,b))**(n//2)
 def includes_zero(z):return z.a<=0<=z.b
 def __repr__(z):return str((float(z.a),float(z.b)))
def xroot(A,B,C):
  def e(x):
   return (A+B)*x**5+(3*A+2*B)*x**4+(3*A+B)*x**3-(B+3*C)*x*x-(2*B+3*C)*x-(B+C)
  lo,hi=F(0),F(100)
  assert e(lo).b<0 and e(hi).a>0
  for k in range(35):
   u=lo+(hi-lo)/3;v=hi-(hi-lo)/3
   ll,uu=e(u),e(v)
   if ll.b<0:lo=u
   elif ll.a>0:hi=u;continue
   if uu.a>0:hi=v
   elif uu.b<0:lo=v
  return I(lo,hi)
def test(s,i,k):
  a,b,c=I(1),s*s,s*s/(1+s)**2
  if i:
    A,B,C=((b,a,c),(a,b,c),(a,c,b))[i-1]
    x=xroot(A,B,C); D=A+B+C/(1+x)**2-C/x**2
    W=(A*B+B*C/x+A*C/(1+x))**3/D
  else:W=(a*b+a*c+b*c)**3/(a+b+c)
  if k[0]=='S':
    v=(I(0),-(b*c)**3/(b+c),(b*c)**3/(b+c),-b**3*c*c,b**3*c*c,-c**3*b*b,c**3*b*b)[int(k[-1])]
    u=c*c
    return (W-u-v)**3-27*u*v*W
  if k=='P11': return W-c*c/(1-c*c)
  if k=='C1':
    V=W/((a*c)**3/(a+c));return V*V-56*V+676
  raise ValueError(k)
for f in sorted(Path('.').glob('algebraic-cert-?.log')):
 for l in f.read_text().splitlines():
  i,k,data=l.split(' ',2);i=int(i)
  obj=re.sub(r'(-?\d+)/(\d+)',r'F(\1,\2)',data.split(' secs ')[0])
  for deg,_,h,Is in eval(obj,{'__builtins__':{},'F':F}):
   for (a,b),_ in Is:
    R=test(I(a,b),i,k)
    print(i,k,deg,h,(a,b),'unresolved' if R.includes_zero() else 'excluded',R)
