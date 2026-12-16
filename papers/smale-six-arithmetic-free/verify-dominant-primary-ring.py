from sympy import Poly, QQ, Rational as R, cancel, expand, fraction, sqrt, symbols
from fractions import Fraction as F
t=symbols('t')
rt=sqrt(3)
s=2*t/(1+t*t); c=(1-t*t)/(1+t*t)
def need(test):
 if not test:raise RuntimeError('angular root isolation failed')
def polynomials(sep,sgn):
 a,b=(rt/2,R(1,2)) if sep=='tri' else (0,1)
 S=a*s-b*c; C=a*c+b*s
 field=2*s*c-c/(4*s*s)+2*S*C-sgn*C/(4*S*S)
 N,D=fraction(cancel(field,extension=rt))
 return Poly(N,t,extension=rt),Poly(D,t,extension=rt),S
# Exact sign at interval via dyadic/rational interval Horner.
from math import isqrt
DD=1<<100
e=isqrt(3*DD*DD)
class I:
 def __init__(self,a,b=None):self.a=F(a);self.b=F(a if b is None else b)
 def __add__(self,x):
  if not isinstance(x,I): x=I(x)
  return I(self.a+x.a,self.b+x.b)
 __radd__=__add__
 def __mul__(self,x):
  if not isinstance(x,I):x=I(x)
  bits=[self.a*x.a,self.a*x.b,self.b*x.a,self.b*x.b]
  return I(min(bits),max(bits))
 __rmul__=__mul__
 def zero(self):return self.a<=0<=self.b
RR=I(F(e,DD),F(e+1,DD))
def locate(P,x):
 out=I(0)
 for b in P.all_coeffs():
  b=expand(b)
  out=out*x+F(b.coeff(rt,0))+F(b.coeff(rt,1))*RR
 return out
for sep in ('tri','mid'):
 for sgn in (-1,1):
  n,d,sg=polynomials(sep,sgn)
  sn=Poly(fraction(cancel(sg,extension=rt))[0],t,extension=rt)
  con=Poly(n.as_expr().subs(rt,-rt),t,extension=rt)
  rational=Poly(expand(n.as_expr()*con.as_expr()),t,domain=QQ)
  # Remove exact direction of a source; it is excluded from the separated ring.
  if sep=='tri':need(expand(n.as_expr().subs(t,2+rt))!=0)
  drop=Poly(t*(t*t+1)*((t-1) if sep=='mid' else (t*t-4*t+1)),t,domain=QQ)
  sf=rational.sqf_part()
  sf=sf.exquo(sf.gcd(drop))
  hits=[]
  for ((lo,hi),_) in sf.intervals(eps=R(1,10**13)):
   if hi<=0:continue
   x=I(lo,hi)
   v=locate(sn,x)*sgn
   if v.b<0:continue
   need(v.a>0)
   if not locate(n,x).zero():continue
   if sep=='tri':need(not locate(con,x).zero())
   need(not locate(d,x).zero() and not locate(n.diff(),x).zero())
   hits.append((lo,hi))
  need(len(hits)=={('tri',-1):1,('tri',1):3,('mid',-1):1,('mid',1):1}[sep,sgn])
  print(sep,sgn,len(hits),'simple angular roots')
