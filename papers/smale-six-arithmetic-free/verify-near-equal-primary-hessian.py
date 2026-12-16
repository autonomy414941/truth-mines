# Exact dyadic certificate for an explicit near-equal primary mass box.
from math import isqrt
from fractions import Fraction as F
Q=1<<64
class I:
 def __init__(s,a,b=None,raw=False):
  if raw:s.a,s.b=a,b;return
  a,b=F(a),F(a if b is None else b)
  s.a=a.numerator*Q//a.denominator;s.b=-(-b.numerator*Q//b.denominator)
 def __add__(s,t):
  t=cv(t);return raw(s.a+t.a,s.b+t.b)
 __radd__=__add__
 def __neg__(s):return raw(-s.b,-s.a)
 def __sub__(s,t):return s+-cv(t)
 def __rsub__(s,t):return cv(t)+-s
 def __mul__(s,t):
  t=cv(t);p=[x*y for x in (s.a,s.b) for y in (t.a,t.b)]
  return raw(min(p)//Q,-(-max(p)//Q))
 __rmul__=__mul__
 def inv(s):
  if s.zero():raise ZeroDivisionError
  return raw(Q*Q//s.b,-(-Q*Q//s.a))
 def __truediv__(s,t):return s*cv(t).inv()
 def __rtruediv__(s,t):return cv(t)*s.inv()
 def sq(s):
  a=s.a*s.a;b=s.b*s.b
  return raw((0 if s.zero() else min(a,b))//Q,-(-max(a,b)//Q))
 def sqrt(s):
  if s.a<0:raise RuntimeError('negative interval radicand')
  return raw(isqrt(s.a*Q),isqrt(s.b*Q)+1)
 def zero(s):return s.a<=0<=s.b
 def mid(s):return (s.a+s.b)//2
def cv(t):return t if isinstance(t,I) else I(t)
def raw(a,b):return I(a,b,True)
def collinear_shape(m):
 a,b,c=m
 def terms(t):
  A=b/(t*t)+c; C=-a-b/((1-t)*(1-t)); B=-a/(t*t)+c/((1-t)*(1-t))
  return B-A+t*(A-C)
 lo,hi=F(1,4),F(3,4)
 if not terms(lo).b<0<terms(hi).a:raise RuntimeError('Euler bracket sign failure').a
 for side in ('lo','hi'):
  l,h=lo,hi
  for _ in range(48):
   t=(l+h)/2;p=terms(t)
   if (p.b<0 if side=='lo' else p.a<=0):l=t
   else:h=t
  if side=='lo': floor=l
  else: ceil=h
 lo,hi=floor,ceil
 if not terms(lo).b<0<terms(hi).a:raise RuntimeError('Euler bracket sign failure').a
 t=I(lo,hi);lam=a+c+b/t.sq()+b/(1-t).sq()
 return [(I(0),I(0)),(t,I(0)),(I(1),I(0))],lam

def dot(u,v):return sum(x*y for x,y in zip(u,v))
def sqnorm(v):return sum(x.sq() for x in v)
def need(b):
 if not b:raise RuntimeError("interval check failed")
def absbound(a):return max(abs(a.a),abs(a.b))
RT=I(3).sqrt()
PS=[(I(1),I(0)),(I(F(-1,2)),RT/2),(I(F(-1,2)),-RT/2)]
L=RT/3
W=F(1,128)
D=F(1,28)
MB=[1+2*dot(v,[I(-W,W)]*2)/3 for v in PS]
def jet(x,m,ps,ell):
 ds=[(x[0]-v[0],x[1]-v[1]) for v in ps]
 r2=[sqnorm(t) for t in ds]
 w=[1/(q*q.sqrt()) for q in r2]
 h=ell-sum(a*b for a,b in zip(m,w))
 u=[3*a*b/q for a,b,q in zip(m,w,r2)]
 xx=h+sum(s*p.sq() for s,(p,q) in zip(u,ds))
 yy=h+sum(s*q.sq() for s,(p,q) in zip(u,ds))
 xy=sum(s*p*q for s,(p,q) in zip(u,ds))
 return xx,yy,xy,ds,r2,w,u
def scalar_chart():
 # D_H = H_xx-H_yy, C_H=-2H_xy, so derivative at V=0 is a negative scalar.
 # Strict row diagonal dominance of -Jac persists throughout the box.
 N=32
 bound=4*W
 need(bound<D)
 minmargin=100*Q
 for i in range(N):
  for j in range(N):
   x=[I(-D+2*D*k/N,-D+2*D*(k+1)/N) for k in (i,j)]
   xx,yy,xy,*_=jet(x,MB,PS,L)
   need((xx-1).a>0 and ((xx-1)*(yy-1)-xy.sq()).a>0)
 for i in range(N):
  for j in range(N):
   E=2*W
   x=[I(-E+2*E*k/N,-E+2*E*(k+1)/N) for k in (i,j)]
   xx,yy,xy,ds,r2,w,u=jet(x,MB,PS,L)
   det=xx*yy-xy.sq()
   cols=[]
   for j0 in range(2):
    dm=[2*v[j0]/3 for v in PS]
    f=[-(L/3 if k==j0 else I(0))-sum(a*b*d[k] for a,b,d in zip(dm,w,ds)) for k in range(2)]
    dx=[(-yy*f[0]+xy*f[1])/det,(xy*f[0]-xx*f[1])/det]
    C1=sum(3*b/z*(a*(p.sq()-q.sq())+m*(2*(p*dx[0]-q*dx[1])-5*(p.sq()-q.sq())*dot((p,q),dx)/z))
           for a,m,b,z,(p,q) in zip(dm,MB,w,r2,ds))
    C2=-sum(6*b/z*(a*p*q+m*(p*dx[1]+q*dx[0]-5*p*q*dot((p,q),dx)/z))
           for a,m,b,z,(p,q) in zip(dm,MB,w,r2,ds))
    cols.append((C1,C2))
   margins=[-cols[0][0].b-absbound(cols[1][0]),-cols[1][1].b-absbound(cols[0][1])]
   need(min(margins)>0)
   minmargin=min(minmargin,*margins)
 need(minmargin>Q)
 print("central diagonal-dominance margin > 1")
def verify(kind):
 if kind=='tri':
  ps,ell=PS,L
  m=MB;cx=I(-W,W)/3;cy=I(-W,W)/3
 else:
  m=[I(1-W,1+W)]*3
  ps,ell=collinear_shape(m)
  cx=sum(a*x for a,(x,y) in zip(m,ps))/3;cy=I(0)
 need(ell.a>=Q//2 and ell.b<20*Q)
 need(sum(m).b<4*Q and min(a.a for a in m)>Q//5)
 for i,v in enumerate(ps):
  for z in ps[:i]:need(sqnorm([x-y for x,y in zip(v,z)]).a>Q//16)
 stack=[(I(-4,4),I(-4,4),0)]
 counts=[0,0,0,0]
 depth=0
 while stack:
  x,y,d=stack.pop();depth=max(depth,d)
  if kind=='tri' and max(absbound(x),absbound(y))<=D*Q:
   counts[3]+=1;continue
  ds=[(x-u,y-v) for u,v in ps];r2=[sqnorm(z) for z in ds]
  if any(t.b<Q//4096 for t in r2):
   counts[0]+=1;continue
  if all(t.a>0 for t in r2):
   xx,yy,xy,ds,r2,w,u=jet((x,y),m,ps,ell)
   fx=ell*(x-cx)-sum(a*b*p for a,b,(p,q) in zip(m,w,ds))
   fy=ell*(y-cy)-sum(a*b*q for a,b,(p,q) in zip(m,w,ds))
   if not fx.zero() or not fy.zero():
    counts[1]+=1;continue
   if not (xx*yy-xy.sq()).zero() and (not xy.zero() or not (xx-yy).zero()):
    counts[2]+=1;continue
  if d>=60:raise RuntimeError((kind,x.mid(),y.mid(),d))
  if d%2==0:stack.extend([(raw(x.a,x.mid()),y,d+1),(raw(x.mid(),x.b),y,d+1)])
  else:stack.extend([(x,raw(y.a,y.mid()),d+1),(x,raw(y.mid(),y.b),d+1)])
 expected={'tri':([8,1048,182,4],20),'collinear':([12,500,40,0],20)}[kind]
 need((counts,depth)==expected)
 print(kind,counts,depth)
scalar_chart()
verify("tri")
verify("collinear")
