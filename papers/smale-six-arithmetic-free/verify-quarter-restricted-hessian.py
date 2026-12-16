# Exhaustive dyadic interval certificate; see quarter-restricted-hessian-addendum.md.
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
  assert s.a>=0
  return raw(isqrt(s.a*Q),isqrt(s.b*Q)+1)
 def zero(s):return s.a<=0<=s.b
 def mid(s):return (s.a+s.b)//2
def cv(t):return t if isinstance(t,I) else I(t)
def raw(a,b):return I(a,b,True)
def shape(m,kind):
 if kind=='tri':return [(I(0),I(0)),(I(1),I(0)),(I(F(1,2)),I(3).sqrt()/2)],sum(m)
 a,b,c=m
 def terms(t):
  A=b/(t*t)+c; C=-a-b/((1-t)*(1-t)); B=-a/(t*t)+c/((1-t)*(1-t))
  return B-A+t*(A-C)
 lo,hi=F(1,4),F(3,4)
 assert terms(lo).b<0<terms(hi).a
 for side in ('lo','hi'):
  l,h=lo,hi
  for _ in range(48):
   t=(l+h)/2;p=terms(t)
   if (p.b<0 if side=='lo' else p.a<=0):l=t
   else:h=t
  if side=='lo': floor=l
  else: ceil=h
 lo,hi=floor,ceil
 assert terms(lo).b<0<terms(hi).a
 t=I(lo,hi);lam=a+c+b/t.sq()+b/(1-t).sq()
 return [(I(0),I(0)),(t,I(0)),(I(1),I(0))],lam
def verify(m,kind):
 ps,L=shape(m,kind); assert Q<=L.a<=L.b<20*Q
 total=sum(m);assert total.b<=3*Q and min(a.a for a in m)>=Q//5+1
 cx=sum(a*x for a,(x,y) in zip(m,ps))/total;cy=sum(a*y for a,(x,y) in zip(m,ps))/total
 # All pair distances exceed 1/4, all sites in [0,1]^2.
 for i,(x,y) in enumerate(ps):
  for u,v in ps[:i]: assert ((x-u).sq()+(y-v).sq()).a>(Q//16)
 stack=[(I(-4,4),I(-4,4),0)]; counts=[0,0,0];depth=0
 while stack:
  x,y,d=stack.pop();depth=max(depth,d)
  offsets=[(x-u,y-v) for u,v in ps];ds=[a.sq()+b.sq() for a,b in offsets]
  if any(t.b< Q//4096 for t in ds):counts[0]+=1;continue
  if all(t.a>0 for t in ds):
   W=[a/(t*t.sqrt()) for a,t in zip(m,ds)]
   fx=L*(x-cx)-sum(w*a for w,(a,b) in zip(W,offsets));fy=L*(y-cy)-sum(w*b for w,(a,b) in zip(W,offsets))
   if not fx.zero() or not fy.zero(): counts[1]+=1;continue
   h=L-sum(W); U=[3*w/t for w,t in zip(W,ds)]
   xx=h+sum(u*a.sq() for u,(a,b) in zip(U,offsets))
   yy=h+sum(u*b.sq() for u,(a,b) in zip(U,offsets))
   xy=sum(u*a*b for u,(a,b) in zip(U,offsets))
   if not (xx*yy-xy.sq()).zero() and (not xy.zero() or not (xx-yy).zero()):
    counts[2]+=1;continue
  if d>=60:raise AssertionError((kind,x.mid()/Q,y.mid()/Q,d))
  if d%2==0:
   stack.extend([(raw(x.a,x.mid()),y,d+1),(raw(x.mid(),x.b),y,d+1)])
  else:
   stack.extend([(x,raw(y.a,y.mid()),d+1),(x,raw(y.mid(),y.b),d+1)])

 print(kind,counts,depth)
for w in (F(0),F(1,500)):
 print('primary mass half-width',w)
 a=I(1-w,1+w); c=I(F(1,4)-w,F(1,4)+w)
 for m,kind in [((a,a,c),'tri'),((a,c,a),'midlight'),((c,a,a),'endlight')]:verify(m,kind)
