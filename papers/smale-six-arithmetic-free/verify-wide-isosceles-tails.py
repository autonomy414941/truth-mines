# Wider isosceles mass range, dyadic force and rotated Hessian certificates.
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

from sys import argv
def need(b):
 if not b:raise RuntimeError("proof invariant failed")
def dot2(d):return sum(v.sq() for v in d)
def den(x):return 1/(2+x)
def mass(lo,hi):
 return I(den(hi),den(lo)),I(lo*den(lo),hi*den(hi))
def result_for(lo,hi,shape):
 a,c=mass(lo,hi)
 c0=a
 if shape=='tri':
  root=I(3).sqrt()
  ps=[(I(1),I(0)),(I(F(-1,2)),root/2),(I(F(-1,2)),-root/2)]
  m=[c,c0,c0]; L=root/9
 else:
  m=[c0,c,c0] if shape=='mid' else [c,c0,c0]
  u,v,w=m
  def E(t):
   A=v/(t*t)+w; C=-u-v/((1-t)*(1-t))
   B=-u/(t*t)+w/((1-t)*(1-t))
   return B-A+t*(A-C)
  floor,ceil=t_floor,1-t_floor
  if not E(floor).b<0<E(ceil).a:return None
  for side in (0,1):
   l,h=floor,ceil
   for _ in range(25):
    t=(l+h)/2;y=E(t)
    if (y.b<0 if side==0 else y.a<=0):l=t
    else:h=t
   if side==0:floor=l
   else:ceil=h
  need(E(floor).b<0<E(ceil).a)
  t=I(floor,ceil)
  ps=[(I(0),I(0)),(t,I(0)),(I(1),I(0))]
  L=u+w+v/t.sq()+v/(1-t).sq()
 need(L.a>Q//6 and L.b<32*Q and min(x.a for x in m)>Q//(1<<20))
 sep=min(F(dot2((x-u,y-v)).sqrt().a,Q) for i,(x,y) in enumerate(ps) for u,v in ps[:i])
 mm=min(F(a.a,Q) for a in m)
 rr=F(1,64)
 while rr>=sep or mm/(rr*rr)<=128+1/(sep-rr)**2:rr/=2
 C=[sum(a*v[j] for a,v in zip(m,ps)) for j in range(2)]
 stack=[(I(-4,4),I(0,4),0)]
 leaf=[0,0,0]; maxd=0
 while stack:
  x,y,d=stack.pop();maxd=max(d,maxd)
  ds=[(x-u,y-v) for u,v in ps];r2=[dot2(z) for z in ds]
  if any(t.b<Q*rr*rr for t in r2):leaf[0]+=1;continue
  if all(t.a>Q//(1<<40) for t in r2):
   w=[a/(t*t.sqrt()) for a,t in zip(m,r2)]
   fx=L*(x-C[0])-sum(u*a for u,(a,b) in zip(w,ds))
   fy=L*(y-C[1])-sum(u*b for u,(a,b) in zip(w,ds))
   if not fx.zero() or not fy.zero():leaf[1]+=1;continue
   # Dominant-centered force and, at a root, the rotated Hessian.
   j0=1 if shape=='mid' else 0
   dx,dy=ds[j0]
   rn=dot2((dx,dy))
   if rn.a>Q//(1<<30):
    sh=[(ps[j0][0]-sx,ps[j0][1]-sy) for sx,sy in ps]
    ta=[dx*v-dy*u for u,v in sh]
    ra=[dx*u+dy*v for u,v in sh]
    if not sum((L*mi-ww)*s for mi,ww,s in zip(m,w,ta)).zero():
     leaf[1]+=1;continue
    hh=sum((ww-L*mi)*s for mi,ww,s in zip(m,w,ra))/rn
    nr=[rn+v for v in ra]
    uu=[3*wi/(rni*rn) for wi,rni in zip(w,r2)]
    RR=hh+sum(ui*v.sq() for ui,v in zip(uu,nr))
    TT=hh+sum(ui*v.sq() for ui,v in zip(uu,ta))
    RT=sum(ui*p*q for ui,p,q in zip(uu,nr,ta))
    if not (RR*TT-RT.sq()).zero() and (not (RR-TT).zero() or not RT.zero()):
     leaf[2]+=1;continue
   h=L-sum(w);u=[3*s/t for s,t in zip(w,r2)]
   xx=h+sum(s*a.sq() for s,(a,b) in zip(u,ds))
   yy=h+sum(s*b.sq() for s,(a,b) in zip(u,ds))
   xy=sum(s*a*b for s,(a,b) in zip(u,ds))
   if not (xx*yy-xy.sq()).zero() and (not xy.zero() or not (xx-yy).zero()):
    leaf[2]+=1;continue
  if d>=depth:return None
  if d%2==0:stack.extend([(raw(x.a,x.mid()),y,d+1),(raw(x.mid(),x.b),y,d+1)])
  else:stack.extend([(x,raw(y.a,y.mid()),d+1),(x,raw(y.mid(),y.b),d+1)])
 return leaf,maxd

bands=[
 (F(1,65536),F(1,4096),128,40,F(1,1<<30),1),
 (F(1,4096),F(1,1024),128,40,F(1,1<<30),1),
 (F(1,1024),F(1,128),64,36,F(1,1<<22),3),
 (F(1,128),F(1,32),64,36,F(1,1<<22),10),
 (F(64),F(256),64,36,F(1,64),24),
 (F(256),F(1024),64,36,F(1,64),34),
 (F(1024),F(4096),64,36,F(1,64),61),
 (F(4096),F(16384),128,40,F(1,64),94),
 (F(16384),F(65536),128,40,F(1,64),208),
 (F(65536),F(262144),1024,52,F(1),384),
]
indices=range(len(bands)) if len(argv)==1 else [int(argv[1])]
for i in indices:
 lo0,hi0,dd,depth,resolution,expected=bands[i];t_floor=F(1,dd)
 st=[(lo0,hi0)];n=0
 while st:
  lo,hi=st.pop()
  # The middle-primary Euler shape is covered analytically.
  if all(result_for(lo,hi,shape) is not None for shape in ('tri','end')):n+=1
  elif hi-lo<resolution:raise RuntimeError((lo,hi))
  else:
   k=(lo+hi)/2;st.extend([(lo,k),(k,hi)])
 need(n==expected)
 print(lo0,hi0,n,flush=True)
