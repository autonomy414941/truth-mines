# Integer interval check for equal heavy primaries; see equal-heavy-light-addendum.md.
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
def dot(u,v):return sum(x*y for x,y in zip(u,v))
def splitting(z, ps):
 # q_j displacements due to the separated singleton alone.
 f=[]
 for v in ps:
  w=[x-u for x,u in zip(z,v)];r2=dot2(w)
  f.extend(x/(r2*r2.sqrt()) for x in w)
 V=[x for v in ps for x in v]
 tr=[sum(f[d::2])/3 for d in range(2)]*3
 di=[x*dot(V,f)/3 for x in V]
 rot=[-x if i%2==0 else x for i,x in enumerate([w for x,y in ps for w in (y,x)])]
 ro=[x*dot(rot,f)/3 for x in rot]
 L=I(3).sqrt()/3; h=L+F(3,2)
 U=[-(t+d/3+2*(g-t-d-r)/3)/L for g,t,d,r in zip(f,tr,di,ro)]
 shifts=[U[i:i+2] for i in (0,2,4)]
 z2=dot2(z);w=1/(z2*z2.sqrt())
 bx=[sum(u[d]-3*v[d]*dot(v,u) for v,u in zip(ps,shifts)) for d in range(2)]
 p=[-(b+w*x)/h for b,x in zip(bx,z)]
 D=3*w*(z[0].sq()-z[1].sq())/z2
 T=3*w*z[0]*z[1]/z2
 for v,u in zip(ps,shifts):
  x,y=v; a,b=[j-k for j,k in zip(p,u)]
  # d H at s=-v in direction p-u
  D+=-6*(x*a-y*b)+15*(x.sq()-y.sq())*(x*a+y*b)
  T+=-3*(y*a+x*b)+15*x*y*(x*a+y*b)
 return D,T
def dot2(v):return sum(x.sq() for x in v)

def verify(m,kind):
 if kind=='tri':
  rt=I(3).sqrt(); ps=[(I(1),I(0)),(I(F(-1,2)),rt/2),(I(F(-1,2)),-rt/2)]; L=rt/3
 else:ps,L=shape(m,kind)
 assert Q//2<=L.a<=L.b<20*Q
 total=sum(m);assert total.b<=3*Q and min(a.a for a in m)>=Q//5+1
 cx=sum(a*x for a,(x,y) in zip(m,ps))/total;cy=sum(a*y for a,(x,y) in zip(m,ps))/total
 # All pair distances exceed 1/4, all sites in [0,1]^2.
 for i,(x,y) in enumerate(ps):
  for u,v in ps[:i]: assert ((x-u).sq()+(y-v).sq()).a>(Q//16)
 stack=[(I(-4,4),I(-4,4),0)]; counts=[0,0,0,0];depth=0
 if kind=='tri':
  box=[I(F(-1,128),F(1,128))]*2
  cs=[[a-u for a,u in zip(box,v)] for v in ps]
  rs=[dot2(t) for t in cs]; ww=[1/(r*r.sqrt()) for r in rs]
  hh=L-sum(ww); ui=[3*w/r for w,r in zip(ww,rs)]
  mat=[hh+sum(u*c[d].sq() for u,c in zip(ui,cs)) for d in range(2)]
  cross=sum(u*x*y for u,(x,y) in zip(ui,cs))
  assert mat[0].a>0 and (mat[0]*mat[1]-cross.sq()).a>0
 while stack:
  x,y,d=stack.pop();depth=max(depth,d)
  if kind=='tri' and all(max(abs(p.a),abs(p.b))<=Q//128 for p in (x,y)):counts[3]+=1;continue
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
    if kind=='collinear' or (dot2((x,y)).a>0 and any(not u.zero() for u in splitting((x,y),ps))):
     counts[2]+=1;continue
  if d>=60:raise AssertionError((kind,x.mid()/Q,y.mid()/Q,d))
  if d%2==0:
   stack.extend([(raw(x.a,x.mid()),y,d+1),(raw(x.mid(),x.b),y,d+1)])
  else:
   stack.extend([(x,raw(y.a,y.mid()),d+1),(x,raw(y.mid(),y.b),d+1)])

 if (counts,depth)!={'tri':([8,1750,188,4],22),'collinear':([12,468,40,0],20)}[kind]:raise RuntimeError("unexpected certificate leaf counts")
 print(kind,counts,depth)
verify([I(1)]*3,'tri'); verify([I(1)]*3,'collinear')
