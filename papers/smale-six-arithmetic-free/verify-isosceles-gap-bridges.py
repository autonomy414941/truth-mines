# Certify all remaining isosceles-primary intervals with exact local charts.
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
def result_for(lo,hi,shape,tag):
 a,c=mass(lo,hi)
 c0=a
 if shape=='tri':
  root=I(3).sqrt()
  ps=[(I(0),root/2),(I(F(-1,2)),I(0)),(I(F(1,2)),I(0))]
  m=[c,a,a]; L=I(1)
 else:
  m=[c0,c,c0] if shape=='mid' else [c,c0,c0]
  u,v,w=m
  def E(t):
   A=v/(t*t)+w; C=-u-v/((1-t)*(1-t))
   B=-u/(t*t)+w/((1-t)*(1-t))
   return B-A+t*(A-C)
  floor,ceil=F(1,8),F(7,8)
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
 need(L.a>Q//6 and L.b<32*Q and min(x.a for x in m)>Q//256)
 for i,(x,y) in enumerate(ps):
  for u,v in ps[:i]:need(dot2((x-u,y-v)).a>Q//64)
 C=[sum(a*v[j] for a,v in zip(m,ps)) for j in range(2)]
 if shape=='tri':
  if not chart(tag,m,ps,L):return None
  stack=[(I(0,4),I(-4,4),0)]
 else:stack=[(I(-4,4),I(0,4),0)]
 leaf=[0,0,0,0]; maxd=0
 while stack:
  x,y,d=stack.pop();maxd=max(d,maxd)
  if shape=='tri' and x.b<=X[tag]*Q and y.a>=(Y[tag]-D[tag])*Q and y.b<=(Y[tag]+D[tag])*Q:
   leaf[3]+=1;continue
  ds=[(x-u,y-v) for u,v in ps];r2=[dot2(z) for z in ds]
  if any(t.b<Q//65536 for t in r2):leaf[0]+=1;continue
  if all(t.a>Q//(1<<40) for t in r2):
   w=[a/(t*t.sqrt()) for a,t in zip(m,r2)]
   fx=L*(x-C[0])-sum(u*a for u,(a,b) in zip(w,ds))
   fy=L*(y-C[1])-sum(u*b for u,(a,b) in zip(w,ds))
   if not fx.zero() or not fy.zero():leaf[1]+=1;continue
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


# tag: c interval / chart extent / chart center
Y={'pitch':F('0.49369872754254'),'fold':F('0.14028515835856'),
   'equal':F('0.28867513459481'),'s1':F('-0.39532084705856'),'s2':F('-0.20381536269670')}
X={'pitch':F(1,16),'fold':F(1,16),'equal':F(1,48),'s1':F(1,48),'s2':F(1,48)}
D={'pitch':F(1,64),'fold':F(1,20),'equal':F(1,48),'s1':F(1,48),'s2':F(1,48)}
ranges={'pitch':(F(53,200),F(3,10)), 'equal':(F(99,100),F(101,100)),
        'fold':(F(73,50),F(37,25)), 's1':(F(353,100),F(181,50)), 's2':(F(11),F(56,5))}
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def chart(tag,m,ps,L):
 N=48 if tag=='pitch' else 24
 DD=F(1,20) if tag=='pitch' else D[tag]
 if tag=='pitch':need(DD-D[tag]>X[tag]/2)
 # Reflection permits x>=0, the derivative inequalities have the same reflected signs.
 for i in range(N):
  x=I(X[tag]*i/N,X[tag]*(i+1)/N)
  for j in range(N):
   y=I(Y[tag]-DD+2*DD*j/N,Y[tag]-DD+2*DD*(j+1)/N)
   ds=[(x-u,y-v) for u,v in ps];r2=[dot2(z) for z in ds]
   w=[a/(t*t.sqrt()) for a,t in zip(m,r2)]
   h=L-sum(w);U=[3*v/u for v,u in zip(w,r2)]
   xx=h+sum(s*a.sq() for s,(a,b) in zip(U,ds))
   yy=h+sum(s*b.sq() for s,(a,b) in zip(U,ds))
   xy=sum(s*a*b for s,(a,b) in zip(U,ds))
   if tag=='fold':
    if xx.a<=0:return False
   elif tag!='pitch':
    if xx.a<=0 or (xx*yy-xy.sq()).a<=0:return False
   else:
    if yy.a<=0:return False
    cy=sum(mi*v for mi,(u,v) in zip(m,ps))
    Fy=L*(y-cy)-sum(s*b for s,(a,b) in zip(w,ds))
    if not Fy.zero():continue
    p=-xy/yy
    if max(abs(p.a),abs(p.b))>=Q//2:return False
    T=1+p.sq();Z=[u+p*v for u,v in ds]
    E3=sum(Ui*(T*y+2*p*k-5*k.sq()*y/t)
           for Ui,t,k,(x,y) in zip(U,r2,Z,ds))
    E4=sum(Ui*(3*T.sq()-30*T*k.sq()/t+35*k.sq().sq()/t.sq()) for Ui,t,k in zip(U,r2,Z))
    if (E4-3*E3.sq()/yy).b>=0:return False
 return True
depth=44
expected={'pitch':(4,[68,4566,643,129],24),'equal':(1,[17,1179,148,8],24),
 'fold':(1,[16,1110,147,4],24),'s1':(1,[20,1275,129,8],29),'s2':(1,[16,1773,190,1],24)}
for tag,(lo0,hi0) in ranges.items():
 stack=[(lo0,hi0)];n=0;out=[0,0,0,0];mx=0
 while stack:
  lo,hi=stack.pop()
  res=[]
  for shape in ('tri','mid','end'):
   it=result_for(lo,hi,shape,tag)
   if it is None:break
   res.append(it)
  if len(res)==3:
   n+=1
   for sums,d in res:out=[a+b for a,b in zip(out,sums)];mx=max(mx,d)
  elif hi-lo>F(1,2**17):
   mid=(lo+hi)/2;stack.extend([(mid,hi),(lo,mid)])
  else:raise RuntimeError((tag,lo,hi,shape))
 need((n,out,mx)==expected[tag])
 print(tag,n,out,mx,flush=True)
