# Restricted Hessians at the two axis bifurcation ratios.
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
  chart(tag,m,ps,L)
  stack=[(I(0,4),I(-4,4),0)]
 else:stack=[(I(-4,4),I(0,4),0)]
 leaf=[0,0,0,0]; maxd=0
 while stack:
  x,y,d=stack.pop();maxd=max(d,maxd)
  if shape=='tri' and x.b<=D*Q and y.a>=(Y[tag]-D)*Q and y.b<=(Y[tag]+D)*Q:
   leaf[3]+=1;continue
  ds=[(x-u,y-v) for u,v in ps];r2=[dot2(z) for z in ds]
  if any(t.b<Q//65536 for t in r2):leaf[0]+=1;continue
  if tag=='fold' and shape=='tri' and response_box(x,y,m,ps,L):
   leaf[2]+=1;continue
  if all(t.a>Q//(1<<40) for t in r2):
   w=[a/(t*t.sqrt()) for a,t in zip(m,r2)]
   fx=L*(x-C[0])-sum(u*a for u,(a,b) in zip(w,ds))
   fy=L*(y-C[1])-sum(u*b for u,(a,b) in zip(w,ds))
   if not fx.zero() or not fy.zero():leaf[1]+=1;continue
   h=L-sum(w);u=[3*s/t for s,t in zip(w,r2)]
   xx=h+sum(s*a.sq() for s,(a,b) in zip(u,ds))
   yy=h+sum(s*b.sq() for s,(a,b) in zip(u,ds))
   xy=sum(s*a*b for s,(a,b) in zip(u,ds))
   if not (tag=='fold' and shape=='tri') and not (xx*yy-xy.sq()).zero() and (not xy.zero() or not (xx-yy).zero()):
    leaf[2]+=1;continue
  if d>=depth:return None
  if d%2==0:stack.extend([(raw(x.a,x.mid()),y,d+1),(raw(x.mid(),x.b),y,d+1)])
  else:stack.extend([(x,raw(y.a,y.mid()),d+1),(x,raw(y.mid(),y.b),d+1)])
 return leaf,maxd

D=F(1,128)
Y={'pitch':F('0.49369872754254'),'fold':F('0.14028515835856')}
ranges={'pitch':(F('0.27168639609'),F('0.27168639610')),
        'fold':(F('1.46889555399'),F('1.46889555400'))}
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def chart(tag,m,ps,L):
 N=16
 y0=Y[tag]
 for i in range(N):
  x=I(-D+2*D*i/N,-D+2*D*(i+1)/N)
  for j in range(N):
   y=I(y0-D+2*D*j/N,y0-D+2*D*(j+1)/N)
   ds=[(x-u,y-v) for u,v in ps];r2=[dot2(z) for z in ds]
   w=[a/(t*t.sqrt()) for a,t in zip(m,r2)]
   h=L-sum(w)
   U=[3*v/u for v,u in zip(w,r2)]
   xx=h+sum(s*a.sq() for s,(a,b) in zip(U,ds))
   yy=h+sum(s*b.sq() for s,(a,b) in zip(U,ds))
   xy=sum(s*a*b for s,(a,b) in zip(U,ds))
   if tag=='fold':
    need(xx.a>0 and sum(Ui*(3*z[1]-5*z[1]*z[1].sq()/t) for Ui,t,z in zip(U,r2,ds)).a>0)
   else:
    need(yy.a>0)
    p=-xy/yy
    need(max(abs(p.a),abs(p.b))<Q//4)
    T=1+p.sq()
    Z=[u+p*v for u,v in ds]
    E3=sum(Ui*(T*y+2*p*k-5*k.sq()*y/t)
           for Ui,t,k,(x,y) in zip(U,r2,Z,ds))
    E4=sum(Ui*(3*T.sq()-30*T*k.sq()/t+35*k.sq().sq()/t.sq()) for Ui,t,k in zip(U,r2,Z))
    need((E4-3*E3.sq()/yy).b<0)
expected={('pitch','tri'):([5,893,292,6],32),('pitch','mid'):([6,263,24,0],23),
 ('pitch','end'):([5,241,23,0],23),('fold','tri'):([5,634,101,4],24),
 ('fold','mid'):([6,239,26,0],23),('fold','end'):([5,235,19,0],23)}

def inv3(d):
 r=dot2(d)
 return 1/(r*r.sqrt())
def invert(K,v):
 n=len(v)
 A=[r[:]+[b] for r,b in zip(K,v)]
 for j in range(n):
  row=A[j][j:]
  if row[0].zero():raise RuntimeError('uncertain linear pivot')
  A[j][j:]=[x/row[0] for x in row]
  for i in range(j+1,n):
   z=A[i][j]
   for k in range(j+1,n+1):A[i][k]-=z*A[j][k]
 U=[I(0)]*n
 for i in range(n-1,-1,-1):
  U[i]=A[i][n]-sum(A[i][j]*U[j] for j in range(i+1,n))
 return U
def jet_at(d):
 u,v=d;q=dot2(d);w=1/(q*q.sqrt())
 B=[[w-3*w*u.sq()/q,-3*w*u*v/q],[-3*w*u*v/q,w-3*w*v.sq()/q]]
 T=[9*w*u/q-15*w*u.sq()*u/q.sq(),3*w*v/q-15*w*u.sq()*v/q.sq()]
 return B,T
boxes=[(F('0'),F('-0.580219765')), (F('0'),F('1.53212283')),
       (F('0.95415490'),F('-0.33992318')), (F('0.85588295'),F('0.72888326')),
       (F('0.23869930'),F('0.37978536'))]
HH=F(1,4096)
checked={}
def response(z,m,ps,L):
 # Metric Hessian on the gauge y_1=y_2 for the two equal base primaries.
 J=[[m[i//2]*L if i==j else I(0) for j in range(6)] for i in range(6)]
 for i in range(3):
  for j0 in range(i):
   d=[ps[i][k]-ps[j0][k] for k in range(2)]
   for l in range(2):
    for k in range(2):
     q=m[i]*m[j0]*(3*d[l]*d[k]-(1 if l==k else 0))
     J[2*i+l][2*i+k]+=q
     J[2*j0+l][2*j0+k]+=q
     J[2*i+l][2*j0+k]-=q
     J[2*j0+l][2*i+k]-=q
 # Apex first, then the two base sites.
 ix=[[0],[1],[2],[3,5],[4]]
 K=[[sum(J[i][j] for i in p for j in q) for q in ix] for p in ix]
 v=[]
 for mi,p in zip(m,ps):
  d=[z[0]-p[0],z[1]-p[1]];inv=inv3(d)
  v.extend(-mi*x*inv for x in d)
 a0,a1,b0,b1,c0=invert(K,[sum(v[i] for i in js) for js in ix])
 return [(a0,a1),(b0,b1),(c0,b1)]

def response_box(x,y,m,ps,L):
 for j,(a,b) in enumerate(boxes):
  if not (x.a >= max(0,(a-HH)*Q) and x.b <=(a+HH)*Q and
          y.a >= (b-HH)*Q and y.b <=(b+HH)*Q):continue
  if j in checked:return True
  iA=I(a-HH,a+HH); iB=I(b-HH,b+HH)
  if a==0:
   # Test reflection makes F_x=0 on x=0; H_xx nonzero throughout the box.
   ds=[(iA-u,iB-v) for u,v in ps]
   xx=L-sum(mi*jet_at(t)[0][0][0] for mi,t in zip(m,ds))
   need(not xx.zero())
   iA=I(0)
  U=response((iA,iB),m,ps,L)
  p=[I(0),I(F('0.14028515835'),F('0.14028515837'))]
  eps=[p[0]-iA,p[1]-iB]
  Bz,_=jet_at(eps);z3=inv3(eps)
  jets=[jet_at([x-y for x,y in zip(p,q)]) for q in ps]
  G=[sum(mi*dot(J0[0][d],u) for mi,J0,u in zip(m,jets,U))-eps[d]*z3 for d in range(2)]

  need(not G[1].zero())
  checked[j]=(G[1].a//Q,G[1].b//Q)
  return True
 return False
depth=52
r=result_for(*ranges['fold'],'tri','fold')
need(r==([5,2425,35,14],35))
need(checked=={3:(-3,-3),1:(3,3),4:(1,1),2:(-2,-2),0:(3,3)})
print('singleton fold response',r,checked)
lo,hi=ranges['fold']
a,b=mass(lo,hi)
root=I(3).sqrt()
ps=[(I(0),root/2),(I(F(-1,2)),I(0)),(I(F(1,2)),I(0))]
p=(I(0),I(F('0.14028515835'),F('0.14028515837')))
m=[b,a,a]
U=response(p,m,ps,I(1))
G_self=sum(mi*dot(jet_at([x-y for x,y in zip(p,q)])[0][1],u) for mi,q,u in zip(m,ps,U))
need(G_self.a>4*Q and G_self.b<5*Q)
print('coalesced fold response in (4,5)')
