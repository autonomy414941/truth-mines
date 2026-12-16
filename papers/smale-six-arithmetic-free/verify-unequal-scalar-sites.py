# Exact restricted data at the two unequal scalar primary ratios.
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
  if shape=='tri' and response_box(x,y,m,ps,L,tag):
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
   if not (shape=='tri') and not (xx*yy-xy.sq()).zero() and (not xy.zero() or not (xx-yy).zero()):
    leaf[2]+=1;continue
  if d>=depth:return None
  if d%2==0:stack.extend([(raw(x.a,x.mid()),y,d+1),(raw(x.mid(),x.b),y,d+1)])
  else:stack.extend([(x,raw(y.a,y.mid()),d+1),(x,raw(y.mid(),y.b),d+1)])
 return leaf,maxd


D=F(1,256)
Y={'s1':F('-0.395320847058565'),'s2':F('-0.203815362696700')}
yrange={'s1':(F('-0.39532084706'),F('-0.39532084705')),
        's2':(F('-0.20381536270'),F('-0.20381536269'))}
ranges={'s1':(F('3.57529647465'),F('3.57529647466')),
        's2':(F('11.12399298830'),F('11.12399298831'))}
def chart(tag,m,ps,L):
 N=32
 y0=Y[tag]
 for i in range(N):
  x=I(-D+2*D*i/N,-D+2*D*(i+1)/N)
  for j in range(N):
   y=I(y0-D+2*D*j/N,y0-D+2*D*(j+1)/N)
   B=[jet_at((x-u,y-v))[0] for u,v in ps]
   xx=L-sum(mi*b[0][0] for mi,b in zip(m,B))
   yy=L-sum(mi*b[1][1] for mi,b in zip(m,B))
   xy=-sum(mi*b[0][1] for mi,b in zip(m,B))
   need(xx.a>0 and (xx*yy-xy.sq()).a>0)
def dot(u,v):return sum(a*b for a,b in zip(u,v))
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

boxes={
 's1':[('0','1.66737545'),('0.29984682','0.31314672'),('0.80285741','-0.35218952'),('0.92249735','0.68149076')],
 's2':[('0','1.78358205'),('0.35849901','0.23411067'),('0.68099050','-0.27558116'),('0.95688750','0.65275801')]}
boxes={tag:[(F(a),F(b)) for a,b in lst] for tag,lst in boxes.items()}
HH=F(1,16384)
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

def response_box(x,y,m,ps,L,tag):
 for j,(a,b) in enumerate(boxes[tag]):
  if not (x.a >= max(0,(a-HH)*Q) and x.b <=(a+HH)*Q and
          y.a >= (b-HH)*Q and y.b <=(b+HH)*Q):continue
  if (tag,j) in checked:return True
  iA=I(a-HH,a+HH);iB=I(b-HH,b+HH)
  SB=[jet_at((iA-u,iB-v))[0] for u,v in ps]
  xx=L-sum(mi*B[0][0] for mi,B in zip(m,SB))
  yy=L-sum(mi*B[1][1] for mi,B in zip(m,SB))
  xy=-sum(mi*B[0][1] for mi,B in zip(m,SB))
  need(not (xx*yy-xy.sq()).zero() and (not xy.zero() or not (xx-yy).zero()))
  if a==0:
   need(not xx.zero())
   iA=I(0)
  U=response((iA,iB),m,ps,L)
  p=(I(0),I(*yrange[tag]))
  eps=(p[0]-iA,p[1]-iB)
  Bz,_=jet_at(eps); z3=inv3(eps)
  B=[jet_at((p[0]-u,p[1]-v))[0] for u,v in ps]
  G=[sum(mi*dot(b[d],u) for mi,b,u in zip(m,B,U))-eps[d]*z3 for d in range(2)]
  h=L+sum(mi*inv3((p[0]-u,p[1]-v))/2 for mi,(u,v) in zip(m,ps))
  w=[-j/h for j in G]
  T=I(0); U2=I(0)
  for mi,v,u in zip(m,ps,U):
   x,y=(p[0]-v[0],p[1]-v[1]); dx,dy=(w[0]-u[0],w[1]-u[1])
   r2=x.sq()+y.sq(); f=3*mi/(r2*r2*r2.sqrt())
   T+=f*(2*(x*dx-y*dy)-5*(x.sq()-y.sq())*(x*dx+y*dy)/r2)
   U2+=f*(x*dy+y*dx-5*x*y*(x*dx+y*dy)/r2)
  T-=Bz[0][0]-Bz[1][1]
  U2-=Bz[0][1]
  k=T if not T.zero() else U2
  need(not k.zero())
  checked[tag,j]=(k.a//Q,(k.b+Q-1)//Q)
  return True
 return False
def modes(tag,m,ps,L):
 p=(I(0),I(*yrange[tag]))
 h=L;A=I(0);B=I(0);C4=I(0)
 for mi,(u,v) in zip(m,ps):
  x,y=(p[0]-u,p[1]-v);r2=x.sq()+y.sq()
  h+=mi/(2*r2*r2.sqrt())
  A-=5*mi*(y*y.sq()-3*y*x.sq())/(8*(r2*r2*r2*r2.sqrt()))
  B-=3*mi*y/(8*r2*r2*r2.sqrt())
  C4+=35*mi*(y.sq().sq()-6*x.sq()*y.sq()+x.sq().sq())/(64*r2.sq().sq()*r2.sqrt())
 R=C4-3*A*B/h
 need(A.b<0<B.a and (9*A+B).b<0)
 need(not R.zero())
 print(tag,'A,B,Q4 bounds',[(t.a//Q,(t.b+Q-1)//Q) for t in (A,B,R)])
expected={('s1','tri'):([5,1870,30,6],38),('s1','mid'):([6,305,30,0],23),('s1','end'):([5,256,25,0],23),
 ('s2','tri'):([5,2276,32,5],40),('s2','mid'):([6,497,38,0],23),('s2','end'):([5,426,42,0],23)}
depth=50
rt=I(3).sqrt(); ps=[(I(0),rt/2),(I(F(-1,2)),I(0)),(I(F(1,2)),I(0))]
for tag,(lo,hi) in ranges.items():
 a,c=mass(lo,hi)
 modes(tag,[c,a,a],ps,I(1))
 for kind in ('tri','mid','end'):
  r=result_for(lo,hi,kind,tag)
  need(r==expected[tag,kind])
  print(tag,kind,r)
 need(len([j for (s,j) in checked if s==tag])==4)
print('singleton splitting',checked)
