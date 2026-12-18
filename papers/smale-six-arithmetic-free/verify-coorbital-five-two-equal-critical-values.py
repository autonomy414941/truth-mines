#!/usr/bin/env python3
"""Exact critical-value square elimination for a two-equal triplet."""
import sympy as S
u,v,q=S.symbols('u v q')
w=(1,v,-(1+v)/u)
E=[(0,1),(0,2),(1,2)]
Bweights = (1,1,u)
wronskians = tuple(S.cancel(Bweights[i]*Bweights[j]*(w[i]*S.diff(w[j],v)-w[j]*S.diff(w[i],v))) for i,j in E)
assert wronskians == (1,-1,1)
X=[(w[i]+w[j])**2/(w[i]*w[j]*(w[i]-w[j])**4) for i,j in E]
R=[S.cancel(1/((S.diff(w[i],v)/w[i]+S.diff(w[j],v)/w[j])/2-(S.diff(w[i],v)-S.diff(w[j],v))/(w[i]-w[j]))) for i,j in E]
F=S.factor(S.together(sum(x*x for x in X)-2*(X[0]*X[1]+X[0]*X[2]+X[1]*X[2])).as_numer_denom()[0])
J=S.factor(S.together(-(sum(R[i]**2*X[i] for i in range(3))+sum(R[i]*R[j]*(X[3-i-j]-X[i]-X[j]) for i,j in E))/4))
def toq(p):
 p=S.Poly(p,v); n=p.degree()
 assert n%2==0 and all(p.nth(k)==p.nth(n-k) for k in range(n+1))
 P,C,D=p.nth(n//2),S.Integer(2),q-2
 for i in range(1,n//2+1): P+=p.nth(n//2+i)*D; C,D=D,(q-2)*D-C
 return S.factor(P)
p,d=J.as_numer_denom()
assert S.degree(p,v)==S.degree(d,v)==14
Fq=toq(F); Pq=toq(p); Dq=toq(d)
assert not S.cancel(Dq/((q-4)**2*((u-1)*q-u**2)*((u+1)*q+u**2)**4)).free_symbols
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
Y=S.symbols('Y')
R, U=ring('u',ZZ)
T,Q=ring('q',R)
def cv(expr):
 return T.from_dict({(k,):R.from_expr(c) for (k,),c in S.Poly(expr,q).terms()})
F=cv(Fq); P=cv(Pq); D=cv(Dq)
# The Sylvester determinant is at most degree eleven in E.
# Check that specializing E does not shrink the Sylvester matrix.
assert (F.degree(), P.degree(), D.degree()) == (11,7,7)
assert P.LC.degree() == 6 and D.LC.degree() == 5
# Interpolate in E from exact univariate-in-u resultants.
vs=[]
for k in range(12):
 assert (P-k*D).degree() == 7
 z=F.resultant(P-k*D)
 vs.append(z)
S2, e=ring('Y',R)
H=S2.zero
from math import factorial
mult=S2.one
for j in range(12):
 f=factorial(j)
 coefficient=vs[0]
 assert all(c%f==0 for c in coefficient.values())
 H+=mult*coefficient.quo_ground(f)
 vs=[b-a for a,b in zip(vs,vs[1:])]
 mult*=e-j
C,H=H.primitive()
print('content',[(g.degree(),k) for g,k in C.factor_list()[1]])
print('primitive',H.degree(),max(c.degree() for c in H.values()))
B=H.discriminant()
print('disc degree',B.degree(),flush=True)
from fractions import Fraction as Fr
from math import comb
def fa(a):
 return Fr(int(S.numer(a)), int(S.denom(a)))
def add(a,b):
 return (a[0]+b[0],a[1]+b[1])
def mul(a,b):
 return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def norm_hi(a):
 return abs(a[0])+abs(a[1])
def norm_lo(a):
 return max(abs(a[0]),abs(a[1]))
def scale(a,x):
 return (a[0]*x,a[1]*x)
def ringeval(f,a):
 return sum(int(c)*a**i for (i,),c in f.items())
def slope(f,t):
 return sum(abs(int(c))*i*t**(i-1) for (i,),c in f.items() if i)
# Taylor-coefficient Rouché verification uniformly over a rational u interval.
def disk_test(a,b,disks):
 mid=(a+b)/2; rad=(b-a)/2; U=max(abs(a),abs(b))
 n=H.degree()
 vals=[ringeval(H.get((i,),R.zero),mid) for i in range(n+1)]
 errs=[rad*slope(H.get((i,),R.zero),U) for i in range(n+1)]
 assert sum(m for c,r,m in disks)==n
 for i,(c,r,m) in enumerate(disks):
  assert all(norm_lo(add(c,scale(d,-1)))>r+t for d,t,_ in disks[:i])
  power=[(Fr(1),Fr(0))]
  for _ in range(n):
   power.append(mul(power[-1],c))
  hi=[]; lo=[]
  for j in range(n+1):
   value=(Fr(0),Fr(0)); err=Fr(0)
   for k in range(j,n+1):
    z=scale(power[k-j],comb(k,j))
    value=add(value,scale(z,vals[k]))
    err+=norm_hi(z)*errs[k]
   hi.append((norm_hi(value)+err)*r**j)
   lo.append((norm_lo(value)-err)*r**j)
  assert lo[m]>sum(t for j,t in enumerate(hi) if j!=m),(c,m,float(lo[m]/sum(t for j,t in enumerate(hi) if j!=m)))
  if m>1:
   assert c[0]+r<0
assert H.degree()==11 and B.degree()==564
assert C.primitive()[1]==(U+1)**4*(U+2)**80*U**90*(U**2-2*U+2)**2*(U**4-4*U**3+20*U**2-32*U+16)**2
DF=B.factor_list()[1]
assert sorted((g.degree(),k) for g,k in DF)==[(1,10),(1,21),(1,118),(1,118),(25,3),(111,2)]
intervals=[]
for g,k in DF:
 gg=S.Poly(g.as_expr(),u)
 iso=S.polys.polytools.intervals(gg,eps=S.Rational(1,10**48),inf=0)
 if g.degree()==111: intervals=iso
 else: assert all(a==b and a in (0,1) for (a,b),m in iso)
assert len(intervals)==2 and all(m==1 for (a,b),m in intervals)
DISC=[
[("0.02842641","0",1),("1.43056699","0",1),("1.32802976","0",1),("-0.08014633","0",2),
 ("0.18926918","0.31635803",1),("0.18763680","0.25224850",1),("0.32039716","0.08259962",1)],
[("6.83718797","0",1),("-1.33934936","1.30829056",1),("16.59082998","2.25591085",1),
 ("0.62573881","1.18627549",1),("8.65594792","3.80966749",1),("-0.30120591","0",2)]]
for ((a,b),_),listing in zip(intervals,DISC):
 assert 0<a<b and (b<1 or a>1)
 disks=[]
 for x,y,m in listing:
  x,y=Fr(x),Fr(y)
  disks.append(((x,y),Fr(1,10**5),m))
  if y: disks.append(((x,-y),Fr(1,10**5),m))
 disk_test(fa(a),fa(b),disks)
 print(float(a),'only repeated critical-value square lies in a strictly negative disk')
