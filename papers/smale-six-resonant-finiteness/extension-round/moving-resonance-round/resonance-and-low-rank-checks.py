"""Symbolic rational identities for both resonant families and Tomar's harmonic witness."""
from itertools import combinations
from math import prod
from sympy import symbols, factor, cancel
s,d=symbols('s d', positive=True)
b=s**2
c=s**2/(1+s)**2
cc=s**3/(1+s**2)**2
assert cancel((b+b*c+c)**2-4*b*c*(1+b+c))==0
assert cancel(cc**2*(1+b)**4-b**3)==0
assert factor((1+s**2)**2-s*(1+s)**2)==(s-1)**2*(s**2+s+1)

m=(1,b,c,d)
raw=(s/(1+s),-s**2/(1+s),0)
shift=sum(m[i]*raw[i] for i in range(3))/sum(m[:3])
x=tuple(cancel(t-shift) for t in raw)+(0,)
assert cancel(sum(m[i]*x[i] for i in range(4)))==0
assert cancel(x[0]-x[1]-s)==0
assert cancel(x[1]-x[2]+s**2/(1+s))==0
assert cancel(x[2]-x[0]+s/(1+s))==0
pairs=list(combinations(range(4),2))
pc={tuple(sorted((i,j))):cancel(1/(x[i]-x[j])) for i,j in ((0,1),(1,2),(2,0))}
P={k:pc.get(k,0) for k in pairs}
def p(i,j): return P[tuple(sorted((i,j)))]
def a(i,j): return p(i,j)**2*(x[i]-x[j])
force=[sum(m[j]*p(i,j)**3*(x[i]-x[j]) for j in range(4) if j!=i) for i in range(4)]
drift=[sum(m[j]*p(i,j)*prod(x[i]-x[k] for k in range(4) if k not in (i,j))
           for j in range(4) if j!=i) for i in range(3)]
cocy=[a(j,k)*a(k,i)+a(i,j)*a(k,i)+a(i,j)*a(j,k) for i,j,k in combinations(range(4),3)]
sproj=cancel(x[0]/c);tproj=cancel(x[1]/c)
assert cancel(x[2]+m[0]*sproj+m[1]*tproj)==0
assert cancel(sproj-tproj-s/c)==0
assert all(cancel(f)==0 for f in force+drift+cocy)
print('Harmonic/cube identities exact; Tomar projective rows 4+3+4 vanish for all s,d.')

m=(1,b,cc,d)
x=(s**2,-1,0,0)
P={k:0 for k in pairs}
P[0,1]=1; P[0,2]=P[1,2]=-(1+s**2)/s
dr=(s**2-1)/(1+s**2)
force=[sum(m[j]*p(i,j)**3*(x[i]-x[j]) for j in range(4) if j!=i) for i in range(4)]
drift=[sum(m[j]*p(i,j)*prod(x[i]-x[k] for k in range(4) if k not in (i,j))
           for j in range(4) if j!=i)-dr*prod(x[i]-x[k] for k in range(4) if k!=i)
       for i in range(3)]
cocy=[a(j,k)*a(k,i)+a(i,j)*a(k,i)+a(i,j)*a(j,k) for i,j,k in combinations(range(4),3)]
assert cancel(sum(m[i]*x[i] for i in range(4)))==0
assert cancel(x[2]+m[0]*x[0]/cc+m[1]*x[1]/cc)==0
assert all(cancel(f)==0 for f in force+drift+cocy)
print('Cube-resonance family: all 4+3+4 Tomar projective rows vanish identically.')

from fractions import Fraction as Q
t=Q(1,2**24); delta=Q(5,64); l=Q(1,2048)
big=1+t; small=Q(1,4)+t
assert 3*delta<Q(1,4)
assert Q(9,4)+6*t<3
assert ((1-t)+(Q(1,4)-t)+(1-t)*(Q(1,4)-t))**3>Q(9,4)+6*t
assert Q(5,4)+4*t<Q(3,2)
assert t*t<l**3
assert 40*(12*t+3*t/delta**2)<Q(1,6)
assert (Q(6,5)*(big+small))**2<8
assert 2*big*small/(big+small)+432*t<Q(41,100)
assert small/16+432*t<Q(41,100)
assert 144*4*t<Q(1,100)
assert big*small+8*t<Q(41,100) and 8*t<Q(1,100)
assert small**2<Q(2,5)**3
assert (1+2*t)*Q(2,5)+big*l<Q(41,100)
assert (small+t)*big+big*l<Q(41,100)
assert 2*l+big*small<Q(41,100)
assert (2+big)*l<Q(1,100) and 2*t*big+big*l<Q(1,100)
assert big*Q(2,5)<Q(41,100)
assert 2*Q(41,100)+Q(1,100)<1
print('Explicit margins for the low-rank and small-block estimates checked.')
