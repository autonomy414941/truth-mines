#!/usr/bin/env python3
"""Exact identities and finite local models for Mixed tensor products."""
import sympy as sp
from itertools import product, combinations
from fractions import Fraction as F
import math

x,y,u,v,w,a,b,h,T,z=sp.symbols("x y u v w a b h T z")
def B(x):return x*x-3*x+1
def C(a):return a*a-a-1
def same(e,f):
    diff=sp.factor(e-f)
    assert diff==0,diff

same(B(x),C(x-1))
same(B(x)-B(y),(x-y)*(x+y-3))
same((x-2)**2-(y-2)**2,(x-y)*(x+y-4))
same((x-2)**2+(y-2)**2-3+2*(x*y-1),(x+y-1)*(x+y-3))
same(x**4,13+21*(x-1)+13*B(x)+6*(x-1)*B(x)+B(x)**2)
same((a+1)*(a-1)**2,1+a*C(a))
same(a*a*T,T+a*T+C(a)*T)
same((2-a)*(C(a)**2-C(a)),-(a-2)**2*(a+1)*C(a))
same((4-u)*u*(u-2)**2,4-((u-2)**2-2)**2)
same((1+2*a+2*C(a))**2,5+8*a+16*C(a)+4*C(a)**2+8*(a-1)*C(a))
assert -2+F(27,16)<0

# Degree thirty. Every coefficient in each transformed polynomial must
# be positive. The second check counts real roots by a Sturm sequence.
def J(x,a,b):
    r=(a+b)/2
    return r+7*a*b+2*B(x)+5*B(x)*r-4*C(b)-3*(x-1)-2*r*(x-1)-3*(x-1)*C(b)
assert sp.rem(J(0,1-b,b)-2,C(b),b)==0
G=5*b**9-21*b**8-6*b**7+75*b**6+20*b**5-69*b**4-32*b**3+18*b**2+13*b+2
same(b**4*J(C(b)**2/b**2,b,b),G)
P=sp.Poly(G,b)
assert P.count_roots(-1,sp.oo)==0
qq=sp.Rational
cuts=[-1,qq(-1,2),qq(-1,4),0,qq(1,2),1,2,3,sp.oo]
mins=[]
for c,d in zip(cuts,cuts[1:]):
    poly=G.subs(b,c+z) if d==sp.oo else sum(
        q*(c+d*z)**i*(1+z)**(9-i) for i,q in enumerate(P.all_coeffs()[::-1]))
    q=sp.Poly(poly,z)
    assert q.degree()==9 and min(q.all_coeffs())>0
    mins.append(min(q.all_coeffs()))
assert mins==[qq(97,512),qq(745,8192),qq(27335,262144),2,5,5,596,5]
print("Degree 30, all 80 coefficients positive, minima",mins)

# Degrees 24 and 36. K at all possible zero points of the three pairings.
S=x+y; H=v+w; U=x*y
K=(4-2*S-H+2*U)**2+4*U*(H-S)
same(K,-8+H**2-16*(S-2)+4*(S-2)*H-12*(x-1)*(y-1)+4*B(x)*B(y))
same(K.subs({x:z,y:z,v:z,w:z}),4*(z-1)**2*(z-2)**2)
for var in [x,y,v,w]:
    same(K.subs({p:0 for p in [x,y,v,w] if p!=var}),(4-(2 if var in [x,y] else 1)*var)**2)
def svalues(v):
    if v==0:return [0]
    if v==1:return [-1,1]
    return [sp.sqrt(v)]
cases=[(2,0,0,0),(0,2,0,0),(0,0,4,0),(0,0,0,4),(1,1,1,1),(2,2,2,2)]
for X,Y,V,W in cases:
    assert K.subs({x:X,y:Y,v:V,w:W})==0
    for c,d in product(svalues(V),svalues(W)):
        j=c+d+3*(B(X)*B(Y)-(X-1)*(Y-1))-F(V+W,4)
        assert j>=0
assert F(2,5)>1-F(4,3)+F(6,9)

# Exact polynomial witnesses for the common trace constraints.
# Independent degree-two inputs, with phase signs in the last variable.
single=[(0,F(1,3)),(1,F(1,2)),(3,F(1,6))]
def integral(points,fun):
    return sum(m*fun(*value) for value,m in points)
for d in [2,3,4]:
    pts=[(tuple(v[0] for v in p),math.prod(v[1] for v in p)) for p in product(single,repeat=d)]
    def E(f): return integral(pts,f)
    assert E(lambda *X: 1)==1
    for i in range(d):
        assert [E(lambda *X:X[i]**n) for n in range(5)]==[1,1,2,5,14]
        assert E(lambda *X:(X[i]-2)*B(X[i]))==0
        for j in range(d):
            assert E(lambda *X:(X[i]-1)*(X[j]-1))==int(i==j)
            assert E(lambda *X:(X[i]-1)*B(X[j]))==0
            assert E(lambda *X:B(X[i])*B(X[j]))==int(i==j)
    if d==3:
        for r in [1,2]:
            def xy(X):return X[0]*(X[1] if r==1 else (X[1]-1)**2)
            assert E(lambda *X:xy(X)*X[2]*(X[2]-2)**2)==1
            assert E(lambda *X:xy(X)*B(X[2])**2)==1
    if d==4:
        for r in [1,2]:
            assert E(lambda *X:X[0]*X[1]*(X[2] if r==1 else (X[2]-1)**2)*(X[3]-1)**2)==1

# Coincident fourth powers with different adjoints at the two roots.
r=(3+sp.sqrt(5))/2;s=3-r
paired=[((4,4),qq(1,60)),((0,0),qq(15,60)),((1,1),qq(20,60)),
        ((r,s),qq(12,60)),((s,r),qq(12,60))]
def E(f):return sp.simplify(integral(paired,f))
for (X,Y),m in paired:
    same(B(X),B(Y));same(B((X-2)**2),B((Y-2)**2))
assert E(lambda X,Y:(X-Y)**2)==2
assert E(lambda X,Y:(X-1)*(Y-1))==0
assert E(lambda X,Y:B(X)*B(Y))==1
assert E(lambda X,Y:(X-1)*B(Y))==0
assert E(lambda X,Y:(X-1)**2*B(Y)**2)==sp.Rational(1,60)*9*25+sp.Rational(15,60)
print("Identities, support cases and independent and coincident finite tests passed.")
