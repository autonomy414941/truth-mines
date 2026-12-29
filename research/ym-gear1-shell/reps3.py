"""Rigorous all-integer doubling test. python-flint."""
from flint import arb,ctx
ctx.prec=108
A0=arb('.01981')
def odds(x):
    u=(2*x).expm1()
    assert 0<x and u<1
    return u/(1+(1-u*u).sqrt())
def major(A,l,h):
    assert arb('1.10')<l and l<=h+arb('1e-25') and h<arb('1.29')
    x=odds(A);b=arb(0)
    for i in range(4):
        z=odds(h**i*(A+b/2))
        assert z<arb('.06')
        v=z*z
        b+=(v.log1p()-(v**h).log1p()/h)/l**i
    return h**3*((x**l).log1p()-l*(x*x).log1p()/2)+h**4*b/2
r=arb(2)**(arb(1)/4)
for n in range(14,2001):
    v=arb(n);A=A0
    for j in range(1,5):
        w=(n*r**j+arb('.5')).floor()
        assert w.is_exact()
        A=major(A,w/v,w/v)
        assert A<A0
        v=w
    assert v==2*n and A<26*A0**2,(n,A)
A=A0
e=arb('.00059')
assert (1+r)/(2*2001-1)<e
for j in range(4):
    A=major(A,r-e,r+e)
    assert A<A0
assert A<26*A0**2,A
print('large n upper for coefficient',A/A0**2)
z=arb('.06')**2
assert 2/(1+z)>arb('1.29')+z**arb('.10')
a=arb('.02')
assert a.log1p()<A0
print('uniform',-2*(26*A0).log(),'F2 trigger',-2*(26*(a.log1p()-(a*a).log1p()/2)).log())
assert -2*(26*A0).log()>arb('1.32')
assert -2*(26*(a.log1p()-(a*a).log1p()/2)).log()>arb('1.34')
# For the intermediate spatial sides use upper log(1+u) <= u
b=arb(0)
for i in range(4):
    b+=odds((A0+b/2)*2**i)**2/2**i
print('bracket coefficient',b/A0**2)
assert b<23*A0**2
assert 8*(1+23*A0/2)<10
assert 10*A0<arb('.2')
assert odds(arb('.2'))<arb('.3')
assert -2*(26*arb('.0161')).log()>arb('1.74')
