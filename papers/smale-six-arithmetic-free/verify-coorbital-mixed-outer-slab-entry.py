#!/usr/bin/env python3
"""Rational entrance and mu bounds for the rho .15 to .18 extension."""
from fractions import Fraction as F

q=F('.03'); scale=F('.005197')
h=lambda r:(1+r)/(1-r)**2
err=lambda r:(3*r+r*r)/(1-r)**2
assert q**3<scale**2
for a,b,lo,hi in [('.09','.25','.3','.5'),('.25','.5','.5','.708'),('.5','1','.707','1')]:
    a,b,lo,hi=map(F,(a,b,lo,hi))
    assert lo**2<=a and hi**2>=b
    assert scale*(1+b)**2/(a*lo)*(hi*h(q/a)+h(q))<F('.781')
for a,lo,m,b in [('.219','.467',103,'.464'),('.464','.681',30,'.844'),('.844','.918',12,'.937'),('.937','.967',10,'.948')]:
    a,lo,b=F(a),F(lo),F(b)
    assert lo**2<a and 4*(h(q/a)+h(q))/(a*lo)<m
    assert 1-m*scale>b
Q=F('.948')
assert 10**2<12**2*Q and q/Q<F('.18')**2
assert 1+F(3,2)*10==16 and 16**2+4*36==20**2
h23=20*scale
assert h23/(1-h23)<F('.117')
assert (1-F(3,2)*10*scale)*(1-h23)>F('.82')
assert 2*F('.82')**2-12*scale>1
rho=F('.18'); L=F('.117'); lo=F('.958'); hi=F('1.039')
eps=L*rho**3
assert lo**3<(1-eps)**2*(1-L)<(1+eps)**2*(1+L)<hi**3
assert (1+(2*rho**3+L*rho**6)*(1+L))/(lo**2+lo+1)<F('.36')
w=F('.181')
assert F('1.36')*L/(1-L)<w
assert F('.904')**2<1-w<1+w<F('1.087')**2
assert err(rho**2)+w+F('1.087')*err(rho**2/(1-w))<F('.432')
assert F('1.4')-F('.432')>F('.9') and F('1.42')+F('.432')<F('1.9')
assert lo*F('.64')*F('.904')/((1+L)**2*(2+w)**2)>F('.09')
assert hi*F('1.36')*F('1.087')/((1-L)**2*(2-w)**2)<F('.61')
assert F('.9')/F('.61')>F('1.4') and F('1.9')/F('.09')<22
print('outer-slab entrance certified')
