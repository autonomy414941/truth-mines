#!/usr/bin/env python3
"""Rational entrance estimates for the rho <= .15 singular chart."""
from fractions import Fraction as F
q=F('.021'); scale=F('.003044')
h=lambda r:(1+r)/(1-r)**2
err=lambda r:(3*r+r*r)/(1-r)**2
assert q**3<scale**2
for a,b,alo,bhi in [('.09','.25','.3','.5'),('.25','.5','.5','.708'),('.5','1','.707','1')]:
    a,b,alo,bhi=map(F,(a,b,alo,bhi))
    assert alo**2<=a and bhi**2>=b
    assert scale*(1+b)**2/(a*alo)*(bhi*h(q/a)+h(q))<F('.38')
for a,lo,m in [('.62','.787',18),('.9452','.972',10)]:
    a,lo=F(a),F(lo)
    assert lo**2<a and 4*(h(q/a)+h(q))/(a*lo)<m
assert 1-18*scale>F('.9452')
Q2=1-10*scale
assert 10**2<12**2*Q2 and q/Q2<F('.15')**2
assert 1+F(3,2)*10==16 and 16**2+4*36==20**2
hh=20*scale
assert hh/(1-hh)<F('.066')
assert (1-F(3,2)*10*scale)*(1-hh)>F('.89')
assert 2*F('.89')**2-12*scale>1

rho=F('.15'); L=F('.066'); eps=L*rho**3
lo,hi=F('.977'),F('1.022')
assert lo**3<(1-eps)**2*(1-L)<(1+eps)**2*(1+L)<hi**3
assert (1+(2*rho**3+L*rho**6)*(1+L))/(lo*lo+lo+1)<F('.35')
w=F('.096')
assert F('1.35')*L/(1-L)<w
assert F('.95')**2<1-w<1+w<F('1.047')**2
assert err(rho*rho)<F('.072')
assert w+F('1.047')*err(rho*rho/(1-w))<F('.179')
assert F('1.4')-F('.252')>F('1.1') and F('1.42')+F('.252')<F('1.75')
assert lo*F('.65')*F('.95')/((1+L)**2*(2+w)**2)>F('.11')
assert hi*F('1.35')*F('1.047')/((1-L)**2*(2-w)**2)<F('.47')
assert F('1.1')/F('.47')>1 and F('1.75')/F('.11')<30
print("entrance to rho <= .15 and 1 <= mu <= 30 verified")
