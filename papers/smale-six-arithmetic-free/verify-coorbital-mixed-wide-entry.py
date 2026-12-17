#!/usr/bin/env python3
"""Rational estimates entering the wider coorbital singular chart."""
from fractions import Fraction as R

q=R(".0098")
d=R(".09")
p=R(".029")
assert (R(".054")/2)**2<p*p*(1-R(".054"))
assert (3*p)**2<1-R(".996")**2
assert 2*(3*d+d*d)/(1-d)**2<R(".672")
assert R(".3")/(1-p*p)<R(".301")
assert R(".672")+R(".301")<R(".996")
assert q/d<R(".109")
r=R(".109")
assert (1+r)/(1-r)**2<2
assert 16**2*r**3<R(".576")**2
assert 16**2*(q/R(".424"))**3<R(".057")**2
assert 16**2<18**2*R(".943")**3
assert q**3<R(".000971")**2
q2=R(".983493")
assert 16**2<17**2*R(".982522")**3
assert 17**2<18**2*q2
assert q/q2<R(".01")
assert 1+R(3,2)*17<27 and 27**2+4*81<33**2
hu=33*R(".000971")
assert hu/(1-hu)<R(".034")
assert (1-R(3,2)*(1-q2))*(1-hu)>R(".94")
assert 2*R(".94")**2-18*R(".000971")>1

r=R(".1"); L=R(".034"); eps=L*r**3
lo=R(".988"); hi=R("1.012"); C1=R(".35")
assert lo**3<(1-eps)**2*(1-L)<(1+eps)**2*(1+L)<hi**3
assert (1+(2*r**3+L*r**6)*(1+L))/(lo*lo+lo+1)<C1
w=R(".048")
assert (1+C1)*L/(1-L)<w
assert R(".975")**2<1-w<1+w<R("1.025")**2
err=lambda x:(3*x+x*x)/(1-x)**2
assert err(r*r)<R(".031")
assert w+R("1.025")*err(r*r/(1-w))<R(".082")
assert R("1.4")-R(".113")>R("1.2") and R("1.42")+R(".113")<R("1.7")
assert lo*R(".65")*R(".975")/((1+L)**2*(2+w)**2)>R(".13")
assert hi*R("1.35")*R("1.025")/((1-L)**2*(2-w)**2)<R(".40")
assert R("1.2")/R(".40")>1 and R("1.7")/R(".13")<30
print("entry to rho <= .1 and 1 <= mu <= 30 verified")
