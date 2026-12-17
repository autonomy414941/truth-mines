#!/usr/bin/env python3
"""Rational inequalities for the improved entry to the existing rho-box."""
from fractions import Fraction as F

R=F
q=R(".000099")
r=R(".0099")
assert q/R(".01")==r
assert (1+r)/(1-r)**2<2
assert 16**2*r**3<R(".016")**2
assert 16**2<17**2*R(".984")**3
assert q**3<R(".000001")**2
q2=R(".999983")
assert 17**2<18**2*q2
assert R(1)+R(3,2)*17<27
assert 27**2+4*81<33**2
assert (1-R(3,2)*R(".000017"))*(1-R(".000033"))>R(".9999")
assert 2*R(".9999")**2-2*R(".000009")>1
assert q/q2<R(".0001")
assert R(".000033")/(1-R(".000033"))<R(".01")
print("entry to the unchanged rho,L <= .01 chart verified")
