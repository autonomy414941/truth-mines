#!/usr/bin/env python3
"""Check parity-gated four-adder constants exactly in Q(sqrt(6))."""
from fractions import Fraction as F
from verify_conditional_two_row import Q, require

def power(x, n):
    v = Q(1)
    for _ in range(n):
        v = v*x
    return v

Z, a, b, c = Q(18, 6), Q(6), Q(-2, 2), Q(-14, 6)
require(b.sign() > 0 and c.sign() > 0, "positive tilted moment constants")
require((Z-3*b).sign() > 0 and (15*b-Z).sign() > 0, "probe latent moment between 1 and 5")
require((c*Z-b*b).sign() > 0 and (3*b*b-c*Z).sign() > 0, "quartic latent moment between 1 and 3")
require((a*Z-9*b*b).sign() > 0, "quartic L4 damping")
require((power(b,7)*power(Z,7)-3**6*power(a,14)).sign() > 0, "lambda_p <= 1")
require((power(a,14)*power(Z,7)-3**18*5**3*power(b,21)).sign() > 0, "lambda <= A^(1/3)")
rho, sigma = F(484,1000), F(117,1000)
require((rho*a-b).sign() > 0 and (sigma*a-c).sign() > 0, "rational ratio caps")
require(4-F(3,2)-9*rho**3-F(3,2)*sigma > 1, "fair parity gate margin")
require(6-9*rho-(4+F(3,2)*sigma)/4 > 0, "bounded conditional bias margin")
print("PASS: exact parity-gated tilt, contractions and Fenchel margins")
