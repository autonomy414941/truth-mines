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

require((887**21*power(a,14)*power(Z,7) -
         1000**21*3**18*5**3*power(b,21)).sign() > 0, "conditional witness scale")
for v, lo, hi in [(a,F(18350,100000),F(18351,100000))]:
    require((v-Z*lo).sign()>0 and (Z*hi-v).sign()>0, "A interval")
require((b-a*F(48316,100000)).sign()>0 and
        (a*F(48317,100000)-b).sign()>0, "B/A interval")
require((a*Z-2*b*Z).sign()>0, "cubic L3 damping")
require((Q(F(61,50)**3 * 64**2)-Z*Z*F(55,8)).sign()>0, "large-bias Holder bound")
print("PASS: exact constants for the unrestricted conditional-bit extension")

rho4=F(129,1000)
require((Z-9*b).sign()>0, "disjoint special support moment")
require((power(Z,2)-27*power(a,2)).sign()>0, "exclusive probe scale")
require((power(a,2)*Z-27*power(b,3)).sign()>0, "exclusive true-row scale")
require((a*b*b-c*c*Z).sign()>0, "quartic shared/exclusive scale")
require((a*Z*rho4-3*b*b).sign()>0, "quartic tensor bound")
require(4-F(3,2)-9*rho**3-F(3,2)*rho4>0, "multiple-gate fair margin")
require(6-9*rho-(4+F(3,2)*rho4)/4>0, "multiple-gate bounded-bias margin")
print("PASS: exact multiple-gate moments and margins")

require((power(Z,14)*F(680,1000)**7-3**24*5**3*power(b,14)).sign()>0,
        "degree-two probe bound")
require((power(Z,35)*power(a,14)*F(566,1000)**14-3**66*5**9*power(b,49)).sign()>0,
        "degree-three probe bound")
require((a*Z*F(386,1000)-9*b*b).sign()>0, "quartic normalized damping")
require((b-a*F(483,1000)).sign()>0, "degree-two positive pair")
s=F(22,25)
require(6*s*(1-F(566,1000))-F(3,2)*s*s-9*rho**3-F(3,2)*F(386,1000)**3>0,
        "arbitrary reversing mask, higher-degree endpoint")
require(6*s*(1-F(680,1000))-F(3,2)*s*s+9*F(483,1000)**2-F(3,2)*F(386,1000)**2>0,
        "arbitrary reversing mask, quadratic endpoint")
print("PASS: exact arbitrary reversing-mask margins")

P,Q0=F(7861,10000),F(8101,10000)
require((Z*b*b*P-power(a,3)).sign()>0, "bounded-fair cubic probe ratio")
require((power(a,3)*Z*Q0-power(3*b,4)).sign()>0, "bounded-fair two-ordinary ratio")
require(P<F(942,1000)**4 and Q0<F(975,1000)**8,"parity factor caps for I2")
require(Q0**2<F(8691,10000)**3,"degree-two I2 root")
require(P**2/4+F(3,4)*F(8691,10000)<F(807,1000),"degree-two I2 constant")
require(P**3/4+F(3,4)*Q0<F(730,1000),"degree-three I2 constant")
require((power(a,2)*Z*F(166,1000)-power(2*b,3)).sign()>0,"degree-two cubic constant")
require(F(166,1000)**3<F(68,1000)**2 and F(166,1000)<F(742,1000)**6,
        "higher and parity cubic constants")
require((power(Z,21)*power(a,14)*F(472,1000)**7-3**42*5**6*power(b,35)).sign()>0,
        "degree-four cubic probe")
s,M=F(39,50),F(2,5)
rise=6*M*F(98,1000)+9*s*M*F(77,1000)+6*s*M*M*F(114,1000)+F(3,2)*M*M*(F(386,1000)**2-F(386,1000)**3)
require(rise<9*F(483,1000)**2, "degree-two gain absorbs its losses")
print("PASS: exact bounded-fair parity and degree constants")

s=F(57,40)
triangle=18*b*b+9*s*a*(a-2*b)-F(3,2)*s**3*a*a
require((a*Z*F(54,1000)-triangle).sign()>0 and
        (a*Z*F(54,1000)+triangle).sign()>0, "singleton triangle cancellation")
require((power(Z,21)*power(a,14)*F(687,1000)**14-
         3**42*5**6*power(b,35)).sign()>0,
        "higher-degree I3 with unrestricted probe")
s=F(57,40)
rlo,rhi=F(48316,100000),F(484,1000)
cap0=18*s*(1-rlo)-2*s**3
cap1=18*s-36*rlo
require(18*s*(1-rhi)-2*s**3>0 and 18*s-36*rhi>0,"mixed singleton signs")
require(rhi**3<F(337,1000)**2 and (cap0+cap1*F(337,1000))/2<F(514,100),
        "mixed singleton cubic margin")
print("PASS: unrestricted-marginal singleton cancellation constants")

a_w,b_w,M=F(31,20),F(9,10),F(33,100)
rho_lo,rho_hi=F(48316,100000),F(48317,100000)
K=18*b*b+9*b_w*a*a-18*a_w*a*b-F(3,2)*a_w*a_w*b_w*a*a
require((a*Z*F(813,1000)-K).sign()>0 and (a*Z*F(813,1000)+K).sign()>0,
        "role-sensitive singleton triangle")
c0=18*b_w*(1-rho_lo)-3*a_w*b_w*b_w+b_w**3
c1=18*a_w-36*rho_lo
require(18*b_w*(1-rho_hi)-3*a_w*b_w*b_w+b_w**3>0 and 18*a_w-36*rho_hi>0,
        "role-sensitive mixed signs")
require(rho_hi**3<F(336,1000)**2 and
        (F(13161,10000)**4>3) and
        F(13161,20000)*(c0+F(336,1000)*c1)<F(584,100),
        "role-sensitive mixed triangle bound")
require((power(b,16)*power(Z,7)-power(a,23)).sign()>0,"I2 probe energy exponent")
require((power(a,49)*power(Z,15)-power(3*b,64)).sign()>0,"I2 ordinary energy exponent")
require((power(a,329)*power(Z,119)-3**384*5**64*power(b,448)).sign()>0,
        "I3 ordinary energy exponent")
require((power(b,7)*power(Z,7)*F(974,1000)**7-3**6*power(a,14)).sign()>0,
        "degree-one I3 probe weight")
require(F(974,1000)**2<F(949,1000),"higher I3 probe weight")
require((power(a,49)*power(Z,15)-power(3*b,64)).sign()>0,"fourth energy exponent")
require((3*a*a-3*Z).sign()>0 and (15*power(a,3)-F(9,4)*Z*Z).sign()>0
        and (7*a-Z).sign()>0, "binomial escort subgaussian moments")
q_min=1-b_w*M
require(6*(a_w-b_w)**6*(F(18351,100000)*M*M)**2/q_min**3<F(48,10000),
        "positive part clipping")
print("PASS: exact role-sensitive .33 constants")
