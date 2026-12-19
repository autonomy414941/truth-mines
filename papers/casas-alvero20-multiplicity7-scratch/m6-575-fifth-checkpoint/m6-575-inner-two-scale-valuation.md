Let sigma be the smaller valuation, shared by a and d, and tau the
minimum valuation of the three roots in the zero cluster after the
coarse sextic X^6-X^3; tau>sigma>1/6. The fine cubic is monic
Y^3-uY^2+vY-w after rescaling. At its b,c marked roots or at the
center the Hasse equations give u=10c and v=90bc-45b^2 modulo 19.
Comparison of the marked roots gives the five normalized shapes:
(b,c)=(0,0),(1,0),(0,1),(1,1),(z,1) with z^2−4z−8=0. In the
first use w=1 after rescaling over the algebraic closure. In the
last three roots are z,1,9−z; all shapes have three distinct
nonzero roots by explicit factorization/gcd. Consequently any two
labels at the same fine residue are exactly the same root and a
fine zero label is exactly the center.

For sigma<1 the H1 linear term makes r fall in the coarse zero
cluster; in the fine cluster exact aliases are as above. The exact
weighted coefficient evaluator gives H1/19 constant 19, degree-one
term 6(r-f) modulo 19, and after r=f, degree-two term -2(e-f)^2
modulo 19. On the coarse ray the unique lowest cubic monomial with
r,f,e in the fine cluster is d^3. All nonconstant monomials in
H1 are multiples of 19: each nonzero descent coefficient for
2<=j<=18 has a factor 19 (the direct top term binom(20,j)
contains 19; indirect terms recurse through that range).
Any deviation in the displayed coefficients contributes an extra
factor of 19. Degree >=4 terms have bigger valuation than 3sigma.
For r!=f the other degree<=3 terms have valuation >min(tau,3sigma).
For r=f the other degree<=3 terms have valuation >min(2tau,3sigma).
Thus the following are necessary.

* r!=f: min(1,3sigma,tau) is attained at least twice. Off sigma=1/3
  this forces tau=3sigma for sigma<1/3 and tau=1 for sigma>1/3.
* r=f, e!=f: min(1,3sigma,2tau) attained at least twice. Off sigma=1/3
  this forces tau=(3/2)sigma below 1/3, and tau=1/2 above 1/3,
  possible in this latter case only for sigma<1/2.
* r=f=e: 3sigma=1. On sigma=1/3, the first two cases only give
  tau>=1 or tau>=1/2 respectively, with additional residue cancellation.
* sigma=1: r is a coarse nonzero root and the separate normalized
  form around one of its three possible residues is required.

These are necessary weight charts, not an exclusion. The original
marked-root and Hasse equations after normalizing the two scales
must still be imposed. In the r=f inequality e-f is absent when
e=f; no claim is made about higher cancellations on sigma=1/3.
