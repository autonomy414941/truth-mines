# Three iid adders in dimension three throughout Renyi orders (0,2]

This proves a finite three-adder, three-dimensional case of
Gu [Conjecture 5.4](https://arxiv.org/abs/1809.07364), without a
restriction on the common input distribution. It extends the
order-3/2 theorem in the companion three-adder note. The Shannon
and collision endpoints are already known in all dimensions.

Use the notation of the companion note: s_j is the conditional
expected jth elementary symmetric polynomial of the three row
biases, p is the conditional last-column law, and b=(1,3,3,1)/8.
For alpha != 1 let phi(x)=sign(alpha-1) x^alpha,
kappa=2-alpha, m=alpha*|alpha-1|, I=int_(1/8)^(3/8) x^(-kappa) dx,
and C=m I/4. The tangent term at b is -C s_2. We prove the scalar
Bregman bound
sum phi(p_i)-sum phi(b_i)+C s_2 >= (7/18) C s_1^2.

For 0<=kappa<=1, put x=(1-t)b+t p and w=(-3,-1,1,3).
Weighted Cauchy-Schwarz in the integral Taylor remainder gives
at least m s_1^2 times the integral of (1-t)/(sum w_i^2 x_i^kappa).
By Holder the denominator is <=20^(1-kappa)*(3+6t)^kappa:
sum w_i^2=20, sum w_i^2 b_i=3 and sum w_i^2 p_i<=9.
The ratio of this bound to (C/3)s_1^2 is at least
(12/5)*(5/6)^kappa E_kappa[1-t], with density proportional to
(1+2t)^(-kappa) on [0,1]. Pairing t with 1-t, their relative
weight difference is tanh(kappa/2 times the log of their ratio
at kappa=1), at least kappa*(1/2-t) for t<=1/2 by concavity
of tanh. The paired weight sum is decreasing toward the center
by convexity. Hence E_kappa[1-t]>=1/2+kappa/12 by the elementary
increasing-functions covariance inequality applied to squared
distance from the center. The resulting bound
(6/5)*(5/6)^kappa*(1+kappa/6) decreases to 7/6 on [0,1].

For 1<=kappa<=2, symmetrize to pair means u,v with u+v=1/2.
Curvature and Cauchy-Schwarz give odd excess at least
m s_1^2/[4(9 u^kappa+v^kappa)], as the two odd differences
are (s_1+s_3)/8 and (s_1-3s_3)/8. The even excess divided by m
is at least E=(u-1/8)^2*((1/4+u)/3)^(-kappa)
+(v-3/8)^2*((3/4+v)/3)^(-kappa), by Jensen in the integral
remainder (weight 1-t has barycenter 1/3).
Use s_1^2<=min((1+4u)^2,1+16u) from its first moment and
variance. The lower-order scalar verifier bounds I by 64
trapezoids (the integrand is convex), and outward dyadic-root
intervals prove that the odd coefficient plus E divided by that
upper bound on s_1^2 is >=7 I/72. This is the same scalar claim.

For the prefix escort matrix it consequently suffices that
K <= (7/6) T*T, since s_1=3 T r and E s_2=3 K(r,r).
Use the ordered-triple enumeration in the companion note with
cell numerator 7 U_i U_j-6 Q V_ij, and multiply by Q^(alpha-2).
Take prefix weights (1,x,y,gamma*x*y) up to scaling. Reflect a
coordinate to ensure gamma<=1. After absorbing the x,y tilt into
monomials in x^alpha,y^alpha, the cell Q is 3 times a gamma
monomial times 1, gamma+2, or 1+2gamma. The all-equal triple
cells instead lack the factor 3. Treating those cells as if they
had the factor in the denominator merely shrinks a nonnegative
diagonal contribution, so it suffices for the lower matrix.

In the actual verifier the all-equal triple's denominator is
therefore corrected exactly by a numerator factor 3^(2-alpha).
All four leading minors of the full 4-by-4 matrix are checked.
One must not simply set a coordinate to zero: the constant direction
is not in the kernel after the factor 7/6.

For each polynomial coefficient collect terms
c gamma^(m-beta e) (gamma+2)^(-beta a) (1+2gamma)^(-beta b)
3^(beta f), with beta=2-alpha. The integers m,e,a,b,f follow directly
from the triple enumeration. For beta in [0,1] choose the common
minimum exponent gamma^(m_0-beta e_0) (the endpoint valuation
check is part of the verifier). The remaining exponents can be
written as nonnegative integer powers of s=gamma^(1-beta) and
t=gamma^beta. On [1,2] use b'=beta/2 instead, with
s=gamma^(1-b'), t=gamma^b'; the verifier doubles the appropriate
exponents and checks the endpoint valuations up to beta=2.
In either case gamma=st. Verify positivity on the remaining
three-variable boxes, discarding a box only if its interval ranges
exclude the identities s=(st)^(1-b'), t=(st)^b', or the requisite
order between s and t. For the upper-order check use b'=beta.
All powers at interval endpoints are evaluated with outward BigInt
bounds and repeated integer square roots. Each leading minor has at
least one strictly positive coefficient, and the exact arithmetic
verifier confirms 9, 25, 49 and 81 nonzero coefficients.

The scalar inequality and the full matrix inequality imply that
fairing the last coordinate cannot reduce entropy. The arbitrary
two-dimensional bound in the Poisson-binomial note now gives the
claim. Boundary cases follow by continuity.

Reproduce:
- node verify_three_adder_upper_order_quadratic.js
- node verify_three_adder_lower_order_quadratic.js
- node verify_three_adder_lower_order_scalar.js

The arithmetic tests were executed. The upper/lower order 4-by-4
checks visited 110302 and 3577 nodes, respectively. The scalar
lower-order check visited 1289 nodes. The analytic reduction and
implementation are pending independent review.
