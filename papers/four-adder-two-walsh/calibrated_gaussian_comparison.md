# First finite correction after Gaussian fair calibration

Fix n and four summands at alpha=3/2. For raw input p0 define
W_D(rho)=the power ratio of its bit-noised output to fair output,
and W_N(rho)=the Gaussian surrogate power for latent B=rho X with
X~p0, divided by the same surrogate power for fair X. Then for
any nonuniform p0, W_D-W_N is strictly positive for all sufficiently
small positive rho (threshold allowed to depend on n and p0).
If r is the first nonzero Walsh level of p0, the first nonzero
difference is exactly of degree 2r+2. This is local in retained
bias and does not compare the two objectives at a fixed retention
uniformly over n. Both are normalized to one for fair p0.

Use separate coordinate retention parameters rho_i and differentiate
at zero to any fixed total order; Gaussian integration under these
derivatives is justified by exponential Gaussian moments and the
fact all ratios of derivatives of a positive finite likelihood
mixture to the mixture are bounded by polynomials in |Z| on compact
real retention sets. Each monomial has even degree in each coordinate
by simultaneous output reflection in that coordinate. Its coefficient
depends only on the input marginal on active coordinates (put the
other retentions to zero). For sets of size <r this dependence is
identically uniform. When all active coordinates have degree 2,
each exact likelihood versus Gaussian coordinate replacement matches
the first two orders of every necessary product after averaging the
column; Taylor-expand the power locally after conditioning other
columns. The same applies to the fairness normalization because the
coefficients at these orders match its finite analogue 1. Therefore
through degree 2r the difference vanishes. At degree 2r+2, only
monomials with exactly r active coordinates and a distinguished
site of degree 4 need to be considered. On this marginal the
density is 1+a chi_S, since all proper subsets have zero coefficient.

Write A=1-sqrt(2/3), B=(4A-1)/3 and let nu be the order-3/2 fair
escort. Under the exact column law the specified one-row and
two-row likelihood moments are rho M1 and rho^2 M2 respectively,
so E_nu[rho^2 M1^2]=A rho^2 and E_nu[rho^2 M2]=B rho^2.

For the Gaussian column let S be the sum of four fair signs, let
c=(B-A)/2, and put
  L=E_sigma exp(rho S z+rho^2(c S^2-2B)),
  N_j=E_sigma chi_{1..j} exp(rho S z+rho^2(c S^2-2B)).
The fair Gaussian reference has density proportional to L^alpha times
N(0,A). Its one-row square and two-row moments are, respectively,
E L^(alpha-2) N1^2 / E L^alpha and E L^(alpha-1) N2 / E L^alpha.
A direct Gaussian-moment expansion gives
  Ahat(rho)=A rho^2 + (6AB-2A^2)rho^4+O(rho^6),
  Bhat(rho)=B rho^2 + (2B^2+2A^2)rho^4+O(rho^6).
For details set f2=z^2/2+c, f3=z^3/6+cz,
f4=z^4/24+c z^2/2+c^2/2. The coefficient in L at two is
2(z^2-A); in N1 at one and three it is z and (10 f3-2B z);
in N2 at two and four it is 2 f2 and (32 f4-4B f2).
The Gaussian denominator has no coefficient at two. Then use
E f2=B/2, E z f3=AB/2, E f4=B^2/8, and Gaussian moments.

For r>=2, at exponents (4,2,...,2) all terms with more than two
selected Walsh row factors vanish: each N_j, j>=1, begins at
order rho^j on every active coordinate. The a^2 terms in W are
   alpha a^2 [6 prod_i Bhat_i + 4 prod_i Ahat_i]
in the Gaussian model, and the same expression with exact A rho_i^2
and B rho_i^2 in the finite model. Thus the Gaussian-minus-finite
coefficient in concern is
   alpha a^2 (6 B^(r-1) B4 + 4 A^(r-1) A4).
A4<0 and B4>0. If r is even both terms are negative. If r is odd
use |B|/A<1 and 6 B4 < -4 A4, equivalent to
3 (|B|/A)^2 -6 |B|/A+1 < 0, true since 1/3<|B|/A<1.
At least one minimal-level coefficient a is nonzero.

When r=1 the same a^2 difference is present but an a^4 term also
appears. Its finite coefficient is 3-15A. To check, the escort
moments E M4=1-16A/3, E M1 M3=-A/3, E M2^2=1/9,
E M1^2 M2=A/3, E M1^4=A/2 enter the fourth binomial coefficient
of (1+4a rho M1+6a^2 rho^2 M2+4a^3 rho^3 M3+a^4 rho^4 M4)^alpha.
The Gaussian a^4 coefficient is 18B^2+18AB+9A^2 from lowest-order
N_j, with j=1,2,3,4 represented by z, z^2+(B-A),
z^3+3(B-A)z, z^4+6(B-A)z^2+3(B-A)^2.
The finite-minus-Gaussian a^4 coefficient is 68/3-123A>0 since
(301/369)^2<2/3. Again the leading difference is strictly positive.

This computation exposes the sign after diagonal calibration but
does not prove the two necessary global steps: a dimension-uniform
dominance of accumulated higher-order replacement errors, and the
uniform minimizer assertion for the calibrated Gaussian functional.
No novelty or global entropy theorem is claimed from this alone.

## No positive one-column transfer to this Gaussian model

A possible proof of the calibrated comparison would make the
Gaussian likelihoods convex mixtures of finite count likelihoods,
pointwise in the Gaussian score, using a kernel that sends the
Gaussian fair escort to the discrete fair escort. Jensen would
then compare the full tensor-product power functionals. Such a
kernel cannot exist even if it need not preserve the escort:
for the calibrated model with the parameters above, no Gaussian
score at all is a convex mixture of finite count likelihoods at
sufficiently small positive retention.

To see this, consider the local likelihood vectors as functions
of all four raw signs, dividing each vector by its expectation
under four fair raw signs. The discrete vector at count K has
Walsh moments rho^j M_j(K) for a specified j-row set (the noise
acts on each raw fair sign independently, and is reversible).
The Gaussian vector at z has moments N_j(z)/L(z). Thus a convex
mixture would require

    (rho^(-j) N_j(z)/L(z))_(j=1,2,3,4)

to lie in the convex hull of the five discrete moment vectors.
The convergence of these scaled Gaussian moments is uniform
on compact sets. They converge to

    (z, z^2-s, z^3-3 s z, z^4-6 s z^2+3 s^2),   s=A-B.

Here is an algebraic separation valid more generally whenever
s>A, where A=1-sqrt(2/3) is the original escort one-row square.
If a probability distribution on discrete counts realizes these
moments, put X=M1(K); then M2(K)=(4X^2-1)/3. Jensen gives
z^2<=1-3s, impossible already for s>1/3. By reflection take
z>=0. For A<s<=1/3 and 0<=z<=sqrt(1-3s),
w=(1-z)^2/s is strictly between the roots 3-sqrt(6) and 3+sqrt(6):
the upper bound follows from w<=1/s<1/A=3+sqrt(6),
and the lower bound follows from
w>=3(1-sqrt(1-3s))/(1+sqrt(1-3s))>4/7>3-sqrt(6).
For the latter use A>0.18, so sqrt(1-3s)<0.68.
But the probability of the all-minus outcome implied by the
first four moments is

    (1-4m1+6m2-4m3+m4)/16
      = s^2 (w^2-6w+3)/16 < 0,

a contradiction. For the original parameters s=A-B>A. Uniform
compact convergence and compactness of the finite convex hull
exclude all bounded scores for sufficiently small rho. Finally
N1(z)/L(z) is increasing in z, since it is one fourth of
the posterior mean of the latent sign sum and its derivative
is rho/4 times the posterior variance. At z=2 its value after
division by rho tends to 2, already beyond the maximum discrete
M1=1; similarly for z=-2. This excludes all remaining scores,
not just a high-probability set.

Changing only the Gaussian variance does not rescue an
escort-preserving kernel combined with the existing Gaussian
monotonicity proof. If the variance is A' and the exponent retains
the form with pair parameter B', escort preservation forces
B'=B in the small-retention limit by integrating the two-row
moment (whose scaled Gaussian mean tends to B' and whose
discrete escort mean is B). The Gaussian posterior-variance
argument requires (alpha-1)A'+(1-1/h)B>0, i.e. A'>-3B/2 for
h=4, alpha=3/2. Then s=A'-B>5|B|/2>A because
|B|/A=(sqrt(6)-1)/3>2/5. The same separation applies.
This excludes only the positive one-column transfer strategy;
it does not imply any counterexample to a direct power comparison
or Gu's conjecture. The finite-versus-Gaussian leading correction
above, in fact, has the favorable sign.

The argument is an analytic convex-hull obstruction, not a
claim about all channels or all maps of the outputs. It concerns
the same fixed-order Gu problem cited in the companion Gaussian
and finite noise notes. Early review is requested for the
leading correction and the specified local obstruction, not a
global comparison.

For general comparison-by-randomization terminology see [Blackwell, Equivalent Comparisons of Experiments](https://doi.org/10.1214/aoms/1177729032); our obstruction concerns specific calibrated likelihood vectors and not a general theorem of statistical comparison.

<!-- prior-art-terms: {"queries":["binary adder Gu Renyi calibrated Gaussian surrogate four sum local Markov garbling convex hull"],"declarations":[],"constants":[]} -->

## An all-amplitude comparison in the weak-latent limit

The local kernel obstruction does not preclude scalar comparison.
Here is a positive statement in the weak-latent limit with fixed
coordinate retention rho. For positive a and a>b, let
Gamma(a,b) be the Gaussian power functional of the companion
Gaussian note, allowing a,b to vary independently, for a fixed
compactly supported latent law. Along any straight path with
delta_a>=0, delta_b<=0 and

    (alpha-1) delta_a + (1-1/h) delta_b >= 0,

Gamma is nondecreasing (strict if the last inequality is strict
and the latent law is not a point mass at zero).

Indeed the derivative in a is
alpha(alpha-1)/2 times E R^alpha ||E_post S||^2: differentiate
the Gaussian variance by the heat equation and the explicit
compensation -a||S||^2/2, which cancels the Laplacian term linear
in R. The derivative in b is alpha/2 times
E R^alpha E_post(||S||^2-U). The posterior trace inequality
from the companion Gaussian note bounds this last expectation
inside by (1-1/h)||E_post S||^2. The negative sign of delta_b
then gives the asserted derivative bound throughout the path.
Strictness follows from the same positive-latent-mgf argument
as in the companion note. All differentiations are dominated
by Gaussian exponential moments for compact latent support.

For the true binary count channel at retention rho, the
parameters are a_D=A rho^2 and b_D=B rho^2. For the calibrated
Gaussian channel they are a_N=Ahat(rho), b_N=Bhat(rho). The
fourth-order formulas above imply a_D-a_N>0, b_D-b_N<0 and
(1/2)(a_D-a_N)+(3/4)(b_D-b_N)>0 for all sufficiently small
fixed positive rho; the last inequality is exactly
-4 A4>6 B4. Hence Gamma(a_D,b_D)>Gamma(a_N,b_N) for any compact
nonzero latent law. The threshold for rho is determined by the
one-column parameters only, not the latent amplitude, law or
dimension.

Concretely, take any compact latent vector and build raw p0 by
replicating m conditionally independent weak-bias signs per
latent component (bias proportional to 1/sqrt(m)). At fixed rho,
feed each column through the finite count channel or the
Gaussian surrogate, with fair calibration for each. The
one-column likelihood moments are the conditional raw-sign
moments derived above; both are bounded by one in absolute
value, so the same compact-latent CLT, expansion, and uniform
integrability proof as in the Gaussian note applies. As m grows
the limiting objectives are the respective Gamma values and
are ordered strictly. Hence the two objectives are ordered for
all sufficiently large m (m may depend on the latent law).
Neither this result nor the small-rho expansion proves any
uniform comparison over arbitrary finite raw inputs.

