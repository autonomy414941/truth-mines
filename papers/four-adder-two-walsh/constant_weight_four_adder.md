# Constant-weight four-adder inputs have a logarithmic entropy deficit

Let P_{n,k} denote the integer coordinatewise sum of four independent
uniform draws from the binary Hamming layer of weight k in dimension n.
Let Q_n denote the corresponding output from uniform cube inputs.
For alpha=3/2 there are absolute constants c>0 and C<infinity such that,
with theta=k/n, all n>=1 and 0<=k<=n satisfy

    H_alpha(P_{n,k}) <= H_alpha(Q_n)
        - c n (theta-1/2)^2 - (1/2) log n + C.

In fact the strict conjectured entropy comparison holds for every
n>=1 and every k, including neighboring layers next to the balanced
layer. The logarithmic deficit is uniform in k. The proof also gives restrictions
on counterexamples among mixtures of layers, not the entire
exchangeable class.

## Exponential rate as a function of the layer weight

Set h=4, Z(lambda)=sum_j binom(h,j)^alpha exp(lambda j), and let
lambda(theta) be the unique finite real number for which the tilted
count law proportional to these summands has mean h theta (use
limits at theta=0,1). Define

    F(theta) =
        (alpha h H(theta) - log Z(lambda) + lambda h theta)/(alpha-1).

Here H(theta) is the Bernoulli Shannon entropy, and F(1/2) is
H_alpha(Q_n)/n. F is continuous on [0,1], symmetric around 1/2,
and smooth inside. Its derivative for theta>1/2 is strictly
negative. Indeed it equals
h[lambda(theta)-alpha log(theta/(1-theta))]/(alpha-1).
At lambda=alpha log(theta/(1-theta)), writing
u=sqrt(theta/(1-theta))>1, the positive-mean-bias assertion
E_lambda j > h theta is exactly positivity of

    -4u^2 + 8u^3 - 24u^5 + 12 sqrt(6) u^6
        - 12 sqrt(6) u^8 + 24u^9 - 8u^11 + 4u^12.

The constant coefficient after substituting u=1+v is zero.
The coefficients of v^1 through v^12 as (rational part, sqrt(6)
part) are

    (72,-24), (468,-156), (1344,-432), (2244,-660),
    (2472,-600), (2016,-324), (1392,-96), (876,-12),
    (464,0), (176,0), (40,0), (4,0).

All are strictly positive because sqrt(6)<3 and the first
coordinate is at least three times the absolute second coordinate.
The variance for lambda=0 is h^2 A/4, with A=1-sqrt(2/3) as in the
companion Gaussian proof. Implicit differentiation of the mean
gives F''(1/2)= -4h(alpha-1/(hA))/(alpha-1)<0. Consequently
F(1/2)-F(theta)>=c1(theta-1/2)^2 uniformly on [0,1], by strict
monotonicity off the center and compactness.

## Exact finite comparison from tilted row counts

For theta=k/n in any fixed compact subinterval of (0,1), generate
four independent product rows with bias theta. Write U for the
event that each row has exactly k ones and V for the event that
the total across all rows is hk. The input conditioned on U is
exactly the four independent constant-weight rows. Given the
column counts Y, the conditional distributions of the row signs
are uniform over the compatible row tuples, independently by
column. Let T denote the alternate reference formed by sampling
independent counts from the lambda(theta) tilted law above,
then making the same conditional choices of compatible rows.
The input likelihood of conditioning on U, given Y, vanishes
outside V. On V the product output power of the independent
theta rows equals the count measure from T times the constant
exp(-(alpha-1)n F(theta)). Thus

    sum_y P_{n,k}(y)^alpha
      = exp(-(alpha-1)n F(theta))
        E_T[ Pr_T(U|Y)^alpha ] / Pr_theta(U)^alpha
      >= exp(-(alpha-1)n F(theta))
        [Pr_T(U)/Pr_theta(U)]^alpha Pr_T(V)^(1-alpha).

The inequality is Jensen restricted to V, using U subset of V.

We show the key all-dimension inequality Pr_T(U)>=Pr_theta(U).
The one-column generating polynomial for T, ignoring normalization
and argument scaling by exp(lambda), is the polarization of

    D(z)=1+8z+6 sqrt(6) z^2+8z^3+z^4.

It is real-rooted with four strictly negative roots. Divide by
z^2 and set u=z+1/z; the two roots in u are
-4 +/- sqrt(18-6 sqrt(6)), both less than -2. Thus the one-column
generating polynomial is real stable by the polarization theorem.
Raising to the nth power preserves real stability and gives the
generating polynomial of all row counts. Each variable has degree
at most n.

Here is the capacity bound used for these counts. For a nonnegative
real stable polynomial P of degree at most n in each variable and
an integer target vector kappa, write
Cap_kappa(P)=inf_{x_i>0} P(x)/prod_i x_i^(kappa_i).
Then its coefficient at kappa is at least this capacity times
the product, over j, of the binomial mean masses
binom(n,kappa_j)(kappa_j/n)^(kappa_j)(1-kappa_j/n)^(n-kappa_j).
To see it, fix positive values for the other variables and
consider the polynomial in the variable being extracted. All
roots are nonpositive, so after normalization at a positive
argument it is the probability generating polynomial of a
sum of n independent Bernoulli variables (padding with zeros
and allowing ones). Tilt to mean kappa_j; this gives the
univariate capacity at the chosen argument. At a support endpoint
the analogous statement follows by taking the tilt to the limit.
If the target is outside the support the capacity is zero.

The mean mass of a sum of n Bernoulli variables with integer
mean k is at least the mean mass of Bin(n,k/n). For a short proof,
under the mean constraint choose a minimizing parameter vector
with the fewest parameters in (0,1). For two fractional parameters
p,q, at fixed p+q the mass at k is affine in pq. If the pair is
unequal, either equalizing it or moving one coordinate to an
endpoint improves the value, or an endpoint keeps the same
value and reduces the number of fractional parameters. Thus all
fractional parameters are equal at the chosen minimizer. After
removing forced zeros and ones, its mass is the binomial mean
mass f(a,b) with a<=k and b<=n-k, where
f(a,b)=binom(a+b,a) a^a b^b/(a+b)^(a+b).
This function is nonincreasing in each argument, since
f(a+1,b)/f(a,b)=(1+1/a)^a/(1+1/(a+b))^(a+b)<=1; use the
continuous endpoint conventions and that (1+1/a)^a increases.
This proves the univariate bound. Partial differentiation and
specialization at zero preserve real stability, so successive
coefficient extractions preserve the bound by taking the
remaining capacity infimum at each step. This proves the
stated multivariate inequality (related to the general
capacity-preserving framework of [Gurvits–Leake](https://arxiv.org/abs/1804.04351)).

For the normalized polynomial of row counts under T,
Cap_{(k,...,k)} is exactly 1: its logarithm after dividing out
the target monomial is log E exp(u dot (rowcounts-target))
>=0 by Jensen, with equality at u=0 since the target is exactly
the mean. The coefficient lower bound is therefore precisely
Pr_theta(U). Substitution above gives the exact finite bound

    H_alpha(P_{n,k}) <= n F(theta) + log Pr_T(V)

for all interior layer weights. Since Pr_T(V)<1 for every
positive n and interior theta, the comparison is strict.
At the endpoints the output is deterministic.

## Logarithmic correction and layer mixtures

Uniformly when theta remains in [epsilon,1-epsilon], one has
Pr_T(V)<=C2 n^(-1/2). This is elementary from Fourier inversion:
the per-column count law has masses bounded below on the whole
count alphabet, so its characteristic-function modulus is at
most exp(-c t^2) near zero and uniformly below one off a fixed
neighborhood of zero in the torus. Integrating its nth power
gives the bound. Together with the quadratic F gap this proves
the stated logarithmic correction on the compact interval.

Choose the compact interval [epsilon,1-epsilon] with epsilon
small enough that h H(epsilon)<F(1/2). Outside it the output
support is at most binom(n,k)^h, so its entropy is bounded by
hn H(theta). This gives a linear strict margin there, absorbing
both c n(theta-1/2)^2 (after reducing c) and the logarithmic
term after enlarging C. This completes the uniform bound.

## Exchangeable mixtures

Let w_k be the input layer probabilities of an arbitrary
permutation-invariant cube law, and let P be its fourfold output.
The contribution to P from four rows in layer k is w_k^4 P_{n,k},
supported on outputs of total 4k. These contributions have
disjoint supports. Thus the theorem gives

    H_alpha(P)-H_alpha(Q_n) <= C - (1/2) log n
             - 2 log sum_k w_k^6 exp(c n (k/n-1/2)^2/2).

In particular it is enough that the order-six Rényi entropy
of the input layer weights is at most (log n)/20 minus a
suitable absolute additive constant. Also any single layer
with mass at least n^(-d), at distance at least C_d sqrt(n log n)
from n/2, forces strict uniform optimality, for a suitable
constant C_d and all large n. This does not cover general
mixtures spread across the central window; the mixed-layer
tuples are not counted in this lower bound.

## Scope and closest inputs

[Gu, Conjecture 5.4](https://arxiv.org/abs/1809.07364) concerns
the arbitrary finite-input all-layer problem; Proposition 3.8
proves its order-two endpoint. [Polyanskiy and Wu, Entropy Under
Additive Bernoulli and Spherical Noises](https://dspace.mit.edu/entities/publication/8aa5fc8c-89ff-4381-88b6-5f6a2b27f522)
compares Shannon entropy under spherical and Bernoulli noise
with addition modulo two, rather than the integer four-adder
power sum. The companion [Gaussian exchangeable
result](gaussian_logconcave_exchangeable.md) assumes a
log-concave density relative to the Gaussian at the
central-limit scale, not a hard arbitrary Hamming layer.
The centered even-n layer itself is centrally symmetric,
so its strict comparison without a deficit rate follows
from the existing symmetric theorem; the uniform neighboring
and displaced layers and the logarithmic deficit are the
aim here. The stable coefficient bound is an exact finite comparison; the
quantitative logarithmic estimate uses only a scalar local bound.
The proof is in a draft, not
independently reviewed or Lean-verified.

<!-- prior-art-terms: {"queries":["Gu Renyi four-adder constant Hamming weight entropy layer logarithmic deficit tilted count local limit"],"declarations":[],"constants":[]} -->

