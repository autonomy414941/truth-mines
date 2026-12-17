# Log-concave exchangeable inputs in the weak Hamming-weight limit

Let h>=2 and 1<alpha<=2. Let f be a nonconstant nonnegative
log-concave density relative to the standard Gaussian measure on
the line (integral one). For each sufficiently large m define the
binary law with density relative to the uniform law proportional to

    f((sigma_1+...+sigma_m)/sqrt(m)).

For all sufficiently large m, the integer sum of h iid vectors
of this law has strictly smaller Renyi-alpha entropy than the sum
of h iid uniform vectors. This is a distinct exchangeable class
from positive mixtures of weakly biased product laws. It neither
settles all exchangeable finite inputs nor Gu's conjecture.

Use A, B and nu_alpha of the preceding Gaussian product-mixture note:
A=E_nu M_1^2, B=E_nu M_2, B<0, and alpha A>1/h.
Define independent random objects Z~N(0,A) and a centered Gaussian
row vector Y of covariance tau(I-J/h), tau=1-B, where J is the all-ones
matrix. Thus sum_i Y_i=0, the diagonal covariance is 1-A and the
off-diagonal covariance is B-A. The Gaussian power ratio is

    W(f)=E_Z [ R_f(Z)^alpha ],
    R_f(z)=E_Y prod_i f(z+Y_i).

## A one-dimensional OU proof

Set f_t=T_t f, the Ornstein-Uhlenbeck Gaussian-preserving semigroup.
It is positive and smooth for t>0, and log-concave by Prékopa's
theorem, since Gaussian convolution and scaling preserve log-concavity.
Write ell(x)=f_t'(x)/f_t(x). Conditional on z, tilt the Y density
by prod_i f_t(z+Y_i), and write X_i=z+Y_i. The posterior of the
X_i is the law of iid variables with density proportional to
g_t(x)=f_t(x) phi_tau(x), conditioned on their sum being h z.
For h>=3 the (X_i,X_j) density is proportional to

    g_t(x) g_t(y) g_t^{*(h-2)}(hz-x-y).

The last factor is log-concave in its argument. For x_2>x_1,
the ratio of the conditional densities of y at x_2 vs x_1
is nonincreasing in y by the decreasing secant slopes of the
log of that factor. This implies stochastic order: the conditional
law of X_j is stochastically nonincreasing in X_i (use the single
crossing of two densities). The same statement for h=2 follows
from the deterministic relation X_j=hz-X_i. Thus the same monotone
score ell on distinct coordinates has nonpositive covariance:
as ell is nonincreasing, its conditional expectation in row j
is nondecreasing in row i, and the two scalar functions have
opposite ordering. In particular,

 E_post sum_{i!=j} ell(X_i)ell(X_j)
       <= (1-1/h)(E_post sum_i ell(X_i))^2.

The OU generator on each row is partial_x^2-x partial_x. Apply it
to the product and use Gaussian integration by parts in Y with the
above diagonal and off-diagonal covariances; this yields

 partial_t R_t = A partial_z^2 R_t - z partial_z R_t
         - B R_t E_post sum_{i!=j} ell(X_i)ell(X_j).

An integration by parts in Z~N(0,A) now yields

 partial_t W(f_t) = -alpha E R_t^alpha [
       (alpha-1)A(E_post sum_i ell(X_i))^2
       + B E_post sum_{i!=j} ell(X_i)ell(X_j)
     ].

The bracket is at least (alpha A-1/h)(E_post sum_i ell(X_i))^2
by B<0 and the covariance inequality. Hence W(f_t) is
nonincreasing, and its limit as t tends to infinity is W(1)=1.
If f is nonconstant, then R_t cannot be constant for a finite
positive t: a constant would make the h-fold convolution of
g_t a Gaussian proportional to phi_{h tau}. The continuous
characteristic-function hth root forces normalized g_t to be
phi_tau, and normalization then makes f_t=1. The OU semigroup
is injective on L^2 of the standard Gaussian, by its nonzero
Hermite eigenvalues. Therefore R_t' is nonzero on an open set
and the differential inequality is strict for t>0. Thus W(f)>1.

Justifications of differentiation: every such f has an upper
affine bound on log f (take a supporting line at an interior
point of its interval support). Consequently f_t and its first
two spatial derivatives have an upper bound by a polynomial
times exp(C|x|) on t-intervals bounded away from zero, by
differentiating the Gaussian kernel. Integrating f on a positive
subinterval gives a lower bound log f_t>=-C(1+x^2).
Concavity gives |ell(x)|<=C'(1+|x|) by the two chords to
x plus or minus (1+|x|). These bounds justify the conditional
Gaussian integration by parts and the ordinary derivatives.
In the second integration by parts, the potentially negative
power in R_t^{alpha-2}(R_t')^2 is harmless: Cauchy-Schwarz gives
an upper bound by R_t^{alpha-1} times the conditional expectation
of the product weight times the square of the sum of scores.
Thus all integrals and boundary terms are controlled by polynomial
times linear-exponential bounds against Gaussians. The same upper
bound on f dominates the t-down-to-zero and t-up-to-infinity
limits; at finite support endpoints any discontinuities occur
at a Gaussian-null set. This also gives the L^2 condition for
injectivity.

## Return to finite Hamming-weight inputs

Under the fair reference conditioned on the m output counts, the
h-row sign tuples in distinct columns are independent. Write
Z_m=m^(-1/2) sum_l M_1(K_l) and let Y_m be the vector of scaled
row sign sums minus Z_m in every row. Under the product count
tilt nu_alpha, Z_m converges to N(0,A). Given the counts, the
Y_m are sums of uniformly bounded centered column increments;
the empirical conditional covariance converges to
tau(I-J/h), by the LLN on the finite count alphabet. Thus the
conditional CLT gives the above Gaussian residual law along
almost every infinite count sequence.

For any fixed such sequence and any z_m tending to z, the
conditional expectation of prod_i f(z_m+Y_{m,i}) converges
to R_f(z). Weak convergence is sufficient on bounded regions:
the discontinuities of f are only at interval-support endpoints
and each limiting residual has nonzero variance. Uniform
integrability follows from the affine upper bound on log f
and Hoeffding's inequality for the conditional centered sums.
The same argument gives continuity of R_f and uniform convergence
on compact sets in z by the sequential compactness criterion.
Consequently the actual conditional likelihood R_{f,m}(Z_m)
converges in distribution to R_f(Z), and its alpha power is
uniformly integrable by the exponential upper bound in |Z_m|.
The finite normalization of the density tends to one by the
unconditioned CLT and uniform exponential-moment control.
Therefore the finite power ratio converges to W(f)>1. This
proves the eventual strict entropy comparison, not a claim for
every finite m.

References: the conditioning argument uses the classical
log-concavity preservation under convolution
(Prékopa, On logarithmic concave measures and functions, 1973,
https://acta.bibl.u-szeged.hu/14411/); the OU/Hermite and Gaussian integration
identities are standard and were used in their displayed forms.
This is an analytic argument awaiting independent review.
<!-- prior-art-terms: {"queries":["Gu Renyi entropy binary vector sums log concave Hamming weight Gaussian limit Ornstein Uhlenbeck","Gaussian weighted convolution Renyi adder exchangeable logconcave relative Gaussian conditional scores Ornstein Uhlenbeck"],"declarations":[],"constants":[]} -->
