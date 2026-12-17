# Finite weak-bias product mixtures without replicated blocks

Fix h>=2, 1<alpha<=2 and M>0. Let mu be any law of B in [-delta,delta]^n,
delta<=1/(2h), with norm(B)<=M almost surely. Conditional on B, draw the
independent signs with means B_i. Let W_bin be the h-adder power sum
divided by the fair h-adder power sum. Let W_G be the Gaussian
functional in gaussian_product_mixture_entropy.md at kappa=1, applied to
this same latent B. There are constants c_M,C_M>0 (also depending on h and alpha), independent of n
and mu, such that

    W_bin >= 1 + c_M ||E BB^T||_F^2 - C_M E sum_i B_i^4.

Thus a sufficiently small ratio of the expected coordinate fourth powers
to squared second-moment Frobenius norm implies the finite conjectured
inequality, with arbitrary component counts, coordinate directions and
ambient dimension. It does not show that arbitrary binary laws can be
represented or approximated in this regime. For a covariance of fixed
effective rank and trace bounded below, the criterion applies once
maximum coordinate bias tends to zero.

## Dimension-free replacement

Take h independent latent vectors, denoted together by I. At site i
write S_I for their coordinate sum, T_I for the sum of all pair
products, and d_I for the sum of the h absolute biases there. The exact
fair-conditional likelihood L is the multiaffine polynomial
sum over row subsets of the product of their biases times M_j(K), with
M_0=1. Its constant, linear and quadratic terms are 1, S_I M_1 and
T_I M_2. Replace L at this site by

    L_G = exp(S_I Z + B_0 T_I - A S_I^2/2),

where Z~N(0,A), A=E M_1^2 and B_0=E M_2 under the fair escort. All
columns are independent in every hybrid.

We claim that for up to three tuples I_j, the expected product of
their L-1 values changes by at most C (sum_j d_{I_j})^4 under replacement.
Use Taylor in a common scaling lambda of all biases at that site.
Through degree three the means agree (only B_0 T_I at degree two); the
products of pairs agree (only A S_I S_J at degree two); the product of
three is zero through degree three. For the degree-three terms use
reflection symmetry of K (M_j has parity j) or symmetry of Z.
For the remainder, note that the fourth derivatives in lambda are
bounded in expectation by C (sum_j d_{I_j})^4. In the Gaussian case use
the chain rule for exp(lambda S_I Z + lambda^2(B_0 T_I-A S_I^2/2));
a fourth derivative has total degree at least four in the biases, times
a polynomial in |Z| bounded in Gaussian mean after an exp(C|Z|)
factor, since d_I<=1/2. The finite likelihood derivatives satisfy the
same deterministic bound term by term. Moreover each fourth absolute
moment of L-1 or L_G-1 is at most C d_I^4, by a first derivative bound
or the Gaussian subexponential moments.

Condition on all other column values, and let U be the average
likelihood from all other columns and lambda_I its normalized posterior
latent-tuple law. (Since all binary means are strictly between -1 and 1
and Gaussian likelihoods are positive, U>0.) The new contribution to
the alpha-power functional is U^alpha E(1+Delta)^alpha,
Delta=E_{lambda}(L-1). On the whole domain Delta>=-1, the third-order
Taylor remainder of (1+Delta)^alpha around zero is at most C |Delta|^4:
use the bounded fourth derivative for |Delta|<=1/2, and elementary
growth bounds outside this interval. The first three expected moments
change by at most C E_lambda d_I^4, by expanding posterior replicas
and the preceding bounds. Their two fourth remainders are similarly
at most C E_lambda d_I^4 by Jensen. Hence the conditional error is
at most C U^(alpha-1) int H_I d_I^4 dmu^h, where H_I is the likelihood
from all other columns for a fixed tuple.

Uniformly over the hybrid and tuple, E H_I^2 <= exp(C_M): at each
site the second moment is 1+O(d_I^2) (exact finite polynomial or
Gaussian moment formula); multiply and use sum_i d_I^2<=h^2 M^2.
Since 2(alpha-1)<=2, Cauchy-Schwarz yields E U^(alpha-1) H_I <= C_M,
using E U^2<=C_M from the same bound and Jensen. Summing replacements thus costs
at most C_M sum_i E d_I^4 <= C_M E sum_i B_i^4, since
(sum_{r=1}^h |B_{r,i}|)^4 <= h^3 sum_r |B_{r,i}|^4.
The Gaussian all-columns hybrid is exactly W_G.

## Dimension-free Gaussian deficit

Use the derivative formula and posterior bound in
gaussian_product_mixture_entropy.md, which give

    W_G'(kappa) >= alpha kappa (alpha A-1/h)
                  E_Z R_kappa^alpha ||E_post S||^2,

where S is the total latent vector. Here alpha A-1/h>0 and
||S||<=hM. Put Q=E SS^T and T=Q/||Q||_F when Q is nonzero.
With u=E_post S and Z~N(0,A I), Gaussian integration, or the explicit
Gaussian mgf for each latent tuple, gives

    E_Z <T Z, R_kappa u>
      = A kappa Tr(T E_I[SS^T w_I]),
    w_I = exp(B_0 kappa^2 (||S||^2-sum_r ||B_r||^2)/2).

For 0<=kappa<=1 the positive weight w_I is bounded below by c_M.
Also T is positive semidefinite, so the right side is at least
c_M kappa ||Q||_F. By Cauchy-Schwarz the left side is at most

    (E R_kappa^alpha ||u||^2)^(1/2)
    (E R_kappa^(2-alpha) ||T Z||^2)^(1/2).

The second factor is uniformly bounded in n and mu: by Cauchy-Schwarz,
its squared value is bounded by
(E R_kappa^(4-2alpha))^(1/2) (E ||TZ||^4)^(1/2). The first term is
bounded by Jensen or Lyapunov from the uniformly bounded second moment
of R_kappa (the Gaussian mgf and norm(B)<=M), and E||TZ||^4<=3 A^2 since
||T||_F=1. Therefore the first factor squared is bounded below by
c_M kappa^2 ||Q||_F^2. Integrate the derivative from 0 to 1.
Finally Q=h E BB^T+h(h-1) (E B)(E B)^T, hence
||Q||_F^2>=h^2 ||E BB^T||_F^2 by positivity of the cross trace.
The zero-Q case means B=0 and is immediate.

## Growing-rank example and scope

Take n a power of two and choose k distinct normalized Walsh-Hadamard
rows in R^n. Draw B uniformly from these rows and their negatives,
each scaled by a fixed positive M. Then the second-moment matrix is
M^2/k times the projection on their span. The ratio of the fourth-power
error quantity to the squared Frobenius norm is k/n. In particular any
k=o(n) eventually satisfies the finite bound, even with k tending to
infinity; no fixed latent rank or block decomposition is required.

[Gu's Proposition 3.8 and Conjecture 5.4](https://arxiv.org/abs/1809.07364)
give the finite order-two result and ask for the unrestricted interior
orders. The [Gaussian limit proof in this draft](gaussian_product_mixture_entropy.md)
is the source of the Gaussian derivative comparison; it assumes a
replicated-block model for passage to the finite cube. The new argument
is the fourth-order, dimension-uniform finite replacement and Gaussian
deficit. It does not rely on the false signed comparison. Independent
mathematical review is requested for these two bounds; the proof is
analytic, not Lean-verified.

<!-- prior-art-terms: {"queries":["finite weak biases product mixture binary adder Gu Renyi Lindeberg Gaussian replacement fourth powers"],"declarations":[],"constants":[]} -->

## An all-input strong-noise window at order 3/2

For h=4 and alpha=3/2 there is an absolute c>0 with the following
finite-input consequence of the preceding estimates. Let p0 be
any law on the n-cube. Independently flip each sign with probability
(1-rho)/2, and let p be the resulting law. If

    0 <= rho <= c sqrt(log(n+1)/n),

the ordinary four-summand entropy of p is at most the uniform value,
strictly unless p is uniform. This concerns the strongly noised
input, not monotonicity in rho or the unnoised conjecture. In
particular it does not conflict with the specified-block
flattening counterexample.

More generally, fix M and use any latent law with ||B||_2<=M.
At this order the theorem requires no rank, mean, or nondegeneracy
condition: sufficiently small maximum coordinate bias, depending
only on M, suffices. A quantitative version is that
max_i |B_i|<=1/8 and

    E sum_i B_i^4 < c0 exp(-122 M^2)

suffice, for an absolute c0>0. Neither constant is optimized.

### The diffuse case is near uniform, not an obstruction

Let f be the density of the input mixture with respect to the fair
cube, Q=E BB^T, and q=||Q||_F. Use two independent latent draws B,B'.
Averaging over the fair cube gives the exact identity

    1+||f-1||_2^2 = E_{B,B'} prod_i (1+B_i B'_i).

The product is bounded by exp(B dot B'). The bounded Taylor bound
exp(x)<=1+x+exp(M^2)x^2/2 for |x|<=M^2 gives

    ||f-1||_2^2 <= ||E B||_2^2 + exp(M^2) q^2/2
                <= q + exp(M^2) q^2/2.

For the last step use Q >= (E B)(E B)^T in positive-semidefinite
order and the monotonicity of squared Frobenius norm on that cone.
Choose an absolute eta>0 such that eta+eta^2/2 <= (39/500)^2.
If q<=eta exp(-M^2/2) the [unrestricted L2-neighborhood
result](README.md#uniform-l2-neighborhood-with-no-density-or-marginal-bound)
already supplies the strict finite conclusion, whenever f is not
identically one. In the other case q^2>eta^2 exp(-M^2).

### Tracking dependence on M

In the replacement proof, for the finite column likelihood L and
d_I<=1/2, one has |L-1|<=2d_I and |E(L-1)|<=d_I^2 by the missing
mean-linear term and the elementary symmetric coefficient sums.
Hence E L^2<=1+6d_I^2. The Gaussian replacement has second moment
exp(2B_0 T_I+A S_I^2)<=exp(2d_I^2). Thus E H_I^2 <= exp(96 M^2)
for all hybrids, and E U^2 satisfies the same bound. The proof of
the replacement estimate can therefore use C_M=C exp(96 M^2)
with an absolute C at this fixed arity and order. The single-site
Taylor constants depend only on h and alpha, not on M.

For the Gaussian lower bound, ||S||^2+sum ||B_r||^2<=20 M^2, so
exp(-10M^2)<=w_I<=exp(10M^2) for kappa in [0,1]. Also E R_kappa<=
exp(10M^2) by the same Gaussian mgf. In the displayed
Cauchy-Schwarz argument, the second factor squared is at most
sqrt(3) A exp(5M^2), since alpha=3/2. Squaring the first-moment
test and integrating the Gaussian derivative supplies
c_M >= c' exp(-25M^2) with an absolute c'>0. Therefore outside the
L2 ball the proved lower bound on W_bin-1 is positive provided

    C exp(96M^2) E sum_i B_i^4 < c' eta^2 exp(-26M^2),

as claimed.

For independent sign noise on an arbitrary p0, take B=rho X with
X~p0; then M^2=n rho^2 and E sum_i B_i^4=n rho^4. For sufficiently
small absolute beta>0, setting rho^2<=beta log(n+1)/n gives

    n rho^4 exp(122 n rho^2)
      <= beta^2 log(n+1)^2 (n+1)^(122 beta)/n < c0

uniformly for all integers n>=1. Indeed the expression after dividing
by beta^2 is uniformly bounded for beta<=1/244. Decrease beta also
to ensure rho<=1/8. This proves the stated window. The same
substitution permits coordinate-dependent retention factors,
with M^2 equal to their sum of squares and fourth error their
sum of fourth powers.

The small-L2 proof alone guarantees a retention window c/sqrt(n)
by its uniform envelope on B dot B'; this combination gives the
logarithmic improvement. We are not asserting an optimal noise
threshold or using a monotonicity hypothesis beyond the proved
window. The Gaussian and L2 inputs are separate results in this
draft; the stitching and quantitative bound are analytic and
await independent review.

<!-- prior-art-terms: {"queries":["Gu binary adder Renyi finite entropy four summands strong noise sqrt log n retention input"],"declarations":[],"constants":[]} -->

## Constant-retention noise for low second-moment rank

At order 3/2 and arity four, let X have an arbitrary law p0 on the
n-cube, and put Q0=E XX^T and r=rank Q0. There is an absolute c>0
such that the input obtained by independent sign noise with retention
rho satisfies the uniform four-summand Rényi upper bound whenever

    0 < rho <= 1/8  and  r/n + rho^2 < c.

The bound is strict unless the noised input is uniform. In fact the
proof works if a subspace of dimension r carries a fixed positive
fraction of the trace of Q0, with the constant allowed to depend on
that fraction. Thus for families with r=o(n), the theorem gives a
small but fixed positive retention independent of n. No symmetry or
mixture-size assumption applies to p0. This does not cover arbitrary
full-rank p0 at constant retention.

### Relative replacement without a total energy bound

Assume only that |B_i|<=delta_i<=1/(2h), uniformly over latent vectors.
The one-column Taylor comparison above, conditional on the other
column likelihoods, yields an additive error at most C delta_i^4 U^alpha.
Moreover both conditional power expectations divided by U^alpha
are at least an absolute positive constant. In the binary case,
each likelihood is at least prod_r (1-|B_{r,i}|)>=1/2. In the
Gaussian case, its exact first moment is exp(B_0 T_I), uniformly
bounded below because d_I<=1/2. Jensen then lower-bounds the
alpha-power expectation after averaging the posterior. Therefore
the two unconditional hybrid expectations differ by at most
C delta_i^4 times their minimum, after integrating over the other
columns. Telescoping the logarithms gives

    |log W_bin - log W_G| <= C sum_i delta_i^4.

This uses no uniform bound on ||B||_2. Constants depend on h,alpha
only (here h=4, alpha=3/2).

### Gaussian spectral deficit

Let m=E B, Q=E BB^T, and let lambda_j denote the eigenvalues of Q.
Write R=R_1 for the Gaussian likelihood and Z~N(0,A I).
Testing Hölder duality with exp(t dot Z) and integrating the
Gaussian gives, by Jensen over the latent rows,

    (log W_G)/alpha >= B_0 choose(h,2) ||m||^2
                         + A h m dot t - A ||t||^2/(2(alpha-1)).

At t=(alpha-1)h m this is h^2(alpha A-1/h)||m||^2/2,
strictly positive unless m=0. Here
B_0=(h A-1)/(h-1) and alpha A>1/h, as established in the Gaussian note.

For detection of the second moments, let q=alpha/(alpha-1) be the
conjugate exponent and take the dual test exp(Z^T H Z/2), where
H is positive semidefinite and commutes with Q. Write x_j for the
eigenvalues of A H, restricted to [0,1/(2q)]. An exact Gaussian
integration followed by Jensen over the latent rows gives

    (log W_G)/alpha >= B_0 choose(h,2)||m||^2
        + sum_j f(x_j) + (A/2) Tr(((I-AH)^(-1)-I) E SS^T),

    f(x) = log(1-q x)/(2q) - log(1-x)/2.

The determinant terms are exactly the moments of the quadratic
dual test. Since for independent rows E SS^T=h Q+h(h-1) m m^T,
the trace in the last term is at least h sum_j lambda_j x_j.
Also f'(x)=-(q-1)x/[2(1-x)(1-qx)]>=-2q x and f(0)=0,
so f(x)>=-q x^2. Take
x_j=min(A h lambda_j/(4q),1/(2q)). The net contribution of mode j
is at least A h lambda_j x_j/4 >= c1 min(lambda_j^2,lambda_j).
Combining the resulting bound with the linear-test bound, giving
the quadratic test sufficiently small fixed weight to absorb its
negative ||m||^2 term, yields

    log W_G >= c2 (||m||^2 + sum_j min(lambda_j^2,lambda_j)).

This bound handles total energy growing with dimension.

### Conclude the finite spectral criterion

For the independently noised input, use B=rho X, so Q=rho^2 Q0,
and the relative replacement error is at most C n rho^4. Since
sum_j lambda_j=n rho^2, Cauchy-Schwarz gives

    sum_j min(lambda_j^2,lambda_j)
       >= sum_j lambda_j^2/(1+lambda_j)
       >= (n rho^2)^2 / (r+n rho^2).

The ratio of this lower bound to n rho^4 is n/(r+n rho^2).
Thus the strict desired comparison follows whenever r/n+rho^2
is small enough. If r eigenvalues instead carry at least theta of
the trace, the same argument restricted to those eigenvalues
gives at least theta^2 (n rho^2)^2/(r+n rho^2).
More generally the displayed Gaussian deficit and relative error
give a finite sufficient condition in terms of arbitrary latent
coordinate bounds, mean and eigenvalues, without a rank cutoff.

The spectral proof lifts the allowed retention from the general
strong-noise window to a constant on this subclass only. It does
not show that pairwise-independent or arbitrary full-rank inputs
satisfy the same constant-noise window; in that case the diagonal
second-moment signal can be comparable to the replacement error
even for uniform input. No sign for the difference is asserted
from this method then. This analytic addition awaits independent
review.

<!-- prior-art-terms: {"queries":["binary adder Renyi Gu noisy inputs finite low rank second moment Gaussian spectral deficit"],"declarations":[],"constants":[]} -->

