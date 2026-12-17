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

