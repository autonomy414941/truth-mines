# The full conjectured Rényi range in a weak-bias Gaussian limit

Fix h>=2 and finite d. Let a latent random vector X in R^d have
compact support and not be almost surely zero. For fixed kappa>0, form
a binary input on dm coordinates by sampling one copy of X and then
drawing m conditionally independent signs of mean kappa X_j/sqrt(m)
in each block j, with conditional independence across all blocks.
For every fixed 1<alpha<=2, the sum of h iid such inputs has strictly
lower Rényi-alpha entropy than the all-uniform input for all
sufficiently large m. There is no bound on the latent energy, dimension
d, or complexity of the law of X in this theorem; the sufficient m
does depend on these and on alpha and kappa. The theorem is not for
arbitrary finite inputs. The argument also covers 0<alpha<1, where
the corresponding finite-input result is already available generally.

## Column parameters

Let nu_alpha(k) be proportional to binom(h,k)^alpha, and M_j(k)
the product moment of j distinct signs under the fair h-row law
conditioned on count k. Put A=E_nu M_1^2 and B=E_nu M_2.
Then A=4 Var_nu(K)/h^2, and B=(hA-1)/(h-1) by exchangeability.
As alpha grows, Var_nu(K) strictly decreases: its derivative is the
covariance of (K-h/2)^2 with log binom(h,K), strictly negative by
opposite ordering. So B<0 for alpha>1, B>0 for alpha<1. Also B<A.

We need the stronger signed statement alpha A-1/h >0 for 1<alpha<=2
and <0 for 0<alpha<1. Here is a direct proof. The birth/death chain
with rates (h-k)^alpha and k^alpha is in detailed balance under
nu_alpha. Applying its generator to (k-h/2)^2 and using reflection gives
E[(K-h/2)(K^alpha-(h-K)^alpha)]=E[(h-K)^alpha].
For 1<alpha<=2 the derivative of x^alpha-(h-x)^alpha is at most
2 alpha (h/2)^(alpha-1), by concavity of u^(alpha-1). Strict Jensen
on the right gives E[(h-K)^alpha]>(h/2)^alpha. Hence
Var(K)>h/(4 alpha). For 0<alpha<1 the derivative lower bound and strict
Jensen reverse these inequalities. At the endpoints use one-sided
derivatives, or integrate the pointwise derivative on (0,h).

## Gaussian functional and its monotonicity

Draw X_1,...,X_h iid from the latent law, and set S=sum X_i,
U=sum ||X_i||^2. For Z~N(0,A I_d), define

R_kappa(Z) = E_X exp[kappa S dot Z
       + kappa^2 (B-A)||S||^2/2 - kappa^2 B U/2],
W(kappa) = E_Z R_kappa(Z)^alpha.

For fixed Z the tilted posterior of the h latent rows is of the form
iid modified prior times exp[-c ||S||^2], with c=kappa^2(A-B)/2
nonnegative. The linear tilt in S and the term involving U are absorbed
into identical row priors. For any such posterior, we claim

  Tr Cov_post(S) <= sum_i Tr Cov_post(X_i).

Indeed take two independent posterior replicas and condition on each
row's unordered pair of values. Equivalently one may sample two
replicas from the original independent row prior, average over all
pair swaps, then multiply by both posterior weights. Conditional on
the unordered pairs, the assignment signs epsilon_i would be
independent fair signs before the penalty is applied. Their latent
sums differ by T=sum_i epsilon_i d_i, where d_i is the difference
of the two values in pair i. Since the sum of both replicas' sums
is fixed, the joint penalty on the assignments is exp(-c||T||^2/2).
This decreasing tilt can only lower E||T||^2 from sum_i ||d_i||^2;
use the covariance sign for a variable and its decreasing function.
Average over the unordered pairs under the posterior law, and divide
the squared replica-difference identity by two to obtain the claim.
Because the posterior is exchangeable, it follows that

  E_post(||S||^2-U) <= (1-1/h) ||E_post S||^2.

Differentiate W and use Gaussian integration by parts on Z. Directly,

 W'(kappa) = alpha kappa E_Z R_kappa^alpha
      [ B E_post(||S||^2-U) + (alpha-1) A ||E_post S||^2 ].

Compact latent support justifies both steps: the integrands and their
derivatives are dominated by a constant times exp(C||Z||), including
when negative powers of R appear. The displayed posterior inequality
and the sign of B give a lower bound for alpha>1 and an upper bound
for alpha<1, replacing the bracket by

  [B(1-1/h)+(alpha-1)A] ||E_post S||^2
      = (alpha A-1/h) ||E_post S||^2.

This proves the indicated monotonic direction over the full order
range. If kappa>0 and the latent X is not almost surely zero,
E_post S cannot vanish for all Z: it is proportional to the gradient
of the logarithm of the mgf of a positively reweighted latent sum
law. If identically zero, its mgf is constant and S=0 almost surely,
which forces X=0 almost surely by independence. By continuity and
full Gaussian support the squared mean has positive weighted
expectation. Thus monotonicity is strict for kappa>0 in the indicated
open/nonunit order ranges, starting with W(0)=1.
Non-strict monotonicity of the Gaussian functional extends to every
latent probability law by compact truncation and monotone
convergence of the unnormalized likelihood, then taking the
normalizing masses to one; the value can be infinite.

## Finite weak-bias inputs converge to this functional

Given the latent rows and a single output count k in block j, the
likelihood relative to the fair reference is

1 + (kappa/sqrt(m)) S_j M_1(k)
 + (kappa^2/m) [sum_{a<b} X_{a,j} X_{b,j}] M_2(k)
 + O(m^-3/2),

uniformly in the observations and latent tuples by compactness.
Take logs and sum over all m columns per block under nu_alpha.
The CLT for the centered M_1 sums gives independent N(0,A)
coordinates, and the LLN gives the M_2 and M_1^2 terms. Thus
the log likelihood converges to the exponent defining R_kappa,
uniformly as a function of the latent tuple on its compact support
once the finitely many empirical coefficient variables converge.
More explicitly this is a continuous map of these variables, with
a uniform vanishing remainder. Integrate over the latent law.
A uniform bound exp(C(1+norm of the vector of normalized M_1 sums))
and Hoeffding's exponential-moment bound give uniform integrability
after taking the alpha power. The Rényi power ratio relative to the
fair output is therefore convergent to W(kappa). For fixed nonzero
kappa and nonzero latent law, the strict limiting gap implies the
strict finite inequality for all sufficiently large m.

This result does not exclude the failure of unconditional
one-coordinate flattening or of gauge convexity. The displayed
derivative scales all weak biases simultaneously and assumes the
particular Gaussian likelihood of product-mixture inputs. It is
not a variation in arbitrary central-symmetric binary input laws
and does not establish Gu's conjecture for arbitrary inputs.

Gu, arXiv:1809.07364, Proposition 3.8 gives the full finite order-two
endpoint. The full finite lower-order range is established separately.
The near-two results elsewhere in this draft apply to actual finite
inputs under other restrictions. This note instead covers the entire
conjectured upper order range for asymptotic weak-bias mixtures, with
a sufficient dimension depending on the latent law. It awaits
independent review and is not formally verified.

## Arbitrary latent laws and convergent latent sequences (upper orders)

The upper-order conclusion needs no compact support if large latent
biases are clipped to valid sign means: define the conditional mean
as the clipping of kappa X_j/sqrt(m) to [-1,1]. More generally let
the latent distribution depend on m and converge weakly to an
arbitrary probability law mu, other than the point mass at zero.

First, strict Gaussian monotonicity also holds for arbitrary mu
on the upper side, beginning at W(0)=1. It suffices to treat the
case W(kappa0)<infinity for a fixed kappa0>0. Monotonicity shown
by compact truncation implies finiteness throughout [0,kappa0].
At each positive kappa there, R_kappa is the mgf of a positive
measure on S evaluated at kappa Z. Its finite domain is convex
by Hölder and is full Lebesgue measure by the assumed finiteness
of W and full Gaussian density. Thus that domain is all of R^d
(every point lies in a simplex whose vertices are in the domain).
The mgf is smooth: multiplying by a fixed moment is dominated by
a finite sum of nearby exponential moments. Consequently both
R_kappa and the posterior mean of S for compact truncations
converge to their actual values at every Z. The compact-case
integral of the nonnegative lower bound for W' over
[kappa0/2,kappa0] passes to a lower bound by Fatou. It is strictly
positive: the mgf gradient is not identically zero at each kappa
unless the positively reweighted law of S is concentrated at
zero, which would force the original iid X_i to be constant
zero by independence. This proves W(kappa0)>1.

For the finite binary result, retain only the nonnegative output
likelihood terms in which every one of the h latent vectors
lies in a fixed closed ball, with boundary of zero limiting mass.
The restricted subprobability laws converge weakly on this compact
set. The weak-bias expansion is uniform over its h-fold power and
the limiting likelihood function is continuous in the latent tuple,
uniformly when the finite vector of empirical coefficient variables
stays in a compact set. Thus the same CLT argument applies with
unnormalized truncated laws. By the positivity of all likelihoods
and alpha>1,

liminf_m W_m >= mu(ball)^{h alpha} W_Gauss(mu conditioned on ball).

Let the radius increase through continuity radii and use monotone
convergence of the unnormalized likelihood. This proves
liminf_m W_m>= W_Gauss(mu)>1, and hence the eventual strict finite
entropy inequality. The argument does not cover collapse to the
point mass at zero or a latent sequence with no weak limit; nor
does it cover unrelated binary dependence structures.
<!-- prior-art-terms: {"queries":["Gu Renyi entropy binary vector sums Gaussian weak bias product mixtures two replica posterior covariance","Renyi adder channels Gaussian limit product mixture latent vector binary iid convex tilt correlation"],"declarations":[],"constants":[]} -->
