# Finite entropy maximization for centrally symmetric inputs

Let U be uniform on the binary cube, and let p be any law invariant
under simultaneous reflection of every bit (no coordinate independence,
pointwise density bound or exchangeability assumption). Consider
integer coordinatewise addition of h independent draws of p.

* For h=4 and every alpha>=5/4, the Renyi-alpha entropy of the sum is
  at most that for U, with equality only at p=U. More precisely this
  holds at and above 1+beta_*, where beta_*>0 is the unique positive
  root of (9/4)^beta+(3/8)^beta=2 (approximately 0.2129653).
* For every h=2^k>=2 there is a positive width, depending only on h
  and not on the binary dimension, for which the same strict result
  holds for orders alpha at or immediately below two. For h=2 it
  holds for all alpha>1.

The range above two does not contradict Gu's unrestricted instability:
the odd-parity perturbations need not be centrally symmetric.
No assertion is made for the non-symmetric part of Gu's conjecture.

## A finite midpoint entropy lemma

Let H be a joint probability array on a finite space times itself,
with a nonnegative Gram decomposition. Equivalently it can be written
as H(x,y)=sum_z lambda_z K_z(x)K_z(y), where K_z are probabilities
and lambda is a probability (normalize columns of the Gram factor).
Let H0 be the common marginal, positive on the states being used.
For every probability mu, generate an auxiliary z by the reference
conditional law H(z|x) after drawing x from mu. Let eta be the new
z law. Given z, draw x and y independently from the new conditional
law of x given z. The result pi has both marginals mu. KL chain
rules, first for the augmented pair and then for one side, imply

  D(pi || H) <= D(eta || lambda)
              + 2 E_eta D(new conditional || K_z)
             = 2 D(mu || H0) - D(eta || lambda).

This is the elementary midpoint gluing mechanism used in Zou, Chen,
Özgür and Wang, arXiv:2610.25041, in their Gaussian self-coupling
work. Our application uses exact finite reference factors, not their
Gaussian cross-covariance comparison. If the map mu -> eta is
injective, the upper bound is strictly below 2 D(mu || H0) for
mu!=H0. For example an invertible square Gram factor and positive
factor column sums give such a map.

## Tilted row reference and recursive coupling

Work in sign notation, which is an invertible affine re-encoding of
the sum. Let Q0=U^{*h} and Z=sum Q0^alpha. Give the h rows the
reference joint law Q proportional to their independent uniform
law times Q0(sum)^(alpha-1), with normalizer Z. This reference
factorizes across bit coordinates; each one-row marginal is U.
Let Q_r be a marginal of r rows for dyadic r dividing h. It is
invariant under row permutations and simultaneous complement.
Split its rows into equal halves. Reflect the second half, producing
a reference H_r with common marginal Q_{r/2}. Suppose every H_r
has a nonnegative Gram factor coordinatewise, hence also on
the full cube by tensor product.

Inductively construct an r-row law Pi_r all of whose rows have
marginal p, invariant under simultaneous complement, with
D(Pi_r || Q_r)<= r D(p||U). Start at r=1. Apply midpoint gluing
to the distribution Pi_{r/2} of a whole row block against H_r,
then reflect the second block back. Both block marginals remain
Pi_{r/2}, since it is complement invariant, and the divergence
against Q_r is at most double the previous divergence. Average
the full law with its simultaneous complement, if necessary,
which preserves all marginals and does not increase divergence
because Q_r is invariant. At r=2 the one-coordinate Gram factor
is invertible whenever alpha>1, so for p!=U the inequality is
strict there, and hence also at the end. To see invertibility,
the one-coordinate pair moment of the original tilted signs is
B=(h A-1)/(h-1), A=E(1-2K/h)^2 for Pr(K=k) proportional to
binom(h,k)^alpha. A strictly decreases in alpha (opposite-order
covariance with log binom), so -1<B<0 for alpha>1. The reflected
pair therefore has strictly positive correlation and a full-rank
nonnegative Cholesky factor.

Write P=p^{*h}, rho for the sum law of Pi_h, and nu=Q0^alpha/Z.
The KL bound implies

  I(Pi_h) - (alpha-1) E_rho log Q0 + log Z <= 0,

where I(Pi_h)=D(Pi_h||p^{tensor h}). Data processing gives
D(rho||P)<=I(Pi_h), so the relative entropy to the positive
(not necessarily normalized) measure dm=P Q0^(alpha-1)/Z
satisfies D(rho||m)<=0. Hölder and the Gibbs variational inequality
give

  log(sum P^alpha / Z) >= (alpha-1)D(rho||nu)-alpha D(rho||m).

For proof, use Gibbs against m with the bounded test
(alpha-1)phi/alpha, then Hölder on int e^{(alpha-1)phi/alpha} dm
relative to nu, and take the supremum over phi. The usual
definition D(rho||m)=int log(d rho / dm) d rho applies even
though m need not have mass one. Domain support is valid since
Pi_h has the prescribed row marginals. This proves the result,
strictly for nonuniform p if the base inequality was strict.

## The finite Gram factors

Use centered signed counts measured in units of 2. In one column
the marginal on r rows is proportional to the fair r-row mass
times the convolution of the centered fair (h-r)-count mass
with the beta power of the centered fair h-count mass, with
beta=alpha-1. After reflecting the second half, if i,j are the
uncentered counts of plus signs in the two halves, the kernel
depends on i-j. Duplicating entries for the actual row configurations
and inserting positive row/column factors preserves nonnegative
Gram decomposability, so it is enough to analyze the count kernel.

For h=r=4, counts i,j are 0,1,2, and the kernel has diagonal
a=6^beta, adjacent b=4^beta, opposite c=1. Reorder the endpoints
first, so the matrix is [[a,c,b],[c,a,b],[b,b,a]].
Its antisymmetric eigenvalue is a-c>0; on the symmetric part
it is PSD precisely when a(a+c)>=2 b^2. The ordinary lower
Cholesky computation in this ordering gives all off-diagonal
entries nonnegative: the only noninitial one is
b(1-c/a)/sqrt(a-c^2/a). The final pivot is allowed to be zero.
This gives the exact beta threshold above. The defining left
side after division is strictly convex in beta, equals 2 at
zero and has derivative log(27/32)<0 there. At beta=1/4 it is
>2, since (9/4)^(1/4)>1224/1000 and (3/8)^(1/4)>782/1000
by raising to the fourth power. Thus beta>=1/4 suffices.
The two-row factor was already handled.

For any fixed dyadic h, at beta=1 the count kernel for each
r is, apart from a positive constant, the Toeplitz matrix
T_{ij}=binom(N,N/2+i-j), N=2h-r, with 0<=i,j<=r/2,
by binomial convolution and reflection symmetry. All the
minors used for the lower Cholesky entries are strictly positive.
Indeed, more generally for any ordered equal-sized row and
column subsets of this matrix the binomial directed network
counts lattice paths of N steps, each step staying at or raising
the height by one. Start heights are the column indices; end
heights are N/2 plus the row indices. Match them in order.
Every individual increment lies in [0,N], and the family taking
all raising steps first is vertex-disjoint: at time t its heights
are min(start+t,end), still in strict order. The
Lindström-Gessel-Viennot determinant therefore counts at least
one such family (non-order-preserving partners cannot give a
vertex-disjoint family). In particular leading principal minors
and the minors with rows 0,...,j-1,i and columns 0,...,j for i>=j
are positive. By the usual Cholesky minor formula (or eliminate
the leading j by j block and take the bordered determinant),
all lower-triangular coefficients are strictly positive. The
count kernels are continuous in beta. All required positive
minors and Cholesky signs persist for beta sufficiently close
to 1; there are only finitely many levels for fixed h.
The positive width is independent of dimension, since the
only subsequent step is tensoring the one-column factor.

## Scope and review

Gu's order-two theorem already applies without symmetry, and
the project handles some small arities/orders without symmetry.
The finite h=4 order-3/2 conclusion here subsumes the earlier
fair complement-odd and bounded Fourier classes only where
those classes are also centrally symmetric; it does not replace
their non-symmetric statements. The Gaussian self-coupling
inequality of Zou et al. is distinct from this finite theorem;
only its midpoint entropy mechanism is used in this proof.
Please review the sign of the half-block reflection, the
normalization of the finite Gibbs/Hölder comparison, and the
count-kernel minors. No independent review or Lean proof yet.

References:
* [Gu, Zero-error communication over adder channels, Conjecture 5.4 and Proposition 3.8](https://arxiv.org/abs/1809.07364).
* [Zou, Chen, Özgür and Wang, A Self-Coupling Gaussian Extremal Inequality for Information-Constrained Optimal Transport with Applications to Rate-Distortion-Perception](https://arxiv.org/abs/2610.25041), midpoint construction in Sections II-A and II-C.
<!-- prior-art-terms: {"queries":["Gu Conjecture 5.4 centrally symmetric binary input Renyi entropy four summands midpoint gluing","Renyi entropy four adder centrally symmetric cube complete positive binomial kernel self coupling Zou Chen Ozgur Wang"],"declarations":[],"constants":[]} -->

## Further rational orders and a sharp limitation of the chosen recursion

The included interval verifier certifies every lower triangular
entry at every dyadic level at these pairs (h,alpha):
(4,3/2), (8,3/2), (16,3/2), (32,8/5), (64,5/3), (128,7/4).
Consequently each is a finite, dimension-uniform entropy theorem
for arbitrary centrally symmetric inputs. These are individual
orders; no assertion for an entire interpolation interval follows
from just these certificates. The one-column entries are positive
sums of integer binomial coefficients to rational powers. Integers
provide outward intervals for their scaled rational powers, and a
directed fixed-point Cholesky carries all roundoff outward. Every
sign decision is an integer comparison.

At alpha=3/2 the same verifier also certifies a negative diagonal
residual in the top Cholesky at h=32,64,128, after all preceding pivots
are strictly positive. Thus these top half-split kernels really
are not PSD (it is not just a failure to find a nonnegative factor
of a PSD matrix). At h=32 a negative pivot persists even after
compression to the reflection-even subspace (basis paired endpoints
and the center). This has a direct KL interpretation: let H be
the normalized reflected reference pair on the two half counts,
and H0 its common marginal. The positive diagonal scalings needed
to normalize H respect reflection, so its conditional Markov kernel
has a negative eigenvalue ell in the even subspace. Since H is
entrywise positive, -1<ell<0 for this eigenvalue, with an even
eigenfunction v of zero H0 mean. Give both marginals the perturbation
mu_eps=(1+eps v) H0. For any coupling pi of these marginals, the
KL dual test t(v(X)+v(Y)) yields

  D(pi || H) >= 2 t eps E_{H0} v^2 - log E_H exp(t(v(X)+v(Y))).

Taking t=eps/(1+ell) gives the lower bound
eps^2 E_{H0}v^2/(1+ell)+O(eps^3), whereas
2D(mu_eps||H0)=eps^2 E_{H0}v^2+O(eps^3).
So the top half-coupling entropy inequality cannot extend at h=32,
alpha=3/2 even if restricted to arbitrary even count marginals.
Such a marginal need not come from a feasible lower-level
construction with prescribed iid input-row margins. Neither this
nor the negative pivots are counterexamples to Gu's conjecture.
