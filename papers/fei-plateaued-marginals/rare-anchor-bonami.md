# A near-product obstruction to all affine conditional Bonami tests

## Claim and scope

For arbitrarily large n there are probability laws P on Boolean frequency
cubes with dyadic-square atoms, nonnegative characteristic function, vanishing
relative entropy from the product of their own marginals, and H(P)/I(P) tending
to infinity, where I(P) is expected Hamming weight. No tensor power of P is a
Boolean Fourier-square law. Nevertheless every tensor power obeys both affine
absolute tests in the companion note and the affine conditional Bonami test below.
This is a limit on these tests, not a counterexample to FEI. In particular it
does not address the simultaneous signs or the paired Fourier amplitudes used
in physical-coordinate restriction (see Lemmas 2.2–2.4 of [A New Bound for
the Fourier-Entropy-Influence Conjecture](https://doi.org/10.1007/s00493-024-00133-z)).

## The necessary test

For an affine cell C of codimension k>=1 with probability mu>0, let J be
any set of original coordinates projecting C bijectively onto its free
cube. For 0<=t<=1, the test is

    E[t^|S_J| | S in C] <= (4^(k-1) mu)^((1-t)/(1+t)).

For Boolean f, project to the cell by averaging 2^k signed translations.
Choose the frequency representative of the cell that vanishes on J, and
then express the result as a function g of the J Fourier coordinates
(equivalently evaluate it with the other physical coordinates fixed).
The Fourier coefficients are the selected coefficients without merging.
The values of g lie in 2^(1-k) Z and E g^2=mu. Bonami gives
||T_sqrt(t) g||_2<=||g||_(1+t), while
E |g|^(1+t)<=2^((k-1)(1-t)) mu. Squaring and dividing by mu proves the test.

## Two rounded payloads

Set eps=1000 ln(n)/n, let q be the product Bernoulli(eps) law, and choose
dyadic beta=2^(-J0) with eta=2^n beta^2 comparable to n^(-2).
Take lambda=4^(-j) comparable to n^(-2), let K=floor(n/3),
and use a DC buffer gamma=2^(-floor(n/200)) and reserve
zeta=2^(-floor(n/100)). For total mass M equal to 1 or 1-lambda, the
unrounded target is (M-eta-gamma-zeta)q + eta U + gamma delta_0.
Truncate the nonuniform q term at degree floor(n/32).
Round down the square roots of the resulting nonuniform term (including
the DC buffer) on the 2^(-K) grid. Add amplitude beta everywhere except
eight distinct unused high-degree points. The sum of squared rounding
errors is exponentially small, using the cardinality of the truncated
support. The cross term after adding beta is bounded by
2 beta((sqrt(eps)+sqrt(1-eps))^n+sqrt(gamma)).
Together with the tail and the rounding norm error this is o(zeta).

Write d=2^(-(n-J0-1)). The remaining mass minus 8 beta^2 is a positive
integer multiple of 2d^2: the original target total, uniform floor,
coarse-square and cross terms all have denominator exponent at most
max(2j,2J0-n,2K,J0+K-1) < 2(n-J0-1)-1 for large n.
Represent the quotient as four squares m_l^2 and place the eight squared
amplitudes (beta +/- d m_l)^2 at the repair points. This completes exact
normalization. All amplitudes have odd numerator on the beta grid.
Every atom is at least beta^2, and differs from beta^2 by an integer multiple of
2^(1-n), including the repair points. Denote the resulting sublaws by
R0 (mass 1-lambda) and R1 (mass 1).

Both rounded laws differ in L1 by O(zeta) from
(M-eta-gamma)q+eta U+gamma delta_0. Uniformly for a nonempty subset D of
payload coordinates, their normalized exponential degree moment on D is
at most exp(-eps |D|/2) for large n. Indeed the product and uniform terms
are each bounded by exp(-(1-e^-1)eps |D|), and the additional error
O(gamma+zeta) is smaller than the gap to exp(-eps |D|/2), uniformly for
1<=|D|<=n. This also holds for D empty by equality.

## Rare tag and nonrealizability

Add a marker bit and three anchor bits. In marker 0 the anchor frequency
is zero and the payload law is R0. In marker 1 use the law lambda a x R1,
with a=(48,13,13,13,14,17,20,20)^2/64^2 as in the arithmetic-anchor note.
Append independently b=2j+12 uniform extra coordinates (b is even).
Every atom is a dyadic square. The same nonuniform ideal payloads show
nonnegative characteristic function: at a nonzero payload character the
two uniform contributions vanish, the q term in the signed branch
combination is nonnegative (its coefficient is positive even for the minus
sign), and the net DC buffer is at least (1-lambda)gamma, dominating
O(zeta). At zero payload character the branch masses 1-lambda and lambda
already give positivity. A nontrivial appended uniform character gives zero.

Suppose some tensor power is realized by a Boolean sign. Take its half-sum
and half-difference at the first marker. They are complementary ternary
functions. The half-sum is independent of the first anchor's physical
coordinates. Therefore each three-bit physical slice of the half-difference
is identically zero or entirely Boolean. Its anchor DC coefficients before
fixing the other coordinates are multiples of 3 in the ring of dyadic
rationals, by the anchor amplitude 48/64. Its conditional physical slice
DC coefficient retains that divisibility. The Boolean three-bit lattice
then permits DC only 0 or +/-3/4. The average squared DC conditional on an
active slice is exactly 9/16 by Parseval and the prescribed marker law,
so every active slice has DC magnitude 3/4. Each is a one-point flip up to
sign and has all other squared coefficients 1/16. This contradicts a.

## Simultaneous affine tests, including tensor powers

In m copies, fix a marker pattern occurring in a given nonempty cell.
Within that branch the support is an affine space; its density relative
to the uniform law there is at least (c lambda eta)^m, for an absolute
c>0, by the two payload floors and the minimum positive anchor weight.
Intersection with the cell has relative measure at least 2^-k. Thus
mu>=2^-k(c lambda eta)^m. The maximum square-root atom of one whole block
is at most c lambda eta/2 for large n (the maximum q atom is n^-1000+o(1),
and all error and repair amplitudes are exponentially small). This proves
the affine absolute amplitude lower bound for all m.

If 4^(k-1) mu<1, then k<=m log_2(1/(c lambda eta))+2. Any information
set of the cell drops only k coordinates, so at least mn-k payload
coordinates are retained. For the unconditioned law, conditional on
any marker pattern, the product exponential moment bound above gives
probability at most exp(10m ln n-eps (mn-k)/2) that retained payload degree
is below 10m ln n. Averaging over patterns and dividing by mu makes this
at most n^(-100m) for large n. Put B=-ln(4^(k-1)mu) and L=10m ln n;
the floor implies B<=4m ln n+O(m), so L>B. With x=1-t the conditional
moment is at most exp(-Lx)+n^(-100m)(1-t^L) (replace L by its integer
ceiling for the threshold). The error is at most n^(-100m) ceil(L)x,
whereas exp(-Bx)-exp(-Lx) >= exp(-B)(1-exp(-(L-B)))x. This proves the
claimed Bonami bound, since exp(-Bx) itself is at most the required RHS.

For mass divisibility, condition on all marker and anchor labels. If the
resulting system has rank k'<=k, eliminate the row directions supported
by the appended uniform coordinates, contributing factor 2^-r and
leaving payload codimension k'-r. For positive residual codimension the
floor-plus-coarse-grid expansion in the companion note applies unchanged
to the subprobability R0 and probability R1, giving total denominator
exponent at most mn+k'-2 before multiplying branch scalars. The latter
adds at most (2j+12)m, covered by the appended bm ambient coordinates.
For residual codimension zero the payload mass is a product of the
prescribed masses 1 or 1-lambda, and its denominator exponent at most 2jm
gives the same final divisibility directly. Empty intersections add zero.

## Asymptotics and verification limits

The payload has mass distribution within O(eta+gamma+zeta) in L1 of q
after normalization in either branch. Entropy continuity and bounded
degree give payload entropy asymptotic to n h(eps) and total expected
degree O(ln n), including the appended b coordinates. The payload KL
to q in either branch is O((eta+gamma+zeta)n ln n)=o(1), by entropy
continuity and min q >= eps^n for large n. The marker-anchor block differs
in KL from the product of its marginals by at most the sum of the four
marginal entropies, O(h(lambda)). Anchor and payload are independent
conditional on the marker. Comparing to the product of those marginal
laws, q, and the appended uniform distribution therefore gives o(1);
the product of P's own marginals can only improve that KL value.

Finite checks used during derivation: 71,232 integer checks of the
necessary Bonami inequality on three-bit Boolean signs; 508 checks
(380 with nontrivial divisibility) of the affine syndrome denominator
algebra for one and two blocks with synthetic coarse-grid payload
numerators. These are sanity checks, not a finite proof of the
asymptotic construction or independent review. Common local phase
assignment tests from the companion note are not claimed for this new law.


## One phase assignment for many tests and small aggregate residual

Fix A>1. The construction above is unchanged with eta, lambda comparable
to n^(-A), eps=1000 A ln(n)/n, and with an even uniform tag width
b >= 2j+12 chosen of order ell log n, where ell tends to infinity
and ell=o(log n). In particular all the unsigned tests still hold:
their proofs count at most k omitted payload coordinates. The added
uniform coordinates preserve the relative entropy to the product of the
marginals. The entropy is bounded below by order log^2 n while the
expected degree is O(ell log n). The rare-marker proof of nonrealizability
is independent of the number of appended uniform coordinates.

Write a frequency label as (x,t), where t consists of the b uniform
coordinates, and choose an invertible alternating matrix B on the tag
space. A random linear map L from the remaining coordinates to the tags
satisfies Lx+Bt != 0 for all nonzero shifts (x,t) of Hamming weight at most
ell with positive probability: the tag-only case follows from B, and
each other case fails with probability 2^-b. A union bound suffices
for b >= 3 ell log_2(n+b+4), rounded up to an even integer.
Fix such an L. Let N be any alternating matrix on the base coordinates,
and take a quadratic sign with polar form given by the block matrix
with blocks M=N+L^T B^(-1)L, L^T, L, B. The matrix M is alternating
because B^(-1) is alternating (substitute a vector of the form Bv
into its quadratic form). We use this one sign on every Fourier amplitude.

For a shift (x,t), the sign product is a linear character times a
constant. Summing over the uniform tag coordinate cancels its
autocorrelation unless t=B^(-1)Lx. In particular every nonzero shift
of Hamming weight <=ell has exactly zero autocorrelation simultaneously.
On a tensor power use the product of these signs: any shift with all
block weights <=ell and at least one nonzero block passes exactly.

For a compensated nonzero shift the autocorrelation, up to a constant
sign, is the unnormalized Fourier sum of
g_x(s)=sqrt(p(s)p(s+x)) at Nx, where p is the base law without uniform tags.
For uniform alternating N and fixed nonzero x, Nx is uniform in x^perp:
the map from alternating bilinear forms to linear functionals vanishing
on x is surjective, by choosing a basis starting at x. Since
g_x(s+x)=g_x(s), character orthogonality gives

    E_N |c_x|^2 = 2 sum_s p(s) p(s+x),
    E_N sum_{x != 0} |c_x|^2 = 2 (1 - sum_s p(s)^2) <= 2.

Thus the squared residual is at most 4 for at least half the choices
of N. Simultaneously, except with probability tending to zero, Nx
has at least n/4 ones on payload coordinates outside supp(x), for
all 1<=|x|<=ell. This follows by a binomial lower-tail bound on a
uniform vector conditioned to lie in x^perp (a factor of two loss)
and a union bound over exp(o(n)) choices. Fix a choice with both properties.

Compare to the ideal base law q with marker and anchor frequency zero.
Its total variation from the actual base is O(n^-A). Changing amplitudes
from one square-root law to the other changes every autocorrelation by
at most twice the L2 difference of the nonnegative amplitude vectors,
which is O(n^(-A/2)). In the ideal law, any shift changing the marker
or anchor is impossible. On a payload-only shift x the product structure
gives a factor (2 sqrt(eps(1-eps)))^|x| and a factor
(1-2 eps)^|(Nx) on payload outside supp(x)|; additionally, a nontrivial
character on the shifted payload coordinates gives an exact zero.
Consequently all nonidentity autocorrelations are O(n^(-A/2))
uniformly: for |x|<=ell use the dense-gradient property, and for
|x|>ell use the overlap factor. These statements concern one common
sign assignment, not independently selected signs for different tests.

Writing theta_j=sum_{d!=0}|c_d|^j for any fixed j>2, the same assignment
gives theta_j<=4 max_{d!=0}|c_d|^(j-2)=O(n^(-A(j-2)/2)).
For a tensor power m the exact residual sum is (1+theta_j)^m-1;
the individual entry bound is uniform in m, but the aggregate bound
tends to zero only for fixed m or m theta_j=o(1). No vanishing
squared residual or exact simultaneous global phase assignment is claimed.

Why the squared endpoint matters: if Delta^2=sum_{d!=0}|c_d|^2, then the
real waveform u with those amplitudes has E(u^2-1)^2=Delta^2. Rounding to
sign(u) changes its L2 norm by at most Delta in distance, hence moves
the squared spectrum by O(Delta) in total variation. The rounded
influence is O(I(P)+(n+b)Delta^2): on a sign-changing edge with at least
one endpoint of magnitude >=1/4, charge its squared difference;
all other such edges have a low-magnitude endpoint, of probability
O(Delta^2). The ideal Bernoulli payload puts mass 1-o(1) on atoms of
probability exp(-Omega(log^2 n)), and so the actual law does too after
discarding the excess part over the ideal common submeasure. Any rounded
squared law of total variation o(1) from it consequently has entropy
Omega(log^2 n), by restricting their common submeasure to those ideal
typical atoms and applying entropy concavity. In particular, a hypothetical
Delta^2=o(log^2 n/n) for this family would give actual Boolean
counterexamples to FEI. The j>2 construction does not give that.
