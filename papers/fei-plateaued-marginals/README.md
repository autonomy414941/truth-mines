# Plateaued spectral marginals and a strict-gap formulation of FEI

We construct a Boolean plateaued sign with any specified dyadic
Fourier marginal. A cost identity yields a strict-gap reformulation of
unrestricted FEI inside these lifts, and a counterexample to obtaining
the gap from convex spectral tests alone. The unrestricted conjecture
remains open.

## Exact lift and its auxiliary price

Let p be a dyadic law on binary labels s, with denominator 2^D.
Write each p(s) as a sum of its distinct binary chunks 2^(-d);
the refined label is (s,j), with j indexing the chunks of this atom
from zero in decreasing order. Kraft equality gives a complete binary
prefix code for all chunks (start with shortest lengths, placing
consecutive intervals of the prescribed dyadic lengths). On a
2D-bit auxiliary cube the prefix fibers have the prescribed masses.
For y in the depth-d fiber of (s,j), set
F(x,y)=(-1)^(x dot (s,j)) h(y), where on that fiber h is a quadratic
bent sign on the next 2(D-d) free bits, independent of the rest.

Summing over x selects the refined label; on the prefix fiber the
first d Fourier bits are unrestricted and the bent part has flat
amplitude 2^(-(D-d)). Multiplying by the fiber mass gives absolute
amplitude 2^(-D) at each nonzero coefficient. Thus F is plateaued,
H(F)=2D, and the first label marginal is exactly p. The support of
the auxiliary spectrum given the refined label is a coordinate
subspace of dimension 2D-d. Therefore, if L=(s,j) is the refined
law, the total influence is exactly
I(F)=E_p |s|+E |j|+D-H(L)/2.
Use the usual binary encoding for j. The conditional chunk weights
decrease by a factor at least two, so Pr[j>=k | s]<=2^(-k);
E |j|<=E j<=1 and H(j|s)<=2 (use a unary code).

For any sign of the form (-1)^(x dot L(y)) h(y), its auxiliary
influence is at least H(L)/2, whether or not it is plateaued.
Indeed the signed function supported on each label fiber has
squared directional differences at least those of its indicator.
The Dirichlet normalization is one fourth, and edge isoperimetry
charges each fiber at least half its mass times the logarithm of
inverse mass. Distinct first frequencies sum these charges without
interference. A flat lift in this architecture with amplitude 2^(-D)
also requires D>=log2(1/a) on every nonempty fiber of mass a,
because no coefficient from that fiber can exceed a. In fact a lift at
this amplitude needs at least 2D-d_min auxiliary bits: the largest
refined fiber requires 2^(2D-d_min) Fourier coefficients on that
side. The prefix construction attains this lower bound by using only
2D-d_min auxiliary bits (the deepest fiber still fits). It uses
at most ceil(log2(D+1)) bits for the chunk index. By contrast, the
standard injective Maiorana-McFarland construction with a separate
one-hot tag for each of the 2^D inputs has H=2D and
I=E_p|s|+1+D/2, using 2^D tag bits in addition to D selector bits.
This simpler lift already gives the same limiting ratio below; the
variable-depth construction gives dimension compression and a
fiberwise cost identity, not a new rate merely from achieving the
plateaued limit.

## Strict-gap reformulation

For a fixed nonconstant Boolean source f, let p be its squared Fourier
law and let P_t=p^t. Keep surprise values within t^(2/3) of tH(p),
round those atoms down to multiples of 2^(-D_t), where
D_t=ceil(tH(p)+2t^(2/3)), and place the residual at the zero label.
The rounded law p_t is exponentially close in t^(1/3) in total
variation by bounded-summand concentration and the cardinality
bound 2^(tH(p)+t^(2/3)) on the kept atoms. Entropy continuity on
an alphabet of at most 2^(nt) labels and the degree bound nt give
H(p_t)=tH(p)+o(t) and E_(p_t)|s|=tI(f)+o(t).
The rounded marginal is not asserted to be a Boolean spectrum.

The displayed influence identity gives, for these specific lifts,
H(F_t)/I(F_t) -> 4C/(C+2), with C=H(f)/I(f).
Thus the assertion that there exists delta>0 such that for every
dimension and every nonconstant Boolean f this limit is at most
4-delta is equivalent to unrestricted FEI, with inverse constant
8/delta-2. Convergence is only claimed separately for each source. Potapov's
sharp upper bound four on all plateaued signs does not imply that
gap. In particular, the square root sensitivity cost of a truth-table
perturbation is not being used to flatten the source. The operation is
an exact marginal dilation with an explicitly charged auxiliary cube.

## Why convex response tests do not certify the source

Take 2l groups of r bits, l>=2, r a power of four. Independently
choose one bit per group. Form A from the first l chosen positions
and B from the rest. The AND sign of the two disjoint parities with
labels A,B has uniform Fourier law on {0,A,B,A+B}. Average these
laws over the choices. All constituent Boolean signs have the same
bias, degree histogram and influence. The resulting law p has:
- mass 1/4 at zero,
- mass 1/(4 r^l) at each transversal of either side,
- mass 1/(4 r^(2l)) at each union of two transversals.

Every atom is a square of a dyadic rational, H(p)=2+l log2 r, and
E|S|=l. Thus the ratio is unbounded even in a convex hull of actual
Boolean spectra with the same bias and degree histogram.

This law also passes two families of necessary tests after every
character modulation and invertible linear change. First, if s is
the signed center, the two-valued indicator hypercontractive estimate
has minority density b=(1-sqrt(p(s)))/2 and requires
E[rho^|L(S+s)| | S!=s] <= R_b(rho), where
R_b(rho)=(exp(2 log(1/b) rho/(1+rho))-1)/(exp(log(1/b))-1)
and the exponential and logs in this formula are natural.
At s=0 this affine noise inequality is linear in p at fixed bias and
passes by the convex mixture. At other centers b>=exp(-1) for r>=4.
Putting u=2 log(1/b) rho/(1+rho), the logarithmic derivative
rho (ln R_b)' is u/((1+rho)(1-exp(-u))) <=1, using
1-exp(-u)>=u-u^2/2 and log(1/b)<=1. Therefore R_b(rho)>=rho,
which bounds every nonzero-label spectral noise average in any basis.

Second, each signed directional test requires
Pr[(S+s) dot d=0]>=sqrt(p(s)), since the mean of the Boolean
two-point average is bounded by its squared norm. Let a,b' be the
parity-odd probabilities of the two random transversals in direction
d. Then the unmodulated odd probability is (a+b'-a b')/2<=1/2.
At a positive-mass nonzero center with odd parity, at least one
transversal has a positive odd probability. Any such probability
is >=1/r: a nonconstant group parity has both outcomes with
probability at least 1/r, and otherwise the parity is deterministic.
Hence the odd probability is >=1/(2r), which is >=sqrt(p(s)).
Centers of even parity and zero mass satisfy the condition immediately.

Nevertheless p is not a squared Boolean spectrum for r>16.
If a sign realized it, flip every input in a single selected group
on each side. At each physical point the resulting four values
form a Boolean two-bit table with constant coefficient fixed at
+1/2 or -1/2 (only the zero Fourier label survives the orbit mean).
Such a table has all three remaining coefficients of magnitude 1/2.
Twice its A-only coefficient therefore defines a Boolean sign with
uniform squared spectrum on the r^l A-side transversals. Its entropy
is l log2 r and influence l. already Boolean degree granularity forces r<4 here: an
l-degree Boolean sign has its nonzero coefficients in multiples of
2^(1-l), from its integer expansion in 0/1 coordinates, so it has
at most 4^(l-1) nonzero coefficients. The original unpadded law
also fails direct degree granularity. The next variant removes that
simpler objection. This use of the two-flip orbit is a
nonconvex Boolean consistency test; the convex panel above misses it.

## A padded obstruction passing degree granularity in every basis

Keep the original tail, choose a small dyadic epsilon=2^(-J), and
lower the DC amplitude from 1/2 to 1/2-epsilon. Move the removed
mass eta=epsilon-epsilon^2 to the new-coordinate spectrum as follows.
Expand eta in base four and put each unit of weight 4^(-j) on its own
affine flat of dimension t, where t is even. Use disjoint nonzero
marker patterns to select these parallel flats, entirely in the
new-coordinate frequency space. Here j<=J, and t can be chosen with
t>=2J+2 and t>=2+l log2(r). Every atom remains the square of a dyadic
rational, and its amplitude's denominator exponent is at most t-1.
Every signed affine transform of the support contains an affine
t-flat; projecting to t independent ambient coordinates shows that
its maximum Hamming weight is at least t. Consequently the
degree-dependent Walsh denominator test now passes in every signed
affine basis, not just the fixed absolute-square test.

For example keep l fixed, take epsilon=r^(-4), and take the smallest
even t meeting the two constraints. Then the new dimension is
O(log r), and the change in mean degree is O(epsilon log r).
Entropy grows at least as fast as before, up to the bounded DC term.

The directional tests also persist. At the DC center the permitted
odd mass increases from 1/2 to 1/2+epsilon while the added mass is
only eta. At an old nonzero center whose pairing is odd, the old
odd mass is unchanged or increased. At an added center in a flat
of mass w, odd pairing at that point forces at least w/2 odd mass
from that flat, which dominates sqrt(w/2^t) since t>=2J+2.
Even centers use the DC atom.

For the noise tests at nonzero centers the preceding argument is
unchanged. At the DC center b=1/4+epsilon/2. In every basis the
conditional nonzero mass at degree one is o(1), simply because the
number of possible degree-one labels is the ambient dimension and
the maximum nonzero atom is O(r^(-l)). Thus the spectral average
is at most rho^2+o(1)(rho-rho^2), uniformly in the basis. For
rho<=1/4, R_b(rho)>=ln(8/3)rho/3 when epsilon<=1/4. For
rho>=1/4 its logarithmic derivative in log rho is at most
1+ln(4)/2, from u/(1-exp(-u))<=1+u, so
R_b(rho)>=rho^(1+ln(2)). The difference from rho^2 on this latter
interval dominates a fixed positive multiple of rho-rho^2, by
1-rho^a>=a(1-rho) for 0<a<1. These two estimates cover every rho
for sufficiently large r.

Finally the padding does not repair Boolean realizability. In the
two-flip test the 00 term now depends only on the new physical
coordinates. If realized by a sign it takes values on the
half-integer lattice; its squared mean deviation from 1/2 is
epsilon^2+eta=epsilon. For epsilon<1/4 it is exactly 1/2 at
some new input. At this input the A-only coefficient (unchanged
by the padding) must yield the same impossible Boolean side sign.
Thus the stronger fake law also evades the degree-aware granularity
check without changing the source certification gap.

## Closest work and verification

[Potapov, Theorem 2](https://arxiv.org/abs/2609.21563) gives the
sharp plateaued constant four. Generalized Maiorana-McFarland signs
and their entropy ratios are studied by
[Li and Tang](https://doi.org/10.1016/j.dam.2026.02.052).
The row-character architecture and using bent signs on fibers are
not claimed new. The results here concern arbitrary dyadic marginals,
their influence price, the strict-gap formulation for tensor sources,
and the explicit limits of source certification. The checker uses
integer Walsh transforms; finite checks do not certify the analytic
general proof. No priority claim beyond the comparisons investigated.

The [all-orbit extension](all-orbits.md) strengthens this obstruction
to the separate first/second moments of all affine flip subgroups,
even together with joint phase equations inside any one selected
logarithmic-rank shift subgroup. It also records why this does not
yield a degree lower bound for a global sum-of-squares proof.

A separate [near-Boolean audit](near-boolean-audit.md) combines these
relaxation tests with a real realization uniformly close to a sign,
and identifies an incompatible global system modulo four. It is
included for review of the concentration and exact phase correction
steps, not as a Boolean example or a formalized result.
