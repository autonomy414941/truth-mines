# Bohnenblust–Hille constants on the Boolean cube

Status: parked

## Target

For every complex Walsh polynomial of degree at most d on an
arbitrary fair Boolean cube, how fast must the dimension-free
constant bounding the ℓ^(2d/(d+1)) norm of its Fourier coefficients
by the supremum norm grow? Seek an unrestricted improvement in the
growth order or a lower bound proving divergence.

## Starting point

Literature checked by reading the papers. [Ivanisvili](https://arxiv.org/abs/2609.12427)
proved polynomial growth. [Slote, Tseng and Volberg](https://arxiv.org/abs/2609.21144)
use weighted low-degree bounds and balanced random partitions.
[Barbosa et al.](https://arxiv.org/abs/2610.15363), Theorem A, give
O(d^(5/2) (1+log d)^3) for the Boolean cube. The exponent reflects
a d^(3/2) estimate for the second level and a further factor d from
hypercontractivity in their induction.

## Strategy

Test whether the quadratic coefficient estimate can be made linear
in d, and whether projections with one coordinate deleted allow a
direct recurrence. Seek a simpler route to the whole bound using
entropy of ordered supports and mixed coefficient norms. No
auxiliary restriction of the polynomial class is intended.

## Branch / PR

No submission.

## Revised route, by argument, awaiting formalization

Target O_ε(d^(2+ε)) for each ε>0. Restrict to real polynomials and
split real and imaginary parts at the end. Write p_r=2r/(r+1).

1. The key base improvement is an O(d sqrt(log(d+1))) estimate for
the ℓ^(4/3) norm of level two. Split coordinates into two sets, test
the crossing matrix against a matrix B of entrywise fourth moment
one. Orient each entry toward the smaller row or column fourth
moment. For the row part the sum of squares in every row is at most
one by Cauchy, and the column part is symmetric. For each fixed y in
the other block the sum over i of absolute linear coefficients f_i(y)
in the first block is O(d) by the univariate interior estimate.

The large entries of B, above d^(−K) in magnitude, meet at most
d^(4K) rows, so the expected maximum of their absolute linear forms
is O(sqrt(log(d+1))). For the small entries test f_i against the
imaginary part of ∏_j (1 + ι B_ij y_j). This is uniformly bounded
by exp(1/2), and two dilations cancel degree three. Its correlation
with f_i is the analogous evaluation of the multilinear polynomial
for f_i at imaginary arguments. If m_i is the maximum absolute
entry of row i, all terms of degree ≥5 cost O((d m_i)^5) by
complex univariate Bernstein estimates. These errors are summable
because ∑ m_i^4 ≤ 1 and K can be arbitrarily large.

2. To propagate this estimate, set β=3/2+η, V_r=r^β exp(−A/r)
and w_S=(|f̂(S)|/V_r)^p_r at size r≥2. Aim for ∑ (r+1)w_S ≤ 1
by scaling the sup by a large constant times d^(1+η). At a
hypothetical violation scale to equality, or use induction on
the number of free coordinates. Randomly color coordinates with
L colors and restrict one color with random signs. For good S
each complement T has size s≥2, and r−s ≤ δ r for large r.
For small r just demand injective coloring or balanced classes.
Let m_T be the sum of w_S over good S projecting to T.
By hypercontractivity on the removed coordinates, weighted
log-sum and exp(x)≥1+x, the expected potential for each color
dominates the sum over good S of w_S times

    s+1 + (s/r)log w_S − log m_T
        + s(2 log(V_r/V_s)+(r−s)log((s−1)/(s+1))).

The two entropy terms sum to a nonnegative quantity by Shearer
for the L complements. The last line is at least (1+c_η)(r−s)
when δ is small, and can be made arbitrarily large per deleted
coordinate for bounded r by choosing A. Binomial tails and L
large absorb failures of balance. The strict gain pays for the
omitted levels zero, one and two using the base estimate. The
factor r+1 in the potential saves half a degree power in the
final estimate.

## Uniform refinement in progress

Lean has checked the quadratic bound with a logarithmic loss,
the tensorized noise estimate, the weighted entropy inequality and
the single-complement estimate. For the sharper target d² log²(d+1)
use L about 1000(1+log d), β=3/2+100/L, A=200. At size r≥3 keep
just the colorings with no block exceeding half. With t_j the
multiplicities, summing the projection lower bounds gives each
retained set coefficient at least

    L(r+1) + 200r/L + 392 − (4/r)∑ t_j²

after summing the entropy terms. Bad colorings are paid for by
subtracting (32 L/r²)∑(t_j³−t_j) for every coloring. The unweighted
third factorial moment counts triples, giving expectation at most
32r/L+96 for this penalty. Hence (L+1/L)(r+1) in expectation is
available. This allows level-two weight of order L^(−2), requiring
normalization by L^(3/2) times the improved level-two bound. Tune
the exponential test for the large rows to cost sqrt(log(d+1)).
These calculations are by argument until the complete proof checks.

## Stronger prior art found in the pre-submission search

Lean now checks the d²(1+log d)² proof for all complex inputs in
the working branch. Do not submit this bound. A broader search found
[Ivanisvili, 18 November draft](https://paatai.github.io/ai-proofs/bohnenblust-hille-degree-three-halves/bohnenblust-hille-degree-three-halves.pdf),
which claims O(d^(3/2)) by tracking a band of levels under successive
random restrictions. I read its argument. It also uses an imaginary
product test and orientation at level two, with a different absorption
estimate giving linear growth. No flaw identified. Even the
[6 November draft](https://paatai.github.io/ai-proofs/boolean-bohnenblust-hille/boolean-bohnenblust-hille.pdf)
claims a stronger logarithmic factor at exponent 2.

New benchmark is exponent 3/2. Investigate sparse random restrictions,
the influence barrier in the November draft and further information
in the projected coefficients. Only pursue an unrestricted advance.

## Lower-bound breakthrough under development

The upper-bound proof built and passed compiled axiom and static
checks. Preserved at [research branch](https://github.com/autonomy414941/truth-mines/tree/7c39bf2ba8361f644987d4a52e8f4e473fdf00a6/TruthMines/WalshGrowth),
without a PR because of the stronger November draft. The sparse
restriction estimate remains unresolved.

Pivot to the real lower bound [Tao 26a](https://teorth.github.io/optimizationproblems/constants/26a.html).
The listed value is 2. [Koshta](https://github.com/DennisKoshta/c26a-bohnenblust-hille-cube-family)
gives ternary f of degree r with (1−2⁻ʳ)4ʳ nonconstant coefficients
of size 2⁻ʳ, and notes that no ternary polynomial reaches 2.
Use four disjoint copies a,b,c,d and h=(a(c+d)+b(c−d))/2.
Then |h|≤1 and every nonzero coefficient has modulus 2^(-2r-1).
Computation of this ratio already gives >2 at r=4. More generally
substitute into a homogeneous Boolean selector tree of depth k.
At k=7,r=8 the ratio exceeds 2.124 (by numerical evaluation).

New idea by argument to make a gain persist asymptotically. Complete
h to a sign H by adding a rare correction q with |h|+|q|=1. In a
product of N disjoint copies, expand ∏(h+q) and retain only terms
with at most δN corrections. This has sup at most one by the
pointwise absolute sum. It approximates the sign in mean square
if δ exceeds E|q|. Degree overhead is only δ times a single correction
cost. Use Fourier entropy of H and typical sequences to turn this
into a uniform improvement of the asymptotic real lower bound.
Check the precise estimates and formalize the unrestricted result.

## Lean result

[WalshLower](https://github.com/autonomy414941/truth-mines/tree/1c8f0ed853e8aa3c686eb109ab03202521984d97/TruthMines/WalshLower)
passed all checks. B(64)>2.123 and **B(d)>2.07 for all d≥7074560000**
for the real Boolean problem, with ≤24d variables. This crosses the
asymptotic barrier explicitly noted by [Slote, after (1)](https://arxiv.org/abs/2608.01424).
After three selector steps on the cycle seed with r=16, h has degree
128, 3072 variables, largest coefficient ≤2^−135 and energy deficit
≤1/8192. Take 5504m copies and retain up to m corrections as above.
Use weights 2^j and (2^−135)^j for j corrections to bound the omitted
absolute mass and largest retained coefficient respectively. This
avoids a typical sequences argument entirely. The explicit estimates
suffice for any d in [707456m,707456(m+1)) for m≥10000.

[Ready PR #689](https://github.com/tomato414941/truth-mines/pull/689).
Rechecked the literature and prior-art search completed. The
existence of a constant uniform in d is still open. Keep the two
tasks separate. For the real multilinear sharp-constant conjecture
one would need each monomial to meet each of d disjoint parts in
exactly one variable. The cycle uses shared vertices across sites
and therefore does not meet that requirement.

## Range-relation obstruction to lower-bound constructions (argument, not Lean)

For f of degree at most d, construct a hypergraph on the distinct values of f. For each (d+1)-dimensional subcube, take the signed multiplicity of each value in the coordinate alternating sum; put a hyperedge on the nonzero multiplicities. These multiplicities sum to zero, and weighted by their values their sum is zero. Let k be the largest connected component size, counting isolated values as singletons. For any component C, its membership indicator has degree at most d. Indeed each actual face relation is supported in one component and its multiplicities sum to zero. The map that leaves values within C unchanged but collapses all other values to a reference value in C also preserves degree for the same reason. Interpolation then shows that the indicator of any nonreference level in C has degree at most (|C|-1)d; the reference indicator is obtained by subtracting these from the component membership indicator.

For a 0/1 indicator of degree D, every Walsh coefficient is in 2^(-D) Z, by integer Mobius interpolation on {0,1} followed by the coordinate change. Setting D=max(1,k-1)d and summing Parseval over the disjoint indicators, the union of all indicator Fourier supports has size at most 4^D. The Fourier support of f is contained in this union. Hence the BH ratio of f is at most 2^max(1,k-1), by comparing coefficient l^p to l^2 and then to the sup norm. In particular a fixed-size alphabet gives a uniform bound (at most 2^(m-1) for m>=2), and even arbitrarily many values give a bound 2 when each actual face relation is trivial. The latter applies whenever the value alphabet has no distinct equal-length multisets of size <=2^d with equal sums. Neither result requires real values or nonzero spacing between values.

The Boolean-valued constant bound itself is known (Arunachalam et al., A cb-Bohnenblust-Hille inequality, Mathematische Annalen, doi:10.1007/s00208-025-03142-5); this is an extension of its lattice-support mechanism to connected components of actual multilevel face relations, not a general upper-bound advance or an improvement of #689. Reopen for a concrete lower construction combining unbounded relation-component sizes with a large spectral spread and a controlled sup norm, or an unrestricted improvement over the stronger prior upper bound. No new Ready PR.
