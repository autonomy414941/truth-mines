# Universal metric moment extrapolation

## Statement

The parameter in the nonlinear Poincaré inequality is the bound for
all maps from a finite set into a pseudometric space. The walk is any
symmetric stochastic matrix with nonnegative real entries; in particular,
the normalized adjacency matrix of a finite regular graph is permitted.
No expansion bound, bounded degree, target diameter, or target geometry
hypothesis is imposed.

Write D(t) = max(8, (4/3)^t (6^(t−1) + 3^t)) and
U(t) = 3^(t−1) (2 (2^(2t−2)t)^t + 1). For 0 < p ≤ q and C ≥ 0:

* if p ≤ 1, a q-Poincaré bound C implies a p-Poincaré bound D(q/p) C,
  and a p-Poincaré bound C implies a q-Poincaré bound U(q/p) C^(q/p);
* if 1 < p, the corresponding bounds are U(p) (D(q) C)^p and
  U(q) (D(p) C)^q.

The statement is universe-polymorphic. In particular it applies to
pseudometrics with mutually indistinguishable points, including targets
of diameter zero. It uses no division by the optimal Poincaré constant,
so disconnected walks and zero-energy maps cause no definitional
exception.

## Mathematical mechanism

For any exponent, a Poincaré inequality on any target containing two
points at positive distance implies the same cut inequality by testing
maps to those two points. Integration over thresholds gives the
first-moment inequality for arbitrary real-valued functions, with the
same constant. Constant-distance-zero maps are treated directly.

**Upward from moment one.** For t ≥ 1, the signed power H(s) =
sgn(s)|s|^t satisfies
|a−b|^t ≤ 2^(t−1)|H(a)−H(b)| and
|H(a)−H(b)| ≤ t|a−b|(|a|+|b|)^(t−1) (the latter estimate is needed only
for t > 1). Applying the scalar cut inequality to H and using the
two identical uniform vertex marginals and Hölder controls the centered
t-moment of any scalar f:
E|f−Ef|^t ≤ (2^(2t−2)t)^t C^t E_step|f(i)−f(j)|^t.
Apply this twice, to each distance-from-a-fixed-vertex function and to
the function of mean distance from a vertex. Decompose the original
distance into these two centered fluctuations and its global average.
The first-moment Poincaré estimate and Jensen control the last term.
The three-term power inequality gives U(t).

**Downward to moment one.** Write μ for the pair mean distance;
the zero case is immediate. Choose a center vertex o whose mean radius
m does not exceed μ, and write r(i)=d(x(i),o). If the pair-mean absolute
radius difference is at least μ/8, use the scalar cut estimate and the
reverse triangle inequality. Otherwise, for each common threshold
R between 2μ and 3μ, send vertices beyond R to o. The mean distance
moved is at most E|r−m|, itself at most the pair-mean absolute radius
difference. The truncated map retains a mean distance of at least
3μ/4. Jensen and its q-moment Poincaré inequality give a uniform lower
bound on the q-moment step energy. Integrate over the common threshold
interval: when both endpoints survive, the retained step length is
bounded by 6μ; when exactly one survives, the separating thresholds
have total length at most the original step length and the retained
radius is bounded by 3μ. When neither survives the contribution is zero.
Thus the integrated step energy is bounded by
μ^t(6^(t−1)+3^t) E_step d. Comparing and cancelling μ^t yields D(t) C.
A shared threshold, rather than independent truncation at vertices, is
essential for the separating-interval bound.

Young's inequality handles the signed-power difference, and the
weighted finite-sum estimates use Mathlib's existing Jensen and
Hölder results. For p≤1, Mathlib's genuine metric snowflake has
distance d^p; substituting t=q/p gives the first two bounds above.
For p>1, chaining both directions through moment one gives the
remaining bounds. The linear and q/p powers for arbitrary
targets in the range p>1 are not asserted.

## Relation to published work

Altschuler, Dodos, Tikhomirov and Tyros, *Metric Poincaré inequalities
for graphs*, [arXiv:2509.25489v4](https://arxiv.org/abs/2509.25489v4),
Definition 1.1 and Theorem 1.2, prove analogous extrapolation estimates
with constants depending on the regular graph degree and expansion.
Remark 1.3 explicitly raises removal of this dependence; Theorem 4.5
quantifies their graph-dependent estimates. In the entire snowflake
range 0<p≤1 this result removes both graph parameters while retaining
their two best-known powers, and strengthens Corollary 1.11 without bounded degree
or expansion. For p>1 it establishes only graph-independent polynomial
comparison, as stated above.

Naor, *Comparison of metric spectral gaps*,
[arXiv:1308.2851](https://arxiv.org/abs/1308.2851), uses the symmetric
stochastic matrix formulation and discusses the classical vector-valued
Matoušek extrapolation. The cut and scalar inequalities here are
classical; the combined radial and common-threshold metric argument
uses no linear or CAT(0) structure on the target. Tomar's December
2026 *A residually finite Kazhdan group with fixed points on finite-dimensional
CAT(0) spaces, and vector buildings as Hadamard targets*
([Hexagon:2612.00227v5](https://hexagonmath.org/2612.00227v5),
Theorem 5.13 and Remark 5.17, pp. 27–28) gives graph-independent
extrapolation within individual CAT(0) spaces above exponent one,
including upward comparison from smaller positive powers in part (i).
The author's open question (6), p. 56 (printed page number), asks for
extension below exponent one in an individual CAT(0) space. The present
result answers that question in the affirmative for every pair involving
an exponent below one, with the same constant powers and without any
CAT(0) assumption. The [author's formalization inventory](https://github.com/tejasvi/kazhdan-cat0-lean/blob/main/FORMALIZATION.md)
records the older Theorem 5.13 (stmt_thm_F, PaperIII.thm_F in
Bplus/ThmF.lean), not this extension. No external code is reused.

The stated delta is a two-sided metric snowflake estimate and
graph-independent comparison of general positive moments, not a new
scalar extrapolation theorem, an optimal multiplicative constant, or
a claim of solving all the sharp-exponent questions in Remark 1.3.

## Formal declaration

`TruthMines.Results.UniversalMetricMomentExtrapolation.universalMetricMomentComparison`
proves the proposition `Claim.universalMetricMomentComparison`.

The shared mathematical proof is in
[`TruthMines.Core.Analysis.MetricMomentExtrapolation.Comparison`](../../Core/Analysis/MetricMomentExtrapolation/Comparison.lean),
along with its native finite-moment, cut, and threshold infrastructure.
The Result declaration above retains the original entrywise statement.
