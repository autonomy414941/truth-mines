# Transition Exponent for Balanced Repetitions of an Orthonormal Basis

Let $N=kd+r$ with $k\ge 1$ and $0\le r<d$. For $N$ unit vectors in real or complex
dimension $d$, write $F_p(X)=\sum_{i,j}|\langle x_i,x_j\rangle|^p$. Repeating
$r$ axes of an orthonormal basis $k+1$ times and the other axes $k$ times gives
$B=(d-r)k^2+r(k+1)^2$. We include the diagonal, so the corresponding off-diagonal
energy is $B-N=dk(k-1)+2kr$. Let $p_*(d,N)$ denote the supremum of exponents
in $(0,2]$ for which $F_p(X)\ge B$ for every such configuration, with the field fixed.

## Uniform bounds in the quotient

For **every** $k\ge 1$ and $0<r<d$, [`uniform_transition_gap`](UniformTransition.lean)
proves

$$
\frac{1}{3k}<2-p_*(d,kd+r)\le \frac{2}{k+1}.
$$

Thus $p_*$ tends to two at rate $\Theta(1/k)$ even when dimension and remainder
vary arbitrarily with $k$. The quantifiers in `uniform_transition_limit` give one
cutoff for both fields and all admissible $d,r$. For all $N\ge d>0$ the optimality
set is $(0,p_*]$, and below $p_*$ the only minimizers are balanced repetitions up to
isometry, permutation and individual unit scalars (`optimalitySet_eq_interval`,
`unique_below_transition`). [`repeated_basis_optimality_of_quotient`](RowRounding.lean)
also gives this uniqueness throughout $0<p\le 2k/(k+1)$, including the stated cutoff.

This proves uniform convergence in the setting of
[Park, Conjecture III.1](https://arxiv.org/pdf/1902.09443#page=3) and
[Glazyrin–Park, Conjecture 5.1](https://arxiv.org/pdf/1901.06096#page=9).
Glazyrin–Park's Theorem 4.2 gives the planar interval up to $1.3$ for all quotients.
The earlier [fixed-dimension estimate](Main.lean) required $N>16384d^4$ and had
dimension-dependent constants. See the literature comparison (previously in the removed `experiments/repeated-frame-minimizers` directory)
for the divisible case, $N=d+1$, and earlier planar results and claims.

### What remains of quotient dependence

Fix $k$ and put $q=p_*(2,2k+1)$. The planar value is an upper bound for **all**
nonzero remainders at this quotient. [`quotient_invariance_iff_asymptotic_midpoints`](OrthogonalPadding.lean)
proves that equality everywhere is equivalent to the following single-ratio problem.

> For every $\varepsilon>0$, find arbitrarily large integers $m$ such that **every**
> configuration of $(2k+1)m$ unit vectors in dimension $2m$ satisfies
> $F_q(X)\ge (2k^2+2k+1)m-\varepsilon m$.

This criterion remains open, as does monotonicity of the planar threshold in odd
cardinality. The proof uses the counts $(d-r,r)$ of axes with the two multiplicities.
Adding orthogonal axes with either multiplicity preserves any strict improvement
over $B$. Thus a counterexample at any counts gives one at equal counts. A gain of
$\delta m$ at equal counts $(m,m)$ then gives a gain of at least $\delta(M-m)$ at
every $(M,M)$ with $M>m$ by taking orthogonal copies and filling the remaining
axes with a balanced basis.

### Proof of the bounds

* [RowRounding.lean](RowRounding.lean) sets $s_{ij}=|\langle x_i,x_j\rangle|^2$ and
  $R_i=\sum_j s_{ij}$. Expanding the squared Frobenius distance from the identity
  of the sum of line projectors weighted by $1/R_i$ gives $\sum_i 1/R_i\le d$.
  For $0<p\le 2k/(k+1)$, the function $\phi(t)=(k+1)t/(k+t)$ lies strictly below
  $t^{p/2}$ on $(0,1)$ and agrees at the endpoints. Compressing each row to ones,
  zeros and at most one fractional entry gives
  $\sum_j\phi(s_{ij})\ge 2k+1-k(k+1)/R_i$. Summing yields
  $(2k+1)N-k(k+1)d=B$, with equality for the power only at zero or unit overlaps.
  [IntegerBalancing.lean](IntegerBalancing.lean) classifies those equality cases.
* [PlanarCompetitor.lean](PlanarCompetitor.lean) takes $k$ copies each of two real
  unit vectors with inner product $-1/(2k)$ and one unit vector on their bisector.
  Convex interpolation in $p$ between $3/2$ and $2$ gives strict improvement for
  $2-1/(3k)\le p<2$. [OrthogonalPadding.lean](OrthogonalPadding.lean) transfers
  the planar obstruction to every nonzero remainder. Attainment of the endpoint
  makes the lower bound on $2-p_*$ strict.

## Earlier fixed-dimension estimates

The original formalization of the experiment (previously in the removed `experiments/repeated-frame-minimizers` directory)
also gives a quantitative energy improvement from a simplex construction.

> Fix `𝔽 = ℝ` or `ℂ`, `d ≥ 2`, and `N = k d + r` with `0 ≤ r < d`. For `X = (x_i)_{i=1}^N` on the unit sphere of `𝔽^d`, put
> `F_p(X) = ∑_{i,j} |⟪x_i, x_j⟫|^p`, `B = (d - r) k² + r (k + 1)² = N² / d + Δ`, `Δ = r (d - r) / d`.
> 1. If `0 < p < 2` and `(2 - p) N ≥ 32768 d⁴`, then `F_p(X) ≥ B`, with equality if and only if `X` is a balanced repeated orthonormal basis (up to common linear isometry, ordering permutation, and individual unit scalars).
> 2. If `0 < r < d`, `k ≥ r`, `0 < p < 2`, and `(2 - p) N ≤ (d - r) / (4 d (d + 1))`, there exists a real (hence also complex, via `simplex_tight_frame_competitor_over`) unit configuration with `F_p(X) ≤ B - Δ / 2`.
> 3. If `r = 0` and `N ≥ d`, the conclusion of (1) holds for every `0 < p < 2`.
>
> For `N > 16384 d⁴`, let `p_*^𝔽(d, N)` be the supremum of exponents in `(0, 2]` where balanced repeated bases minimize `F_p`. Then `0 < p_*^𝔽(d, N) ≤ 2`, the optimality set is `(0, p_*^𝔽(d, N)]`, balanced repeated bases are the unique minimizers for every `0 < p < p_*^𝔽(d, N)`, `p_*^𝔽(d, N) = 2` whenever `d ∣ N`, `p_*^ℂ(d, N) ≤ p_*^ℝ(d, N)`, and whenever `0 < r < d`:
> `(d - r) / (4 d (d + 1) N) < 2 - p_*^𝔽(d, N) ≤ 32768 d⁴ / N`.

All definitions and proofs are carried out directly over `EuclideanSpace 𝕜 (Fin d)` for `[RCLike 𝕜]` using Mathlib's inner-product space and Hermitian spectral theory, depending only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `native_decide` and no broad `import Mathlib`.

### Modules for the earlier estimates

1. `Statement.lean` & `Defs.lean`: define `IsUnitConfig`, `sqOverlap`, `framePotential`, `overlapDefect`, `balancedEnergyNat`/`balancedEnergy`, `residueGap`, `canonicalBalancedBasis`, `IsBalancedRepeatedBasis`, explicit symmetry-orbit `IsBalancedBasisOrbit` (proved equivalent via `isBalancedRepeatedBasis_iff_orbit`), `embedRealConfig`, `balancedMinimizes`, `optimalitySet`, `transitionExponent`, and the `Claim.*` propositions.
2. `IntegerBalancing.lean`: proves integer balancing (`sum_sq_ge_balancedEnergyNat`, `sum_sq_eq_balancedEnergyNat_iff`) via `∑ (c_j - k)(c_j - k - 1) = ∑ c_j² - B` and classifies all zero-defect unit configurations (`zero_defect_energy_ge_balanced_and_eq_iff`).
3. `FrameOperator.lean`: develops rank-1 projectors `projMatrix`, frame operators `frameOp`/`frameOpOn`, Frobenius norm and triangle inequality (`sqrt_frobSq_add_le`), Hermitian rank-1 spectral decomposition (`hermitian_eq_sum_projMatrix`) and quadratic-form bound (`hermitian_abs_quadForm_le_sqrt_frobSq`), centered Frobenius identity and quadratic Welch bound (`frobSq_centered_frameOp`, `welch_bound`), projective sine triangle inequality (`sqrt_one_sub_sqOverlap_triangle`), and off-diagonal quadratic-form bounds for pairwise-low anchors (`linearIndependent_of_pairwise_low`, `sum_sqOverlap_anchors_ge`).
4. `QuadraticRounding.lean`: proves the deterministic rounding inequality `B - F_2 ≤ 8192 d⁴ M / N` (`quadratic_rounding_bound`) for `d ≥ 2`, `N ≥ 8 d²`, via good/bad splitting, exact `d`-anchor clustering (`exists_unique_anchor_clustering`), per-cluster top-eigenvalue rounding (`cluster_rounding_diff_bounds`), and centered trace expansion.
5. `Competitor.lean`: constructs a regular unit simplex in `ℝ^d` (`exists_regular_unit_simplex`), builds the tight competitor combining `k - r` orthonormal bases and `r` simplices, proves `t^p - t^2 ≤ 2 - p` (`rpow_sub_sq_le_two_sub`), and proves both `simplex_tight_frame_competitor` (real) and `simplex_tight_frame_competitor_over` (polymorphic `[RCLike 𝕜]`).
6. `Main.lean`: proves the defect penalty `F_p ≥ F_2 + ((2 - p) / 2) M`, assembles `repeated_basis_optimality_near_two`, `divisible_repeated_basis_optimality`, `transition_exponent_properties`, `complex_le_real_transition`, and `repeated_frame_minimizers_full`.
7. `Solution.lean`: proves all `Claim.*` theorems declared in `Statement.lean`, covering both the fixed-dimension bounds (`Main.lean`) and the uniform quotient bounds (`UniformTransition.lean`, `OrthogonalPadding.lean`, `RowRounding.lean`).

## Verification

From the repository root, build both entry points and audit the complete package.

```bash
lake build TruthMines.Results.RepeatedFrameMinimizers.Solution
python3 tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/Results/RepeatedFrameMinimizers/*.lean
python3 -E -B -O experiments/repeated-frame-minimizers/verify.py
```
