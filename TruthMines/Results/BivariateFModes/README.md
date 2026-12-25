# Joint and conditional modes and total positivity of the El-Bassiouny–Jones bivariate F distribution

For positive degrees of freedom $n_1, n_2, \nu_1, \nu_2 > 0$ with $\nu_1 \le \nu_2$,
El-Bassiouny and Jones (*Statistical Methods & Applications* **18** (2009), 465–481) defined a
bivariate $F$ law with density `bivariateFDensity n₁ n₂ ν₁ ν₂` given in scaled coordinates
$(x, y) = (n_1 F_1 / \nu_1, n_2 F_2 / \nu_2)$ by

$$
f(x, y) = K\,x^{a-1} y^{b-1}\,\mathbb{E}\bigl[(1 + y + T x)^{-M}\bigr],
\qquad T \sim \mathrm{Beta}(U, e),
$$

with $a = n_1/2$, $b = n_2/2$, $c = \nu_1/2$, $e = (\nu_2 - \nu_1)/2$, $U = a + c$, $C = U + e$,
$M = C + b$, and $T = 1$ when $e = 0$. This package formalizes the three-part classification of this bivariate $F$ distribution:

1. **Joint and boundary modes and axis divergence** (`bivariate_f_joint_and_boundary_modes`,
   `continuousOn_bivariateFDensity_closedQuadrant`, `bivariate_f_axis_divergence`):
   when $n_1, n_2 \ge 2$, the continuous extension to $[0, \infty)^2$ has a unique mode
   $(F_1^*, F_2^*)$, interior iff $n_1, n_2 > 2$, equal to
   $(0, \nu_2(n_2 - 2)/(n_2(\nu_2 + 4)))$ when $n_1 = 2 < n_2$, and strictly decreasing along
   every nonconstant straight segment from $(F_1^*, F_2^*)$ in $[0, \infty)^2$. When $n_1 < 2$ or
   $n_2 < 2$, the density is unbounded on $(0, \infty)^2$, has no finite-valued maximizer, and
   diverges to $+\infty$ on approaching the corresponding axis with the other coordinate fixed and
   positive.
2. **Conditional bimodality counterexample and opposite-direction unimodality**
   (`condDensityF2GivenF1_bimodal_counterexample`, `condDensityF1GivenF2_classification`):
   for $(n_1, n_2, \nu_1, \nu_2) = (40, 50, 40, 41)$, the normalized conditional density
   `condDensityF2GivenF1 40 50 40 41 100` on $(0, \infty)$ has two strict local modes separated by
   one strict local minimum (`HasTwoStrictModesSeparatedByStrictMin`), isolated to width $10^{-3}$
   in $y = 50 F_2 / 41 \in (19.744, 19.745), (31.395, 31.396), (39.327, 39.328)$, and the same
   two-mode structure persists on an open interval of $F_1$ around $100$. Conditioning in the
   opposite direction (`condDensityF1GivenF2`) is strictly decreasing on $(0, \infty)$ when
   $n_1 \le 2$ and strictly single-peaked when $n_1 > 2$.
3. **Sharp $\mathrm{TP}_2$ boundary** (`bivariate_f_tp2_sharp_boundary`):
   `bivariateFDensity n₁ n₂ ν₁ ν₂` is totally positive of order two on $(0, \infty)^2$
   (`IsTP2OnOpenQuadrant`) iff $\nu_2 - \nu_1 \in \{0\} \cup [2, \infty)$, with strictly positive
   mixed log derivative and strictly positive $2 \times 2$ rectangle minors throughout that set,
   and an interior rectangle with strictly negative $2 \times 2$ determinant whenever
   $0 < \nu_2 - \nu_1 < 2$.

## Modules

- [`Classification.lean`](Classification.lean): analytical and algebraic proof of
  Parts 1–3 using `ProbabilityTheory.betaPDFReal` integrals, the
  conjugated Gauss ODE for `profileJ`, kernel elasticity bounds, and a three-step Rolle
  variation-reduction certificate over exact integer Beta moments. The open-interval and real Beta
  integral lemmas are shared with the reciprocal Gamma formalization in
  [Core/Analysis/BetaIntegral.lean](../../Core/Analysis/BetaIntegral.lean).
- [`Statement.lean`](Statement.lean): defines the bivariate `F` density, conditional densities, `TP₂` predicate, bimodal predicate, and claims `Claim.bivariateFJointModesAndTP2Classification` and `Claim.bivariateFConditionalBimodality`.
- [`Solution.lean`](Solution.lean): exports the verified theorems `bivariateFJointModesAndTP2Classification` and `bivariateFConditionalBimodality`.

## Verification

```sh
lake build TruthMines.Results.BivariateFModes.Solution
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Results/BivariateFModes/*.lean
```
