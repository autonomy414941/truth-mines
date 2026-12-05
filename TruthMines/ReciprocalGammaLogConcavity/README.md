# Sharp Positive-Parameter Classification for Reciprocal Gamma Turánians

This directory contains a zero-`sorry`, zero-`native_decide` Lean 4 formalization of the main
classification theorem, exact coefficient-positivity support criterion, subcritical sign-change
and unique simple positive zero theorem, and sharp log-concavity half-line from
`experiments/reciprocal-gamma-log-concavity/README.md`, settling the positive-parameter (`a > 0`)
region of **Kalmykov–Karp (arXiv:1206.4814, 2012, Conjecture 1)** together with **Liu's `d < 1`
refutation**:

1. **Core definitions and gamma convexity** (`Defs.lean`): defines admissible weight sequences
   `IsAdmissibleSeq h` (nonzero, nonnegative, interval positive support, log-concave), unit weights
   `unitSeq`, the true reciprocal gamma series `reciprocalGammaSeries h u x = ∑' k, h k * x^k / Real.Gamma (k + u)`
   via Mathlib's `Real.Gamma` and `tsum` (zero proxies), the Turánian `turanian a α β h x` and its
   Cauchy-product coefficients `turanCoeff a α β h m`, the triangle kernel `triangleKernel u v z`
   and difference kernel `diffKernel a α β z`, the single positive-to-negative sign-change predicate
   `HasSinglePosToNegSignChange`, strict convexity of `Real.log ∘ Real.Gamma` on `(0, ∞)`
   (`strictConvexOn_log_Gamma`), and `turanCoeff_unit_zero_pos`.
2. **Entire convergence and Cauchy-product link** (`Series.lean`): proves exponential growth bounds
   for admissible sequences (`IsAdmissibleSeq.exists_exp_bound`), absolute summability of
   `reciprocalGammaSeries` for all `u > 0` and `x : ℝ` (`summable_norm_reciprocalGammaTerm`),
   continuity in the parameter `u > 0` (`continuousOn_reciprocalGammaSeries_param`), and the exact
   Taylor-series identity
   `hasSum_turanCoeff : HasSum (fun m ↦ turanCoeff a α β h m * x ^ m) (turanian a α β h x)`.
3. **Equation (1): purely real triangle-integral representation** (`TriangleIntegral.lean`): proves
   the real Beta integral identity (`real_betaIntegral_eq`), universal `L¹` integrability of
   `K_{u,v}` and `L` on `(1, 2)` for all `u, v > 0` via 2D Fubini on `(0, 1)²`
   (`integrableOn_triangleKernel`, `integrableOn_diffKernel`), and **Equation (1)** for all positive
   parameters `a, α, β > 0` — including the mixed and subcritical regions `a ≤ 1` and `d ≤ 1` — by
   purely real integration by parts and induction on the degree `m` (without complex analytic
   continuation): `turanCoeff_unit_eq_integral` and `turanian_unit_eq_integral`.
4. **Folded central Beta comparison and `d ≥ 1` sufficiency** (`BetaComparison.lean`): folds the
   central Beta integral at `1/2`, proves strict monotonicity of the outer-to-inner hyperbolic
   density ratio algebraically (`strictMonoOn_coshSum_ratio`), continuity and strict antitonicity of
   the kernel ratio `R(z) = |K_{a,d}(z)| / |K_{b,c}(z)|` on `(1, 2)` (`continuousOn_kernelRatio`,
   `strictAntiOn_kernelRatio`), `R(z) < 1` for `a > 1` (`kernelRatio_lt_one_of_one_lt`), strict
   positivity of all unit-weight moments for `d ≥ 1` across all regimes including the sign-changing
   mixed case `a < 1 < d` (`turanCoeff_unit_pos_of_one_le_d`), Abel layer-cake decomposition for
   general admissible `h` (`turanCoeff_eq_layerCake`), nonnegativity (`turanCoeff_nonneg_of_one_le_d`,
   `turanian_nonneg_of_one_le_d`), exact strict-positivity support criterion
   (`turanCoeff_pos_iff_of_one_le_d`), and strict function positivity on `x > 0`
   (`turanian_pos_of_one_le_d`).
5. **Subcritical (`d < 1`) failure, sign change, unique simple zero, and sharp log-concavity
   half-line** (`SubcriticalAndLogConcavity.lean`): proves small-`s` domination
   `L(1 + s) ≤ -c₀ s^{a-1}` near `0⁺` (`diffKernel_neg_near_one`), eventual negativity of both
   `[x^m] D` and `D(x)` for unit weights when `d < 1` (`eventually_turanCoeff_unit_neg_of_d_lt_one`,
   `eventually_turanian_unit_neg_of_d_lt_one`), the **three-way classification equivalence**
   (`turanian_three_way_equiv`), the unique interior crossing of `L` (`exists_diffKernel_crossing`),
   exact single positive-to-negative coefficient sign change
   (`turanCoeff_unit_singleSignChange_of_d_lt_one`), unique simple positive real zero
   (`turanian_unit_unique_simple_pos_zero`), strict and multiplicative log-concavity on `[u₀, ∞)`
   for `u₀ ≥ 1` (`reciprocalGammaSeries_strictLogConcave_of_one_le`,
   `reciprocalGammaSeries_mulLogConcave_of_one_le`), failure for `0 < u₀ < 1`
   (`not_logConcave_of_lt_one`), and the **sharp log-concavity half-line theorem**
   (`logConcavity_halfline_iff`).
6. **Frontier registration** (`Questions.lean`): bundles all results into
   `reciprocalGammaTuranian_classification` and registers the settled `@[open_question]`
   declaration `ReciprocalGammaTuranianClassification` for `#frontier`.

**Attribution and scope note**:
- Kalmykov and Karp (arXiv:1206.4814, 2012, Theorem 2) proved the discrete-shift inequality and
  conjectured arbitrary positive shifts in Conjecture 1; Liu refuted the unrestricted coefficient and
  function assertions for unit weights throughout `d < 1`. This formalization establishes the
  matching sufficiency theorem across all `d ≥ 1` (including `0 < a < 1 ≤ d`), the exact coefficient
  support criterion, the `d < 1` single sign-change and unique simple positive real zero theorem, and
  the sharp `u₀ ≥ 1` log-concavity half-line.
- As noted in `experiments/reciprocal-gamma-log-concavity/README.md`, Kalmykov–Karp's originally
  printed coefficient clause also permitted negative base parameters; this classification addresses
  the positive-parameter regime `a > 0`.
- For `d < 1`, the exact leading-constant asymptotics `[x^m] D ~ 1 / (Γ(d - 1) Γ(m + a + 1))` and
  `D(x) ~ e^x x^{-a} / Γ(d - 1)` are not separately stated; their sign consequences (eventual
  negativity of `[x^m] D` and `D(x)` and failure of log-concavity below `u₀ = 1`) are proved
  directly from `Equation (1)`.

All proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry`, no `native_decide`, and no broad `import Mathlib`.

## Verification

Build and audit all six modules from the repository root:

```bash
lake build TruthMines.ReciprocalGammaLogConcavity.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --allow-no-theorems --timeout 900 --json TruthMines/ReciprocalGammaLogConcavity/*.lean
python3 -E -B -O experiments/reciprocal-gamma-log-concavity/verify.py
python3 -E -B -O experiments/reciprocal-gamma-log-concavity/independent.py
```
