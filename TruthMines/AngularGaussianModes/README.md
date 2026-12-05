# Modes and Extrema Classification of the Elliptically Symmetric Angular Gaussian (ESAG)

This directory contains a zero-`sorry`, zero-`native_decide` Lean 4 formalization of the main
global unimodality theorem, complete extrema classification, and supercritical saddle refutation of
Paine–Preston–Tsagris–Wood (2018) Proposition 1(ii) from
`experiments/angular-gaussian-modes/README.md`:

1. **Core ESAG definitions** (`Defs.lean`): defines the unit sphere `unitSphere d` in
   `EuclideanSpace ℝ (Fin d)`, the true radial Gaussian integral `radialIntegral j D b`, radial
   moments `radialMoment j b = M_j(b)`, critical thresholds
   `criticalThreshold d b = H_d(b) = M_{d+1}(b) / (d * M_{d-1}(b))`, exact normalizing constant
   `esagNormConst d α V`, exact surface density `esagDensity α e V y` directly via
   `MeasureTheory.integral` over `Set.Ioi 0` (zero proxies), transverse eigenspaces
   `transverseEigenspace V e ρ`, extremal transverse eigenvalues `maxTransverseEigval V e` and
   `minTransverseEigval V e`, latitude spheres `latitudeSphere V e ρ t`, and parameter bundle
   `IsESAGParams α e V`.
2. **Radial moments and threshold ordering** (`RadialMoments.lean`): proves polynomial-Gaussian
   dominance, integrability on `(0, ∞)`, strict positivity, strict antitonicity in the quadratic
   precision `D` (`radialIntegral_strictAnti_D`), the exact integration-by-parts recurrence
   `M_{j+1}(b) = j M_{j-1}(b) + b M_j(b)` (`radialMoment_recurrence`),
   `H_d(b) = 1 + b M_d(b) / (d M_{d-1}(b))`, and **Theorem part (a)** (`criticalThreshold_bounds`:
   `0 < H_d(-α) < 1 < H_d(α)`).
3. **Meridian analysis** (`Meridian.lean`): establishes unified parametric differentiation under
   the radial integral (`hasDerivAt_radialIntegral_comp`), **Equation (1)**
   (`hasDerivAt_meridianProfile`), **Equation (2)** (`meridianProfile_deriv_one`,
   `meridianProfile_deriv_neg_one`), **Equation (3)** (`hasDerivAt_meridianRatio_pos` and
   `strictMonoOn_meridianRatio`, proved via a single-variable Chebyshev identity for
   `Cov(Z, Z^2) > 0`), and the complete sign-change and monotonicity classification on `[-1, 1]`
   across subcritical, equality, and supercritical regimes
   (`strictMonoOn_meridianProfile_of_ge_inv_north`, `existsUnique_north_peak`,
   `strictMonoOn_meridianProfile_of_le_inv_south`, `existsUnique_south_trough`).
4. **Transverse spectral decomposition and angular arcs** (`Spectral.lean`): proves symmetry and
   positivity of `V⁻¹`, constructs the orthonormal transverse eigenbasis on `e⊥` with
   `∏ i, ρ_i = det V = 1` (`transverseSpectralData`), characterizes `ρ_min` and `ρ_max` with
   `0 < ρ_min ≤ 1 ≤ ρ_max` and determinant forcing `ρ_max > 1 → ρ_min < 1`, proves Rayleigh–Ritz
   bounds with equality characterization on `S(e⊥)` (`transverse_quad_bounds`), latitude
   decomposition on `unitSphere d`, and explicit continuous great-circle arcs strictly decreasing
   or increasing `u^T V⁻¹ u` away from extremal eigenspaces (`exists_angular_quad_lt`,
   `exists_angular_quad_gt`).
5. **Global unimodality, complete extrema classification, supercritical refutation, and witnesses**
   (`SphereExtrema.lean`): proves **Theorem part (b)** (`isMaxOn_of_isLocalMaxOn`,
   `isMinOn_of_isLocalMinOn`), **Theorem part (c)** (`maximizers_eq_northPole_iff`,
   `maximizers_eq_latitudeSphere_of_gt`, `minimizers_eq_southPole_iff`,
   `minimizers_eq_latitudeSphere_of_lt`), **Theorem part (d)** (`northPole_not_isLocalMinOn`,
   `northPole_saddle_of_supercritical`, plus the dual `southPole_not_isLocalMaxOn` and
   `southPole_saddle_of_supercritical`), and explicit non-vacuity and supercritical counterexample
   witnesses (`exists_esagParams` for all `d ≥ 2, α > 0` and `exists_supercritical_esagParams` for
   all `d ≥ 3, α > 0`).
6. **Frontier registration** (`Questions.lean`): bundles parts (a)–(d) and the explicit parameter
   and supercritical counterexample witnesses into `angularGaussianModes_classification` and
   registers the settled `@[open_question]` declaration `AngularGaussianModesClassification` for
   `#frontier`.

**Scope note**:
- Formalizes the full `α > 0`, `det V = 1` extrema classification theorem (parts (a)–(d)) in every
  dimension `d ≥ 2` (including both equality boundary cases `ρ_max = H_d(α)` and
  `ρ_min = H_d(-α)`), together with explicit valid parameter witnesses (`d ≥ 2`) and supercritical
  counterexample witnesses (`d ≥ 3`).
- The closed radial-integral surface-density formula `esagDensity` is taken directly as the
  definition; the polar-coordinate pushforward derivation of `Y = X / ‖X‖` from a Cartesian
  Gaussian `X ~ N(α e, V)` is not separately formalized.
- Additional items from `experiments/angular-gaussian-modes/README.md` not separately formalized
  here: non-extremal interior stationary (saddle) latitude spheres, intrinsic Riemannian Hessian
  inertia counts, explicit fourth-order Taylor expansion at equality, multiplicity-`m` `S^{m-1}` /
  two-mode `d = 3` corollaries, exported root equation `(1 - a) m_+(v) = α` for the optimal
  latitude `t`, the zero-mean (`μ = 0`) remark, and the concrete numerical examples
  `V_3, V_4, diag(4, 4, 1)`. All local and global extremality results (including equality cases)
  are established directly via exact meridian monotonicity and explicit continuous curves on
  `S^{d-1}`.

All proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry`, no `native_decide`, and no broad `import Mathlib`.

## Verification

Build and audit all six modules from the repository root:

```bash
lake build TruthMines.AngularGaussianModes.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --allow-no-theorems --timeout 900 --json TruthMines/AngularGaussianModes/*.lean
python3 -E -B -O experiments/angular-gaussian-modes/verify.py
python3 -E -B -O experiments/angular-gaussian-modes/independent.py
```
