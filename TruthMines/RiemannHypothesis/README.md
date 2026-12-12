# Riemann Hypothesis: Pole-Trace Volterra Duality, Witness-Free Loewner Spectral Inertia Bounds, and Fixed-Exponential Xi Ratio Impossibility

Pure-kernel Lean 4 formalization directly anchored to Mathlib's `RiemannHypothesis`
(`Mathlib.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis`), establishing non-weakening
equivalences, witness-free Loewner spectral-inertia zero-defect bounds on arbitrary distinct real
nodes, Volterra integral duality, and fixed-exponential impossibility results motivated by
Andrews, Connes, and La Gatta (`arXiv:2611.13129v1`), Connes and Kastoris (`arXiv:2612.11934v1`),
Connes and van Suijlekom (`arXiv:2511.23257`), Oltulu (v2.2), and Suzuki (`arXiv:2606.09096v4`).

## Main Verified Results

1. **Entire Completed Xi Strip Localization, Shifted Half-Plane Threshold, & Renormalized Pole Resolvent (`XiCriticalStripAndResolventBridge.lean`)**:
   - Defines `riemannXi s = (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2`, proves unconditional
     open critical-strip zero localization `0 < s.re ∧ s.re < 1` (`riemannXi_zero_re_mem_unit_strip`)
     from Hadamard–de la Vallée Poussin nonvanishing (`riemannZeta_ne_zero_of_one_le_re`) and
     functional symmetry, and establishes exact non-weakening equivalences with Mathlib's
     `RiemannHypothesis` (`riemannHypothesis_iff_riemannXi_zeros`,
     `riemannHypothesis_iff_criticalXi_real_zeros`,
     `riemannHypothesis_iff_poleResolvent_rightHalfPlane`).
   - Proves that the vertically shifted entire family
     `shiftedRiemannXi δ z = riemannXi (1 / 2 + δ - I * z)` is unconditionally zero-free on the
     closed upper half-plane `0 ≤ z.im` for all `1 / 2 ≤ δ` (`shiftedRiemannXi_ne_zero_of_half_le`),
     while zero-freeness on `0 < z.im` for all `0 < δ` is equivalent to `RiemannHypothesis`
     (`riemannHypothesis_iff_shiftedRiemannXi_zeroFree_pos`).
   - Proves exact derivative antisymmetry `deriv riemannXi 0 = -deriv riemannXi 1`, simultaneous
     vanishing of `poleResolventNumerator` at `p = 1` and `p = -1`
     (`poleResolventNumerator_one`, `poleResolventNumerator_neg_one`), and exact evaluation
     `riemannXi 2 = π / 6 ≠ 1 / 2 = riemannXi 1` (`riemannXi_two_eq_pi_div_six`,
     `riemannXi_two_ne_riemannXi_one`).

2. **Pole-Sector Quadratic Cancellation & Bijective Volterra Screw-Function Duality (`VolterraScrewAndSuzukiObstruction.lean`)**:
   - Proves that summing the even and odd window pole test vectors `ρ_ev, ρ_odd` of
     Andrews–Connes–La Gatta (`arXiv:2611.13129v1`, §5.2 & §8.6) cancels both `sinh^2 a` and `a^2`
     pole terms into `32 * a * Real.sinh a` (`poleTerm_sum_cancels_quadratic`) and collapses their
     combined autocorrelation to `8 * Real.sinh (a - t / 2)` (`poleAutocorr_sum_eq_sinh`) with
     improper Laplace transform `(8 / (p^2 - 1)) * Real.exp (-p * (t / 2))` for `1 < p`
     (`poleAutocorr_laplace_tendsto`).
   - Proves that the Volterra hyperbolic operator
     `volterraHyperbolicTransform g a = -8 * g (2 * a) - 8 * ∫ u in 0..a, Real.sinh (a - u) * g (2 * u)`
     and its normalized inverse
     `volterraHyperbolicInverse T t = -(1 / 8) * volterraLinearInverse T (t / 2)` (where
     `volterraLinearInverse T a = T a - ∫ v in 0..a, (a - v) * T v`) form an exact two-sided
     bijection on all continuous functions `ℝ → ℝ` (`volterraHyperbolicInverse_comp_hyperbolic`,
     `volterraHyperbolicTransform_comp_hyperbolicInverse`) and map nonpositive screw kernels `g ≤ 0`
     to nonnegative pole traces (`volterraHyperbolicTransform_nonneg_of_nonpos`).

3. **Witness-Free Loewner Spectral-Inertia Zero-Defect Bound on Arbitrary Distinct Nodes & Abstract Schur Equivalence (`LoewnerDisplacementAndExcitedZeroDefect.lean`)**:
   - Extends Oltulu (v2.2, Theorem 1 & Remark 5.2) from Connes–van Suijlekom matrices to
     **arbitrary real symmetric Loewner divided-difference matrices** `M` on **arbitrary distinct
     real nodes** `α : ι → ℝ`: proves the rank-two displacement identity
     `(α i - α j) * M i j = b i - b j` (`loewner_displacement_commutator`), total isotropy of
     upper-half-plane root resolvent vectors (`loewner_eigenvector_resolvent_totally_isotropic`),
     and derives the negative- and positive-inertia kernel-witness families directly in pure-kernel
     Lean from `Matrix.IsHermitian.eigenvectorUnitary` and 1D real eigenspace simplicity
     (`loewner_excited_state_uhp_roots_le_spectral_inertia`):
     `S.card ≤ min (loewnerNegInertia hL lam) (loewnerPosInertia hL lam)`.
   - Deduces witness-free parity-free real-root corollaries for every simple minimum eigenvalue and
     simple maximum eigenvalue on arbitrary distinct real nodes
     (`loewner_simple_min_eigenvalue_all_zeros_real`,
     `loewner_simple_max_eigenvalue_all_zeros_real`).
   - Formalizes the abstract Schur-complement identity (`schur_complement_square_completion`,
     `form_nonneg_iff_schur_nonneg`) and proves an abstract conditional equivalence
     (`weil_subpower_lower_bound_iff_nonneg`): for any function `eps : ℝ → ℝ` assumed to satisfy
     the conditional power-law instability implication
     `(∃ lam₀ > 1, eps lam₀ < 0) → ∃ β c Λ₀ > 0, ∀ lam ≥ Λ₀, eps lam ≤ -c * lam^(2β)`,
     nonnegativity `0 ≤ eps lam` on `(1, ∞)` is equivalent to sub-power lower bounds
     `-C * lam^δ ≤ eps lam` for every `0 < δ` (without claiming to establish that instability
     hypothesis for the Weil minimum or to bound the transition modes of `arXiv:2611.13129v1`
     Proposition 8.18).

4. **Scalar Free-Model Boundary Determinant Collapse & Fixed-Exponential Xi Ratio Impossibility (`VolterraScrewAndSuzukiObstruction.lean`)**:
   - Proves that the scalar free-exponential model expression `suzukiRadicalResolventPi μ a z`
     (`μ ≠ 0`, `0 < a`) collapses identically to `(-4 * I / μ^2) * sinh(a) * cos(z * a)`
     (`suzukiRadicalResolventPi_eq_sinh_mul_cos`), with zeros exclusively at `cos(z * a) = 0`
     (`suzukiRadicalResolventPi_eq_zero_iff`) and exponentially normalized upper-half-plane limit
     `-I / μ^2` (`suzukiRadicalResolventPi_uhp_collapse_tendsto`).
   - Proves unconditionally via analytic continuation and functional-equation derivative symmetry
     that **no** `a`-independent complex parameters `C, κ ∈ ℂ` can satisfy the fixed exponential
     identity `ξ(1/2 - iz) = C * exp(i κ z) * (ξ(1/2 - iz) + ξ'(1/2 - iz))` on `0 < z.im`
     (`suzuki_affine_gauge_exponential_obstruction`). (Note: Suzuki's `(1.11)–(1.12)` uses the
     operator deficiency vectors and permits an `a`-dependent analytic gauge before taking limits,
     so this fixed-exponential result does not claim to obstruct `arXiv:2606.09096v4` Corollary 1.6.)

## Module Map

* `XiCriticalStripAndResolventBridge.lean`: `riemannXi`, `criticalXi`, `shiftedRiemannXi`, strip
  localization, Mathlib `RiemannHypothesis` equivalences, `ξ(2) = π / 6`, and `poleResolventNumerator`.
* `VolterraScrewAndSuzukiObstruction.lean`: Pole-sector quadratic cancellation, improper Laplace
  kernel transform, two-sided `volterraHyperbolicTransform` / `volterraHyperbolicInverse` bijection,
  scalar free-model boundary collapse, and fixed-exponential xi ratio impossibility.
* `LoewnerDisplacementAndExcitedZeroDefect.lean`: Symmetric Loewner displacement identity on
  arbitrary distinct real nodes, Pontryagin–Kreĭn resolvent isotropy, witness-free spectral inertia
  bound `S.card ≤ min (loewnerNegInertia hL lam) (loewnerPosInertia hL lam)`, witness-free
  min/max-eigenvalue real zeros, and abstract conditional sub-power stability equivalence.
* `Questions.lean`: `#frontier` registration of four settled theorems and two open propositions
  equivalent to `RiemannHypothesis`.
