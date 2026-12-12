# Riemann Hypothesis: Pole-Trace Volterra Duality, Loewner Isotropy, and Screw-Resolvent Obstructions

Pure-kernel Lean 4 formalization directly anchored to Mathlib's `RiemannHypothesis`
(`Mathlib.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis`), establishing new non-weakening
reductions, algebraic/spectral theorems, and structural obstructions across the November–December
2026 Weil-form and screw-function approaches of Andrews, Connes, and La Gatta (`arXiv:2611.13129v1`),
Connes and Kastoris (`arXiv:2612.11934v1`), Connes and van Suijlekom (`arXiv:2511.23257`), and
Suzuki (`arXiv:2606.09096v4`).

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
   - Proves exact derivative antisymmetry `deriv riemannXi 0 = -deriv riemannXi 1` and simultaneous
     vanishing of `poleResolventNumerator` at both `p = 1` and `p = -1`
     (`poleResolventNumerator_one`, `poleResolventNumerator_neg_one`), together with exact
     evaluation `riemannXi 2 = π / 6 ≠ 1 / 2 = riemannXi 1` (`riemannXi_two_eq_pi_div_six`,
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
     and linear-kernel inverse
     `volterraLinearInverse T a = T a - ∫ v in 0..a, (a - v) * T v` form an exact two-sided
     bijection on all continuous functions `ℝ → ℝ` (`volterraLinearInverse_comp_hyperbolic`,
     `volterraHyperbolicTransform_comp_linearInverse`) and map nonpositive screw kernels `g ≤ 0` to
     nonnegative pole traces (`volterraHyperbolicTransform_nonneg_of_nonpos`).

3. **All-Excited-States Loewner–Pontryagin Zero-Defect Pyramid & Sub-Power Schur Stability (`LoewnerDisplacementAndExcitedZeroDefect.lean`)**:
   - Proves the rank-two displacement identity `(α i - α j) * M i j = b i - b j` for any symmetric
     Loewner divided-difference matrix `M` (`loewner_displacement_commutator`) and shows that all
     upper-half-plane roots of the Lagrange–Mellin polynomial `lagrangeMellinEval α ξ` of *any* real
     eigenstate `M ξ = lam ξ` span a totally isotropic subspace of `M - lam I`
     (`loewner_eigenvector_resolvent_totally_isotropic`).
   - Deduces the symmetric inertia bound `S.card ≤ min rNeg rPos` across all simple eigenstates
     (`loewner_excited_state_uhp_roots_le_min_inertia`); in particular, every simple ground state
     (`rNeg = 0`) and simple top state (`rPos = 0`) has all roots of `lagrangeMellinEval α ξ`
     strictly real **without any parity/evenness assumption on `ξ`**
     (`loewner_simple_ground_state_all_zeros_real`, `loewner_simple_top_state_all_zeros_real`),
     generalizing Connes–van Suijlekom Theorem 5.6 and Andrews–Connes–La Gatta Theorem 7.1.
   - Formalizes the abstract Schur-complement reduction (`schur_complement_square_completion`,
     `form_nonneg_iff_schur_nonneg`) and proves that under off-critical-line power-law instability,
     exact window positivity `0 ≤ eps λ` is equivalent to sub-power lower bounds `-C * λ^δ ≤ eps λ`
     for every `0 < δ` (`weil_subpower_lower_bound_iff_nonneg`), upgrading `arXiv:2611.13129v1`
     Propositions 8.17 & 8.18.

4. **Negative-Shift Radical Resolvent Collapse & Affine-Gauge No-Go Theorem (`VolterraScrewAndSuzukiObstruction.lean`)**:
   - Proves that on any pure-regularization radical sector (`μ ≠ 0`, `0 < a`), Suzuki's canonical
     `θ = π` boundary resolvent (`arXiv:2606.09096v4`, Eq. (1.11)) collapses identically to
     `(-4 * I / μ^2) * sinh(a) * cos(z * a)` (`suzukiRadicalResolventPi_eq_sinh_mul_cos`), with
     zeros exclusively at `cos(z * a) = 0` (`suzukiRadicalResolventPi_eq_zero_iff`) and normalized
     upper-half-plane limit `-I / μ^2` (`suzukiRadicalResolventPi_uhp_collapse_tendsto`).
   - Proves unconditionally via analytic continuation and functional-equation derivative symmetry
     that **no** complex parameters `C, κ ∈ ℂ` can satisfy the affine-gauge exponential limit
     identity `ξ(1/2 - iz) = C * exp(i κ z) * (ξ(1/2 - iz) + ξ'(1/2 - iz))` on `0 < z.im`
     (`suzuki_affine_gauge_exponential_obstruction`).

## Module Map

* `XiCriticalStripAndResolventBridge.lean`: `riemannXi`, `criticalXi`, `shiftedRiemannXi`, strip
  localization, Mathlib `RiemannHypothesis` equivalences, `ξ(2) = π / 6`, and `poleResolventNumerator`.
* `VolterraScrewAndSuzukiObstruction.lean`: Pole-sector quadratic cancellation, improper Laplace
  kernel transform, two-sided Volterra hyperbolic bijection, and Suzuki radical resolvent collapse
  & affine-gauge obstruction.
* `LoewnerDisplacementAndExcitedZeroDefect.lean`: Symmetric Loewner displacement identity,
  Pontryagin–Kreĭn resolvent isotropy, excited-state zero-defect pyramid `S.card ≤ min rNeg rPos`,
  parity-free ground/top-state real zeros, and sub-power Schur stability equivalence.
* `Questions.lean`: `#frontier` registration of four settled theorems and two open propositions
  equivalent to `RiemannHypothesis`.
