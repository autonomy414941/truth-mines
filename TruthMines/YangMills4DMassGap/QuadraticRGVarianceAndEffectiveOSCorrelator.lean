module

public import TruthMines.YangMills4DMassGap.GeneralObservableCoercivity
public import TruthMines.YangMills4DMassGap.MultiscaleConditionalRGVarianceAndUVFiberCoercivity

/-!
# Quadratic Plaquette Curvature RG Scaling (`Θ_{N, k}(β⁻²)`), All-Scale Effective-RG Osterwalder–Schrader Spectral Positivity & Perimeter Variance Growth, and Macroscopic-Slab Collar / Step-Ratio Bridges

This module advances the 4D non-Abelian `SU(N)` Wilson–Balaban multi-scale renormalization-group
(RG) and weak-coupling (`β → ∞`) mass-gap program from the `O_{N, k}(β⁻¹)` Lipschitz conditional-RG
variance bounds of `TruthMines.YangMills4DMassGap.MultiscaleConditionalRGVarianceAndUVFiberCoercivity`
to **sharp `Θ_{N, k}(β⁻²)` two-sided multi-scale conditional RG variance & macroscopic-lag
(`2^k · τ`) correlator sandwiches**, **all-scale (`∀ k : ℕ`) coarse effective-RG Osterwalder–Schrader
log-convexity and `Ω_N(2^k / β²)` perimeter variance growth**, and **direct bridges to macroscopic
`2^k`-rung `blockFoldedTransfer` 3D collar fluctuations and `β²`-cancelled single-step effective-mass
non-collapse**:

1. **Rung-by-Rung UV Variance Telescope, Quadratic Unitary Curvature Calculus, and Sharp
   4D-Volume-Uniform `Θ_{N, k}(β⁻²)` Multi-Scale Conditional RG Variance & Correlator Sandwiches**
   (`rgRungUVVariance`, `constructiveMultiscaleThreshold`,
   `quadraticPlaquetteCurvature_and_sharp_inv_beta_sq_multiscale_condRGVariance`):
   - Decomposes `iteratedExpectedUVVarianceSum k w F` into its `k` non-negative per-scale rungs
     `∑_{r < k} rgRungUVVariance k r w F = iteratedExpectedUVVarianceSum k w F`, proving
     `effectiveRGExpectation β (condRGVariance β F) ≤ iteratedExpectedUVVarianceSum (k + 1) (boltzmannWeight β) F`;
   - Exploits the exact quadratic unitary trace-curvature relation
     `Re Tr(g) / N = 1 - ‖g - I_N‖_F² / (2 N)` (`(Re Tr(g₁)/N - Re Tr(g₂)/N)² ≤ (‖g₁ - I_N‖_F⁴ + ‖g₂ - I_N‖_F⁴) / (4 N²)`),
     the `k`-scale prolongation plaquette dichotomy
     `plaquetteHolonomy (prolongRGScale k V) p ∈ {1} ∪ {plaquetteHolonomy V pc | pc}`, and `4^k`
     surface-lasso fourth-order curvature propagation (`≤ 256^k · 288 N² exp(c_1(N)/6) / β²`) to
     upgrade multi-scale conditional RG variance and macroscopic-lag (`2^k · τ`) correlator
     approximation from `O_{N, k}(β⁻¹)` to **sharp perturbative order `O_{N, k}(β⁻²)`** (matching
     the `Ω_N(β⁻²)` UV-chord Glauber lower bounds across **all** scale depths `k ≥ 1` with `N²`
     cancelling completely in the upper bound `(72 (1 + 256^k) exp(c_1(N)/6)) / β²`).

2. **All-Scale (`∀ k : ℕ`) Coarse Effective-RG Osterwalder–Schrader Spectral Positivity, Three-Point
   Log-Convexity, Midpoint Turnaround, and Constructive `Ω_N(2^k / β²)` Perimeter Variance Growth**
   (`multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth`):
   - Proves exact `k`-scale zero-slice spatial preservation
     `IsZeroSliceSpatialObservable O → IsZeroSliceSpatialObservable (O ∘ pureRGDecimate k)` and the
     exact non-Abelian `2^k × 2^k` rectangular Wilson-loop identity
     `Re Tr(plaquetteHolonomy (pureRGDecimate k U) ⟨(y, (μ, ν)), hμν⟩) / N = planarRectWilsonLoopRe (embedRGScaleSite k y) μ ν (2^k) (2^k) U`;
   - Establishes all-time spectral non-negativity, unit-coarse-step (`Δτ = 1`, fine lag `2^k`)
     three-point OS log-convexity, half-torus monotonicity, periodic midpoint turnaround, and the
     monotone consecutive step-ratio & secant-root hierarchy directly on the `k`-scale effective RG
     density `iteratedPushWeight k (boltzmannWeight β)` for every coarse zero-slice gauge-invariant
     observable `O`;
   - Combines `1 / 2 ≤ ⟨zeroSliceSpatialPlaquette y⟩_{w_k}` (`β ≥ constructiveMultiscaleThreshold N k`)
     with perimeter-disjoint Casimir eigenfunction coercivity on `W_{2^k × 2^k}` to prove the
     perimeter-growing two-sided `k`-scale effective-RG variance sandwich
     `(2^{k+1} - 1) (N² - 1) / (2304 N² β²) ≤ Var_{w_k}(zeroSliceSpatialPlaquette y) ≤ 72 · 256^k exp(c_1(N)/6) / β²`.

3. **Macroscopic `2^k`-Rung `blockFoldedTransfer` 3D Spatial Collar UV–IR Variance-Loss Decomposition
   and `β²`-Cancelled Coarse-to-Fine Macroscopic-Lag (`2^k · τ`) Single-Step Effective-Mass Bridge**
   (`multiscaleSlabCollarVariance_decomposition_and_macroscopicLag_stepRatio_bridge`):
   - Couples quarter-torus (`M 0 = 4`, `L_k 0 = 4 · 2^k`) reflection symmetry of
     `blockFoldedTransfer (2 · 2^k) 0 β (2^k)` with the `k`-scale RG martingale cascade to decompose
     cumulative `2^k`-rung 3D spatial collar variance loss into coarse IR variance drop plus a
     non-negative UV term bounded by `2 · iteratedExpectedUVVarianceSum k (boltzmannWeight β) F`,
     yielding perimeter-growing `Ω_N(2^k / β²)` cumulative `2^k`-rung collar fluctuation for
     `zeroSliceSpatialPlaquette y ∘ pureRGDecimate k`;
   - Uses exact `β²` cancellation between the `O_N(1 / β²)` equal-time glueball variance ceiling
     `C_F(0) ≤ 72 exp(c_1(N)/6) / β²` and the sharp `O_{N, k}(1 / β²)` multi-scale correlator
     error `|β² C_F(2^k τ) - β² C^{w_k}_{E_k}(τ)| ≤ 72 (1 + 256^k) exp(c_1(N)/6)` to convert any
     `O(1)` rescaled coarse survival floor `72 (1 + 256^k) exp(c_1(N)/6) + c_IR ≤ β² C^{w_k}_{E_k}(τ)`
     (`c_IR > 0`) on the coarse lattice `M` directly into the **completely `β`-independent**
     macroscopic-lag single-step ratio floor
     `exp(-ln(72 exp(c_1(N)/6) / c_IR) / (2^k τ)) ≤ C_F(2^k τ + 1) / C_F(2^k τ) ≤ 1`.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Complex Matrix BigOperators

/-! ## Section 1: Rung-by-Rung UV Variance Telescope, Quadratic Unitary Curvature Calculus, and
Sharp `Θ_{N, k}(β⁻²)` Multi-Scale Conditional RG Variance & Correlator Sandwiches -/

/-- Individual `r`-th scale ultraviolet conditional RG variance contribution (`0 ≤ r < k`, vanishing
for `r ≥ k`) in the `k`-scale Wilson–Balaban martingale cascade
`∑_{r < k} rgRungUVVariance k r w F = iteratedExpectedUVVarianceSum k w F`. -/
noncomputable def rgRungUVVariance {N : ℕ} :
    ∀ (_k _r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (GaugeConfig N (rgScaleLattice _k M) → ℝ) →
      (GaugeConfig N (rgScaleLattice _k M) → ℝ) → ℝ
  | 0, _, _, _, _, _ => 0
  | k + 1, 0, M, _, w, F =>
      weightedExpectation (rgPushWeight (M := rgScaleLattice k M) w)
        (rgWeightedCondVariance (M := rgScaleLattice k M) w F)
  | k + 1, r + 1, M, _, w, F =>
      rgRungUVVariance k r (M := M)
        (rgPushWeight (M := rgScaleLattice k M) w)
        (rgWeightedCondExpectation (M := rgScaleLattice k M) w F)

/-- Explicit 4D-volume-free (`M`-independent) constructive weak-coupling threshold at RG scale depth
`k : ℕ`, ensuring both `constructiveWeakCouplingThreshold N ≤ β` and non-perturbative `2^k × 2^k`
coarse plaquette alignment `1 / 2 ≤ ⟨zeroSliceSpatialPlaquette y⟩_{w_k}`. -/
noncomputable def constructiveMultiscaleThreshold (N k : ℕ) : ℝ :=
  max (constructiveWeakCouplingThreshold N)
    (12 * ((16 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6))

private theorem sum_rgRungUVVariance_eq_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N (rgScaleLattice k M) → ℝ)
    (F : GaugeConfig N (rgScaleLattice k M) → ℝ) :
    (∑ r ∈ Finset.range k, rgRungUVVariance k r w F) =
      iteratedExpectedUVVarianceSum k w F := by
  induction k with
  | zero =>
      simp [iteratedExpectedUVVarianceSum]
  | succ k ih =>
      rw [Finset.sum_range_succ']
      dsimp only [rgRungUVVariance, iteratedExpectedUVVarianceSum]
      rw [ih]
      ring

private theorem rgRungUVVariance_eq_zero_of_le_m45
    {N : ℕ} (k : ℕ) :
    ∀ {r : ℕ} (_hr : k ≤ r) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
      (w : GaugeConfig N (rgScaleLattice k M) → ℝ)
      (F : GaugeConfig N (rgScaleLattice k M) → ℝ),
      rgRungUVVariance k r w F = 0 := by
  induction k with
  | zero =>
      intro r _ M _ w F
      rfl
  | succ k ih =>
      intro r hr M _ w F
      cases r with
      | zero => omega
      | succ r =>
          dsimp only [rgRungUVVariance]
          exact ih (Nat.le_of_succ_le_succ hr) _ _

private theorem singleStep_rgPush_properties_m45
    {N : ℕ} {M' : Fin 4 → ℕ} [∀ α, NeZero (M' α)]
    {w : GaugeConfig N (fun α => 2 * M' α) → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ U, 0 < w U)
    (hw_gauge : ∀ (Γ : Site4D (fun α => 2 * M' α) → SUN N) U, w (gaugeTransform Γ U) = w U)
    {F : GaugeConfig N (fun α => 2 * M' α) → ℝ}
    (hF_cont : Continuous F)
    (hF_gauge : ∀ (Γ : Site4D (fun α => 2 * M' α) → SUN N) U, F (gaugeTransform Γ U) = F U) :
    Continuous (rgPushWeight w) ∧
    (∀ V : GaugeConfig N M', 0 < rgPushWeight w V) ∧
    (∀ (γ_c : Site4D M' → SUN N) (V : GaugeConfig N M'),
      rgPushWeight w (gaugeTransform γ_c V) = rgPushWeight w V) ∧
    Continuous (rgWeightedCondExpectation w F) ∧
    (∀ (γ_c : Site4D M' → SUN N) (V : GaugeConfig N M'),
      rgWeightedCondExpectation w F (gaugeTransform γ_c V) = rgWeightedCondExpectation w F V) ∧
    0 ≤ weightedExpectation (rgPushWeight w) (rgWeightedCondVariance w F) := by
  have h1 := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) 1 (M := M')).2.1 (w := w) hw_cont hw_pos hw_gauge
  rcases h1 with ⟨hw1_cont, hw1_pos, _, hw1_gauge, _, hkF⟩
  rcases hkF hF_cont hF_gauge with ⟨hF1_cont, hF1_gauge, huv1_nn, _⟩
  dsimp only [iteratedPushWeight, iteratedCondExpectation, iteratedExpectedUVVarianceSum]
    at hw1_cont hw1_pos hw1_gauge hF1_cont hF1_gauge huv1_nn
  exact ⟨hw1_cont, hw1_pos, hw1_gauge, hF1_cont, hF1_gauge,
    by simpa only [rgScaleLattice, add_zero] using huv1_nn⟩

private theorem rgRungUVVariance_nonneg_m45
    {N : ℕ} (k : ℕ) :
    ∀ (r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
      {w : GaugeConfig N (rgScaleLattice k M) → ℝ}
      (_hw_cont : Continuous w) (_hw_pos : ∀ U, 0 < w U)
      (_hw_gauge : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, w (gaugeTransform Γ U) = w U)
      {F : GaugeConfig N (rgScaleLattice k M) → ℝ}
      (_hF_cont : Continuous F)
      (_hF_gauge : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, F (gaugeTransform Γ U) = F U),
      0 ≤ rgRungUVVariance k r w F := by
  induction k with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _
      exact le_refl 0
  | succ k ih =>
      intro r M _ w hw_cont hw_pos hw_gauge F hF_cont hF_gauge
      rcases singleStep_rgPush_properties_m45 (M' := rgScaleLattice k M)
        hw_cont hw_pos hw_gauge hF_cont hF_gauge with
        ⟨hw1_cont, hw1_pos, hw1_gauge, hF1_cont, hF1_gauge, h0_nn⟩
      cases r with
      | zero =>
          dsimp only [rgRungUVVariance]
          exact h0_nn
      | succ r =>
          dsimp only [rgRungUVVariance]
          exact ih r hw1_cont hw1_pos hw1_gauge hF1_cont hF1_gauge

private theorem rgRungUVVariance_le_iteratedExpectedUVVarianceSum_m45
    {N : ℕ} (k r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (rgScaleLattice k M) → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ U, 0 < w U)
    (hw_gauge : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, w (gaugeTransform Γ U) = w U)
    {F : GaugeConfig N (rgScaleLattice k M) → ℝ}
    (hF_cont : Continuous F)
    (hF_gauge : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, F (gaugeTransform Γ U) = F U) :
    rgRungUVVariance k r w F ≤ iteratedExpectedUVVarianceSum k w F := by
  by_cases hr : r < k
  · rw [← sum_rgRungUVVariance_eq_m45 k w F]
    exact Finset.single_le_sum
      (fun j _ => rgRungUVVariance_nonneg_m45 k j hw_cont hw_pos hw_gauge hF_cont hF_gauge)
      (Finset.mem_range.mpr hr)
  · rw [rgRungUVVariance_eq_zero_of_le_m45 k (Nat.le_of_not_lt hr) w F]
    exact (((multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).2.1 hw_cont hw_pos hw_gauge).2.2.2.2.2 hF_cont hF_gauge).2.2.1

private theorem effectiveRG_condRGVariance_le_iterated_succ_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {F : GaugeConfig N (rgScaleLattice (k + 1) M) → ℝ}
    (hF_cont : Continuous F)
    (hF_gauge : ∀ (Γ : Site4D (rgScaleLattice (k + 1) M) → SUN N) U,
      F (gaugeTransform Γ U) = F U) :
    effectiveRGExpectation (M := rgScaleLattice k M) β (condRGVariance β F) ≤
      iteratedExpectedUVVarianceSum (k + 1)
        (boltzmannWeight (N := N) (L := rgScaleLattice (k + 1) M) β) F := by
  have hw0_cont : Continuous (boltzmannWeight (N := N) (L := rgScaleLattice (k + 1) M) β) :=
    continuous_boltzmannWeight β
  have hw0_pos : ∀ U : GaugeConfig N (rgScaleLattice (k + 1) M),
      0 < boltzmannWeight β U := boltzmannWeight_pos β
  have hw0_gauge :
      ∀ (Γ : Site4D (rgScaleLattice (k + 1) M) → SUN N)
        (U : GaugeConfig N (rgScaleLattice (k + 1) M)),
        boltzmannWeight β (gaugeTransform Γ U) = boltzmannWeight β U := by
    intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hle := rgRungUVVariance_le_iteratedExpectedUVVarianceSum_m45 (k + 1) 0
    hw0_cont hw0_pos hw0_gauge hF_cont hF_gauge
  exact hle

private theorem frobNormSq_nonneg_m45 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobNormSq_zero_m45 {N : ℕ} :
    frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  unfold frobNormSq
  simp

private theorem sun_trace_re_div_eq_one_sub_frobNormSq_m45
    {N : ℕ} (hN1 : 1 ≤ N) (g : SUN N) :
    g.1.trace.re / (N : ℝ) = 1 - frobNormSq (g.1 - 1) / (2 * (N : ℝ)) := by
  have h := plaquetteDefect_eq_frobNormSq_div hN1 g
  linarith

private theorem sun_frobNormSq_le_four_mul_m45
    {N : ℕ} (hN1 : 1 ≤ N) (g : SUN N) :
    frobNormSq (g.1 - 1) ≤ 4 * (N : ℝ) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdef := plaquetteDefect_eq_frobNormSq_div hN1 g
  have htr_ge : -(N : ℝ) ≤ g.1.trace.re := by
    have hnorm : |g.1.trace.re| ≤ (N : ℝ) := by
      have hu : g.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
      have hUU : g.1 * star g.1 = 1 := Matrix.mem_unitaryGroup_iff.mp hu
      unfold Matrix.trace Matrix.diag
      rw [Complex.re_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
      rw [← hcard, ← nsmul_one ((Finset.univ : Finset (Fin N)).card), ← Finset.sum_const]
      refine Finset.sum_le_sum fun i _ => ?_
      have hdiag : (g.1 * star g.1) i i = ∑ j : Fin N, g.1 i j * star (g.1 i j) := by
        simp [Matrix.mul_apply, Matrix.star_apply]
      have h1 : ((g.1 * star g.1) i i).re = 1 := by rw [hUU]; simp
      rw [hdiag, Complex.re_sum] at h1
      have hsum_sq : (∑ j : Fin N, ‖g.1 i j‖ ^ 2) = 1 := by
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      have hi_sq : ‖g.1 i i‖ ^ 2 ≤ 1 := by
        rw [← hsum_sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖g.1 i j‖) (Finset.mem_univ i)
      have hi_le : ‖g.1 i i‖ ≤ 1 := by nlinarith [norm_nonneg (g.1 i i)]
      exact le_trans (Complex.abs_re_le_norm (g.1 i i)) hi_le
    exact neg_le_of_abs_le hnorm
  have hdiv : -1 ≤ g.1.trace.re / (N : ℝ) := by
    rw [le_div_iff₀ hNr_pos]; linarith
  have h2 : frobNormSq (g.1 - 1) / (2 * (N : ℝ)) ≤ 2 := by linarith
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

private theorem sun_trace_diff_sq_le_frobNormSq_sq_m45
    {N : ℕ} (hN1 : 1 ≤ N) (g₁ g₂ : SUN N) :
    (g₁.1.trace.re / (N : ℝ) - g₂.1.trace.re / (N : ℝ)) ^ 2 ≤
      ((frobNormSq (g₁.1 - 1)) ^ 2 + (frobNormSq (g₂.1 - 1)) ^ 2) /
        (4 * (N : ℝ) ^ 2) := by
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sun_trace_re_div_eq_one_sub_frobNormSq_m45 hN1 g₁,
    sun_trace_re_div_eq_one_sub_frobNormSq_m45 hN1 g₂]
  have ha : 0 ≤ frobNormSq (g₁.1 - 1) := frobNormSq_nonneg_m45 _
  have hb : 0 ≤ frobNormSq (g₂.1 - 1) := frobNormSq_nonneg_m45 _
  have hrew :
      (1 - frobNormSq (g₁.1 - 1) / (2 * (N : ℝ)) -
          (1 - frobNormSq (g₂.1 - 1) / (2 * (N : ℝ)))) ^ 2 =
        (frobNormSq (g₂.1 - 1) - frobNormSq (g₁.1 - 1)) ^ 2 / (4 * (N : ℝ) ^ 2) := by
    field_simp [hNr_ne]
    ring
  rw [hrew]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

private theorem blockCoarseSite_shiftSite_even_m45
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (μ : Fin 4) (heven : (x μ).val % 2 = 0) :
    blockCoarseSite (shiftSite x μ) = blockCoarseSite x := by
  ext α
  by_cases hα : α = μ
  · subst hα
    unfold blockCoarseSite shiftSite
    simp only [Function.update_self]
    have hlt_x : (x α).val < 2 * M α := (x α).val_lt
    have hlt1 : (x α).val + 1 < 2 * M α := by omega
    have hadd : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (2 * M α)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hadd, ZMod.val_natCast_of_lt hlt1]
    have hdiv : ((x α).val + 1) / 2 = (x α).val / 2 := by omega
    rw [hdiv]
  · unfold blockCoarseSite shiftSite
    simp [Function.update_of_ne hα]

private theorem blockCoarseSite_shiftSite_odd_m45
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (μ : Fin 4) (hodd : (x μ).val % 2 = 1) :
    blockCoarseSite (shiftSite x μ) = shiftSite (blockCoarseSite x) μ := by
  ext α
  by_cases hα : α = μ
  · subst hα
    unfold blockCoarseSite shiftSite
    simp only [Function.update_self]
    have hlt_x : (x α).val < 2 * M α := (x α).val_lt
    have hadd : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (2 * M α)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hadd]
    by_cases hwrap : (x α).val + 1 = 2 * M α
    · rw [hwrap]
      have hcast0 : ((2 * M α : ℕ) : ZMod (2 * M α)) = 0 := ZMod.natCast_self (2 * M α)
      rw [hcast0, ZMod.val_zero]
      have hq : (x α).val / 2 + 1 = M α := by omega
      have hcastM : (((x α).val / 2 : ℕ) : ZMod (M α)) + 1 =
          (((x α).val / 2 + 1 : ℕ) : ZMod (M α)) := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcastM, hq, ZMod.natCast_self (M α)]
      simp
    · have hlt1 : (x α).val + 1 < 2 * M α := by omega
      rw [ZMod.val_natCast_of_lt hlt1]
      have hdiv : ((x α).val + 1) / 2 = (x α).val / 2 + 1 := by omega
      rw [hdiv, Nat.cast_add, Nat.cast_one]
  · unfold blockCoarseSite shiftSite
    simp [Function.update_of_ne hα]

private theorem plaquetteHolonomy_prolongCoarseConfig_pointwise_m45
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (V : GaugeConfig N M) (p : Plaquette4D (fun α => 2 * M α)) :
    plaquetteHolonomy (prolongCoarseConfig V) p =
      if (p.1.1 p.1.2.1).val % 2 = 1 ∧ (p.1.1 p.1.2.2).val % 2 = 1 then
        plaquetteHolonomy V ⟨(blockCoarseSite p.1.1, p.1.2), p.2⟩
      else 1 := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  have hne : μ ≠ ν := ne_of_lt hμν
  have hsh_μ_ν : (shiftSite x μ ν).val % 2 = (x ν).val % 2 := by
    unfold shiftSite; rw [Function.update_of_ne hne.symm]
  have hsh_ν_μ : (shiftSite x ν μ).val % 2 = (x μ).val % 2 := by
    unfold shiftSite; rw [Function.update_of_ne hne]
  have hμ_cases : (x μ).val % 2 = 0 ∨ (x μ).val % 2 = 1 := by omega
  have hν_cases : (x ν).val % 2 = 0 ∨ (x ν).val % 2 = 1 := by omega
  dsimp only
  unfold plaquetteHolonomy prolongCoarseConfig
  dsimp only
  rw [hsh_μ_ν, hsh_ν_μ]
  rcases hμ_cases with hμ0 | hμ1 <;> rcases hν_cases with hν0 | hν1
  · simp [hμ0, hν0]
  · rw [blockCoarseSite_shiftSite_even_m45 x μ hμ0]
    simp [hμ0, hν1]
  · rw [blockCoarseSite_shiftSite_even_m45 x ν hν0]
    simp [hμ1, hν0]
  · rw [blockCoarseSite_shiftSite_odd_m45 x μ hμ1,
      blockCoarseSite_shiftSite_odd_m45 x ν hν1]
    simp [hμ1, hν1]

private theorem plaquetteHolonomy_prolongRGScale_dichotomy_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ∀ p : Plaquette4D (rgScaleLattice k M),
      (∀ V : GaugeConfig N M, plaquetteHolonomy (prolongRGScale k V) p = 1) ∨
        ∃ pc : Plaquette4D M,
          ∀ V : GaugeConfig N M,
            plaquetteHolonomy (prolongRGScale k V) p = plaquetteHolonomy V pc := by
  induction k with
  | zero =>
      intro p
      exact Or.inr ⟨p, fun _ => rfl⟩
  | succ k ih =>
      intro p
      let M' := rgScaleLattice k M
      have hstep : ∀ V : GaugeConfig N M,
          plaquetteHolonomy (prolongRGScale (k + 1) V) p =
            if (p.1.1 p.1.2.1).val % 2 = 1 ∧ (p.1.1 p.1.2.2).val % 2 = 1 then
              plaquetteHolonomy (prolongRGScale k V) ⟨(blockCoarseSite p.1.1, p.1.2), p.2⟩
            else 1 :=
        fun V => plaquetteHolonomy_prolongCoarseConfig_pointwise_m45 (prolongRGScale k V) p
      by_cases hodd : (p.1.1 p.1.2.1).val % 2 = 1 ∧ (p.1.1 p.1.2.2).val % 2 = 1
      · rcases ih ⟨(blockCoarseSite p.1.1, p.1.2), p.2⟩ with h1 | ⟨pc, hpc⟩
        · refine Or.inl fun V => ?_
          rw [hstep V, h1 V]; simp [hodd]
        · refine Or.inr ⟨pc, fun V => ?_⟩
          rw [hstep V, hpc V]; simp [hodd]
      · refine Or.inl fun V => ?_
        rw [hstep V]; simp [hodd]

private theorem wilsonAction_prolongRGScale_m45
    {N : ℕ} (hN1 : 1 ≤ N) (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (V : GaugeConfig N M) :
    wilsonAction β (prolongRGScale k V) = ((4 : ℝ) ^ k) * wilsonAction β V := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, prolongRGScale]
      simp
  | succ k ih =>
      change wilsonAction β (prolongCoarseConfig (prolongRGScale k V)) =
        ((4 : ℝ) ^ (k + 1)) * wilsonAction β V
      have h1 :=
        ((blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
          (N := N) (M := rgScaleLattice k M)).2.2.2.2 hN1 β (prolongRGScale k V)).1
      rw [h1, ih, pow_succ']
      ring

private theorem shiftSite_comm_m45 {L : Fin 4 → ℕ}
    (x : Site4D L) (μ ν : Fin 4) :
    shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ := by
  by_cases hμν : μ = ν
  · subst hμν; rfl
  · unfold shiftSite
    have h1 : Function.update x μ (x μ + 1) ν = x ν := Function.update_of_ne (Ne.symm hμν) _ _
    have h2 : Function.update x ν (x ν + 1) μ = x μ := Function.update_of_ne hμν _ _
    rw [h1, h2]
    exact Function.update_comm hμν (x μ + 1) (x ν + 1) x

private theorem shift_shift_embedEvenSite_m45
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (y : Site4D M) (μ : Fin 4) :
    shiftSite (shiftSite (embedEvenSite y) μ) μ = embedEvenSite (shiftSite y μ) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    unfold shiftSite embedEvenSite
    simp only [Function.update_self]
    have hlt : (y α).val < M α := (y α).val_lt
    have hadd_y : y α + 1 = (((y α).val + 1 : ℕ) : ZMod (M α)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hadd_y]
    by_cases hwrap : (y α).val + 1 = M α
    · rw [hwrap, ZMod.natCast_self (M α), ZMod.val_zero]
      have h2 : (((2 * (y α).val : ℕ) : ZMod (2 * M α)) + 1) + 1 =
          (((2 * (y α).val + 2 : ℕ) : ZMod (2 * M α))) := by
        push_cast; ring
      rw [h2]
      have h2M : 2 * (y α).val + 2 = 2 * M α := by omega
      rw [h2M, ZMod.natCast_self (2 * M α)]
      simp
    · have hlt1 : (y α).val + 1 < M α := by omega
      rw [ZMod.val_natCast_of_lt hlt1]
      push_cast
      ring
  · unfold shiftSite embedEvenSite
    simp [Function.update_of_ne hα]

private theorem frobNormSq_add_le_two_mul_m45 {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  have hpt : ∀ i j : Fin N, ‖(A + B) i j‖ ^ 2 ≤ 2 * ‖A i j‖ ^ 2 + 2 * ‖B i j‖ ^ 2 := by
    intro i j
    have htri : ‖(A + B) i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le (A i j) (B i j)
    have hnn : 0 ≤ ‖(A + B) i j‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]
  unfold frobNormSq
  have hinner : ∀ i : Fin N,
      (∑ j : Fin N, ‖(A + B) i j‖ ^ 2) ≤
        2 * (∑ j : Fin N, ‖A i j‖ ^ 2) + 2 * (∑ j : Fin N, ‖B i j‖ ^ 2) := by
    intro i
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun j _ => hpt i j
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have houter := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hinner i
  rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at houter

private theorem frobNormSq_mul_sub_le_two_m45 {N : ℕ}
    (A₁ B₁ A₂ B₂ : SUN N) :
    frobNormSq ((A₁ * B₁).1 - (A₂ * B₂).1) ≤
      2 * frobNormSq (A₁.1 - A₂.1) + 2 * frobNormSq (B₁.1 - B₂.1) := by
  have hsplit : (A₁ * B₁).1 - (A₂ * B₂).1 =
      (A₁.1 - A₂.1) * B₁.1 + A₂.1 * (B₁.1 - B₂.1) := by
    change A₁.1 * B₁.1 - A₂.1 * B₂.1 = _
    noncomm_ring
  rw [hsplit]
  have h2 := frobNormSq_add_le_two_mul_m45 ((A₁.1 - A₂.1) * B₁.1) (A₂.1 * (B₁.1 - B₂.1))
  rw [frobNormSq_mul_unitary_right (A₁.1 - A₂.1)
        (Matrix.mem_specialUnitaryGroup_iff.mp B₁.2).1,
      frobNormSq_unitary_mul_left
        (Matrix.mem_specialUnitaryGroup_iff.mp A₂.2).1 (B₁.1 - B₂.1)] at h2
  exact h2

private theorem frobNormSq_conj_sub_one_m45 {N : ℕ}
    (g u : SUN N) :
    frobNormSq ((g * u * g⁻¹).1 - 1) = frobNormSq (u.1 - 1) := by
  have h1 : (g * u * g⁻¹).1 - 1 = g.1 * (u.1 - 1) * (g⁻¹).1 := by
    have hginv : g.1 * (g⁻¹).1 = 1 := by
      change (g * g⁻¹).1 = 1
      rw [mul_inv_cancel]; rfl
    change g.1 * u.1 * (g⁻¹).1 - 1 = _
    noncomm_ring [hginv]
  rw [h1,
    frobNormSq_mul_unitary_right (g.1 * (u.1 - 1))
      (Matrix.mem_specialUnitaryGroup_iff.mp g⁻¹.2).1,
    frobNormSq_unitary_mul_left
      (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1 (u.1 - 1)]

private theorem pureDecimated_plaquette_frobNormSq_and_sq_le_m45
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) (pc : Plaquette4D M) :
    let y := pc.1.1
    let μ := pc.1.2.1
    let ν := pc.1.2.2
    let hμν := pc.2
    let x00 := embedEvenSite y
    let x10 := shiftSite x00 μ
    let x01 := shiftSite x00 ν
    let x11 := shiftSite x10 ν
    let p00 : Plaquette4D (fun α => 2 * M α) := ⟨(x00, (μ, ν)), hμν⟩
    let p10 : Plaquette4D (fun α => 2 * M α) := ⟨(x10, (μ, ν)), hμν⟩
    let p01 : Plaquette4D (fun α => 2 * M α) := ⟨(x01, (μ, ν)), hμν⟩
    let p11 : Plaquette4D (fun α => 2 * M α) := ⟨(x11, (μ, ν)), hμν⟩
    frobNormSq ((plaquetteHolonomy (pureDecimatedGaugeConfig U) pc).1 - 1) ≤
      4 * (frobNormSq ((plaquetteHolonomy U p00).1 - 1) +
        frobNormSq ((plaquetteHolonomy U p01).1 - 1) +
        frobNormSq ((plaquetteHolonomy U p10).1 - 1) +
        frobNormSq ((plaquetteHolonomy U p11).1 - 1)) ∧
    (frobNormSq ((plaquetteHolonomy (pureDecimatedGaugeConfig U) pc).1 - 1)) ^ 2 ≤
      64 * ((frobNormSq ((plaquetteHolonomy U p00).1 - 1)) ^ 2 +
        (frobNormSq ((plaquetteHolonomy U p01).1 - 1)) ^ 2 +
        (frobNormSq ((plaquetteHolonomy U p10).1 - 1)) ^ 2 +
        (frobNormSq ((plaquetteHolonomy U p11).1 - 1)) ^ 2) := by
  rcases pc with ⟨⟨y, μ, ν⟩, hμν⟩
  dsimp only
  let x00 := embedEvenSite y
  let x10 := shiftSite x00 μ
  let x01 := shiftSite x00 ν
  let x11 := shiftSite x10 ν
  let p00 : Plaquette4D (fun α => 2 * M α) := ⟨(x00, (μ, ν)), hμν⟩
  let p10 : Plaquette4D (fun α => 2 * M α) := ⟨(x10, (μ, ν)), hμν⟩
  let p01 : Plaquette4D (fun α => 2 * M α) := ⟨(x01, (μ, ν)), hμν⟩
  let p11 : Plaquette4D (fun α => 2 * M α) := ⟨(x11, (μ, ν)), hμν⟩
  let a0 := U (x00, μ)
  let v0 := U (x10, ν)
  let d0 := U (x00, ν)
  let Q1 := a0 * plaquetteHolonomy U p10 * a0⁻¹
  let Q2 := (a0 * v0) * plaquetteHolonomy U p11 * (a0 * v0)⁻¹
  let Q3 := plaquetteHolonomy U p00
  let Q4 := d0 * plaquetteHolonomy U p01 * d0⁻¹
  have hlasso :
      plaquetteHolonomy (pureDecimatedGaugeConfig U) ⟨(y, (μ, ν)), hμν⟩ =
        (Q1 * Q2) * (Q3 * Q4) := by
    have hs_top :
        shiftSite (shiftSite (shiftSite (embedEvenSite y) ν) ν) μ =
          shiftSite (shiftSite (shiftSite (embedEvenSite y) μ) ν) ν := by
      rw [shiftSite_comm_m45 (shiftSite (embedEvenSite y) ν) ν μ,
        shiftSite_comm_m45 (embedEvenSite y) ν μ]
    have hs_right :
        shiftSite (shiftSite (shiftSite (embedEvenSite y) μ) μ) ν =
          shiftSite (shiftSite (shiftSite (embedEvenSite y) μ) ν) μ :=
      shiftSite_comm_m45 (shiftSite (embedEvenSite y) μ) μ ν
    have hs_mid :
        shiftSite (shiftSite (embedEvenSite y) ν) μ =
          shiftSite (shiftSite (embedEvenSite y) μ) ν :=
      shiftSite_comm_m45 (embedEvenSite y) ν μ
    dsimp only [Q1, Q2, Q3, Q4, a0, v0, d0, p00, p10, p01, p11]
    unfold plaquetteHolonomy pureDecimatedGaugeConfig
    dsimp only [x00, x10, x01, x11]
    rw [← shift_shift_embedEvenSite_m45 y μ,
      ← shift_shift_embedEvenSite_m45 y ν,
      hs_right, hs_top, hs_mid]
    group
  have h1_4 : (1 : Matrix (Fin N) (Fin N) ℂ) = (((1 * 1) * (1 * 1) : SUN N)).1 := by simp
  have h1_2 : (1 : Matrix (Fin N) (Fin N) ℂ) = ((1 * 1 : SUN N)).1 := by simp
  have hmain1 :
      frobNormSq (((Q1 * Q2) * (Q3 * Q4)).1 - 1) ≤
        4 * (frobNormSq ((plaquetteHolonomy U p00).1 - 1) +
          frobNormSq ((plaquetteHolonomy U p01).1 - 1) +
          frobNormSq ((plaquetteHolonomy U p10).1 - 1) +
          frobNormSq ((plaquetteHolonomy U p11).1 - 1)) := by
    have ha : frobNormSq (((Q1 * Q2) * (Q3 * Q4)).1 - ((1 * 1) * (1 * 1) : SUN N).1) ≤
        2 * frobNormSq ((Q1 * Q2).1 - (1 * 1 : SUN N).1) +
          2 * frobNormSq ((Q3 * Q4).1 - (1 * 1 : SUN N).1) :=
      frobNormSq_mul_sub_le_two_m45 (Q1 * Q2) (Q3 * Q4) (1 * 1) (1 * 1)
    have hb := frobNormSq_mul_sub_le_two_m45 Q1 Q2 1 1
    have hc := frobNormSq_mul_sub_le_two_m45 Q3 Q4 1 1
    rw [← h1_4] at ha
    rw [← h1_2] at ha hb hc
    have hq1 : frobNormSq (Q1.1 - (1 : SUN N).1) = frobNormSq ((plaquetteHolonomy U p10).1 - 1) :=
      frobNormSq_conj_sub_one_m45 a0 (plaquetteHolonomy U p10)
    have hq2 : frobNormSq (Q2.1 - (1 : SUN N).1) = frobNormSq ((plaquetteHolonomy U p11).1 - 1) :=
      frobNormSq_conj_sub_one_m45 (a0 * v0) (plaquetteHolonomy U p11)
    have hq3 : frobNormSq (Q3.1 - (1 : SUN N).1) = frobNormSq ((plaquetteHolonomy U p00).1 - 1) :=
      rfl
    have hq4 : frobNormSq (Q4.1 - (1 : SUN N).1) = frobNormSq ((plaquetteHolonomy U p01).1 - 1) :=
      frobNormSq_conj_sub_one_m45 d0 (plaquetteHolonomy U p01)
    refine le_trans ha (le_trans (add_le_add
      (mul_le_mul_of_nonneg_left hb (by norm_num))
      (mul_le_mul_of_nonneg_left hc (by norm_num))) ?_)
    rw [hq1, hq2, hq3, hq4]
    exact le_of_eq (by ring)
  rw [hlasso]
  refine ⟨hmain1, ?_⟩
  have hnn : 0 ≤ frobNormSq (((Q1 * Q2) * (Q3 * Q4)).1 - 1) := frobNormSq_nonneg_m45 _
  let s0 := frobNormSq ((plaquetteHolonomy U p00).1 - 1)
  let s1 := frobNormSq ((plaquetteHolonomy U p01).1 - 1)
  let s2 := frobNormSq ((plaquetteHolonomy U p10).1 - 1)
  let s3 := frobNormSq ((plaquetteHolonomy U p11).1 - 1)
  have hs_nn : 0 ≤ 4 * (s0 + s1 + s2 + s3) := by
    dsimp only [s0, s1, s2, s3]
    linarith [frobNormSq_nonneg_m45 ((plaquetteHolonomy U p00).1 - 1),
      frobNormSq_nonneg_m45 ((plaquetteHolonomy U p01).1 - 1),
      frobNormSq_nonneg_m45 ((plaquetteHolonomy U p10).1 - 1),
      frobNormSq_nonneg_m45 ((plaquetteHolonomy U p11).1 - 1)]
  have hsq1 :
      (frobNormSq (((Q1 * Q2) * (Q3 * Q4)).1 - 1)) ^ 2 ≤ (4 * (s0 + s1 + s2 + s3)) ^ 2 := by
    nlinarith
  have hcs4 : (4 * (s0 + s1 + s2 + s3)) ^ 2 ≤ 64 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2) := by
    nlinarith [sq_nonneg (s0 - s1), sq_nonneg (s0 - s2), sq_nonneg (s0 - s3),
      sq_nonneg (s1 - s2), sq_nonneg (s1 - s3), sq_nonneg (s2 - s3)]
  exact le_trans hsq1 hcs4

private theorem continuous_frobNormSq_plaquette_m45
    {N : ℕ} {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
  unfold frobNormSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hentry : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1 - 1) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_plaquetteHolonomy p).subtype_val.sub continuous_const))
  exact hentry.norm.pow 2

private theorem continuous_pureDecimatedGaugeConfig_m45
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Continuous (pureDecimatedGaugeConfig (N := N) (M := M)) :=
  (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade (N := N) 1 (M := M)).1.2.1

private theorem wilsonExpectation_mono_cont_m45
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    (f g : GaugeConfig N L → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ U, f U ≤ g U) :
    wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
  unfold wilsonExpectation
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
  have hbw : Continuous (boltzmannWeight (N := N) (L := L) β) := continuous_boltzmannWeight β
  exact integral_mono
    ((hf.mul hbw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg.mul hbw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun U => mul_le_mul_of_nonneg_right (hle U) (le_of_lt (boltzmannWeight_pos β U))

private theorem pureRGDecimate_plaquette_moments_le_m45
    {N : ℕ} {L₀ : Fin 4 → ℕ} [∀ α, NeZero (L₀ α)] (β : ℝ) :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
      {Ψ : GaugeConfig N L₀ → GaugeConfig N (rgScaleLattice k M)}
      (_hΨ : Continuous Ψ) {B₁ B₂ : ℝ}
      (_h1 : ∀ q : Plaquette4D (rgScaleLattice k M),
        wilsonExpectation N L₀ β
          (fun ω => frobNormSq ((plaquetteHolonomy (Ψ ω) q).1 - 1)) ≤ B₁)
      (_h2 : ∀ q : Plaquette4D (rgScaleLattice k M),
        wilsonExpectation N L₀ β
          (fun ω => (frobNormSq ((plaquetteHolonomy (Ψ ω) q).1 - 1)) ^ 2) ≤ B₂)
      (pc : Plaquette4D M),
      wilsonExpectation N L₀ β
        (fun ω => frobNormSq ((plaquetteHolonomy (pureRGDecimate k (Ψ ω)) pc).1 - 1)) ≤
        ((16 : ℝ) ^ k) * B₁ ∧
      wilsonExpectation N L₀ β
        (fun ω => (frobNormSq ((plaquetteHolonomy (pureRGDecimate k (Ψ ω)) pc).1 - 1)) ^ 2) ≤
        ((256 : ℝ) ^ k) * B₂ := by
  intro k
  induction k with
  | zero =>
      intro M _ Ψ _ B₁ B₂ h1 h2 pc
      dsimp only [rgScaleLattice, pureRGDecimate] at h1 h2 ⊢
      simpa only [pow_zero, one_mul] using ⟨h1 pc, h2 pc⟩
  | succ k ih =>
      intro M _ Ψ hΨ B₁ B₂ h1 h2 pc
      let M' := rgScaleLattice k M
      have hΨ_step : Continuous (fun ω : GaugeConfig N L₀ => pureDecimatedGaugeConfig (Ψ ω)) :=
        (continuous_pureDecimatedGaugeConfig_m45 (M := M')).comp hΨ
      have hstep1 : ∀ q : Plaquette4D M',
          wilsonExpectation N L₀ β
            (fun ω => frobNormSq ((plaquetteHolonomy (pureDecimatedGaugeConfig (Ψ ω)) q).1 - 1)) ≤
          16 * B₁ := by
        intro q
        let y := q.1.1; let μ := q.1.2.1; let ν := q.1.2.2; let hμν := q.2
        let x00 := embedEvenSite y
        let x10 := shiftSite x00 μ
        let x01 := shiftSite x00 ν
        let x11 := shiftSite x10 ν
        let p00 : Plaquette4D (rgScaleLattice (k + 1) M) := ⟨(x00, (μ, ν)), hμν⟩
        let p10 : Plaquette4D (rgScaleLattice (k + 1) M) := ⟨(x10, (μ, ν)), hμν⟩
        let p01 : Plaquette4D (rgScaleLattice (k + 1) M) := ⟨(x01, (μ, ν)), hμν⟩
        let p11 : Plaquette4D (rgScaleLattice (k + 1) M) := ⟨(x11, (μ, ν)), hμν⟩
        let f0 : GaugeConfig N L₀ → ℝ := fun ω => frobNormSq ((plaquetteHolonomy (Ψ ω) p00).1 - 1)
        let f1 : GaugeConfig N L₀ → ℝ := fun ω => frobNormSq ((plaquetteHolonomy (Ψ ω) p01).1 - 1)
        let f2 : GaugeConfig N L₀ → ℝ := fun ω => frobNormSq ((plaquetteHolonomy (Ψ ω) p10).1 - 1)
        let f3 : GaugeConfig N L₀ → ℝ := fun ω => frobNormSq ((plaquetteHolonomy (Ψ ω) p11).1 - 1)
        have cf0 : Continuous f0 := (continuous_frobNormSq_plaquette_m45 p00).comp hΨ
        have cf1 : Continuous f1 := (continuous_frobNormSq_plaquette_m45 p01).comp hΨ
        have cf2 : Continuous f2 := (continuous_frobNormSq_plaquette_m45 p10).comp hΨ
        have cf3 : Continuous f3 := (continuous_frobNormSq_plaquette_m45 p11).comp hΨ
        have hm := wilsonExpectation_mono_cont_m45 β
          (fun ω => frobNormSq ((plaquetteHolonomy (pureDecimatedGaugeConfig (Ψ ω)) q).1 - 1))
          (fun ω => 4 * (((f0 ω + f1 ω) + f2 ω) + f3 ω))
          ((continuous_frobNormSq_plaquette_m45 q).comp hΨ_step)
          (continuous_const.mul (((cf0.add cf1).add cf2).add cf3))
          (fun ω => (pureDecimated_plaquette_frobNormSq_and_sq_le_m45 (Ψ ω) q).1)
        rw [wilsonExpectation_const_mul,
          wilsonExpectation_add β (f := fun ω => (f0 ω + f1 ω) + f2 ω) (g := f3)
            ((cf0.add cf1).add cf2) cf3,
          wilsonExpectation_add β (f := fun ω => f0 ω + f1 ω) (g := f2)
            (cf0.add cf1) cf2,
          wilsonExpectation_add β (f := f0) (g := f1) cf0 cf1] at hm
        linarith [h1 p00, h1 p01, h1 p10, h1 p11]
      have hstep2 : ∀ q : Plaquette4D M',
          wilsonExpectation N L₀ β
            (fun ω =>
              (frobNormSq ((plaquetteHolonomy (pureDecimatedGaugeConfig (Ψ ω)) q).1 - 1)) ^ 2) ≤
          256 * B₂ := by
        intro q
        let y := q.1.1; let μ := q.1.2.1; let ν := q.1.2.2; let hμν := q.2
        let x00 := embedEvenSite y
        let x10 := shiftSite x00 μ
        let x01 := shiftSite x00 ν
        let x11 := shiftSite x10 ν
        let p00 : Plaquette4D (rgScaleLattice (k + 1) M) := ⟨(x00, (μ, ν)), hμν⟩
        let p10 : Plaquette4D (rgScaleLattice (k + 1) M) := ⟨(x10, (μ, ν)), hμν⟩
        let p01 : Plaquette4D (rgScaleLattice (k + 1) M) := ⟨(x01, (μ, ν)), hμν⟩
        let p11 : Plaquette4D (rgScaleLattice (k + 1) M) := ⟨(x11, (μ, ν)), hμν⟩
        let g0 : GaugeConfig N L₀ → ℝ :=
          fun ω => (frobNormSq ((plaquetteHolonomy (Ψ ω) p00).1 - 1)) ^ 2
        let g1 : GaugeConfig N L₀ → ℝ :=
          fun ω => (frobNormSq ((plaquetteHolonomy (Ψ ω) p01).1 - 1)) ^ 2
        let g2 : GaugeConfig N L₀ → ℝ :=
          fun ω => (frobNormSq ((plaquetteHolonomy (Ψ ω) p10).1 - 1)) ^ 2
        let g3 : GaugeConfig N L₀ → ℝ :=
          fun ω => (frobNormSq ((plaquetteHolonomy (Ψ ω) p11).1 - 1)) ^ 2
        have cg0 : Continuous g0 := ((continuous_frobNormSq_plaquette_m45 p00).comp hΨ).pow 2
        have cg1 : Continuous g1 := ((continuous_frobNormSq_plaquette_m45 p01).comp hΨ).pow 2
        have cg2 : Continuous g2 := ((continuous_frobNormSq_plaquette_m45 p10).comp hΨ).pow 2
        have cg3 : Continuous g3 := ((continuous_frobNormSq_plaquette_m45 p11).comp hΨ).pow 2
        have hm := wilsonExpectation_mono_cont_m45 β
          (fun ω =>
            (frobNormSq ((plaquetteHolonomy (pureDecimatedGaugeConfig (Ψ ω)) q).1 - 1)) ^ 2)
          (fun ω => 64 * (((g0 ω + g1 ω) + g2 ω) + g3 ω))
          (((continuous_frobNormSq_plaquette_m45 q).comp hΨ_step).pow 2)
          (continuous_const.mul (((cg0.add cg1).add cg2).add cg3))
          (fun ω => (pureDecimated_plaquette_frobNormSq_and_sq_le_m45 (Ψ ω) q).2)
        rw [wilsonExpectation_const_mul,
          wilsonExpectation_add β (f := fun ω => (g0 ω + g1 ω) + g2 ω) (g := g3)
            ((cg0.add cg1).add cg2) cg3,
          wilsonExpectation_add β (f := fun ω => g0 ω + g1 ω) (g := g2)
            (cg0.add cg1) cg2,
          wilsonExpectation_add β (f := g0) (g := g1) cg0 cg1] at hm
        linarith [h2 p00, h2 p01, h2 p10, h2 p11]
      rcases ih hΨ_step hstep1 hstep2 pc with ⟨hi1, hi2⟩
      refine ⟨?_, ?_⟩
      · calc wilsonExpectation N L₀ β
              (fun ω => frobNormSq ((plaquetteHolonomy (pureRGDecimate (k + 1) (Ψ ω)) pc).1 - 1))
            ≤ ((16 : ℝ) ^ k) * (16 * B₁) := hi1
          _ = ((16 : ℝ) ^ (k + 1)) * B₁ := by rw [pow_succ]; ring
      · calc wilsonExpectation N L₀ β
              (fun ω =>
                (frobNormSq ((plaquetteHolonomy (pureRGDecimate (k + 1) (Ψ ω)) pc).1 - 1)) ^ 2)
            ≤ ((256 : ℝ) ^ k) * (256 * B₂) := hi2
          _ = ((256 : ℝ) ^ (k + 1)) * B₂ := by rw [pow_succ]; ring

private theorem wilsonExpectation_finset_sum_m45
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → GaugeConfig N L → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ s, f i U) =
      ∑ i ∈ s, wilsonExpectation N L β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold wilsonExpectation
      simp only [zero_mul, MeasureTheory.integral_zero, zero_div]
  | @insert a s ha ih =>
      have ha_c : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have hs_c : Continuous (fun U => ∑ i ∈ s, f i U) :=
        continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfn : (fun U : GaugeConfig N L => ∑ i ∈ insert a s, f i U) =
          fun U => f a U + ∑ i ∈ s, f i U := by
        funext U; exact Finset.sum_insert ha
      rw [hfn, wilsonExpectation_add β ha_c hs_c,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem fine_plaquette_first_and_second_moment_le_m45
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M_half : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, L α = 2 * M_half α) (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (q : Plaquette4D L) :
    wilsonExpectation N L β
      (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)) ≤
        (12 * (N : ℝ) * Real.exp (stage1CancelRate N / 6)) / β ∧
    wilsonExpectation N L β
      (fun U => (frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2) ≤
        (288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
  classical
  have hm1 := joint_plaquette_frobNormSq_moment_le hN heven hM2 hβ hlogLs ({q} : Finset _) 1
  have hm2 := joint_plaquette_frobNormSq_moment_le hN heven hM2 hβ hlogLs ({q} : Finset _) 2
  simp only [Finset.prod_singleton, Finset.card_singleton, mul_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, one_mul] at hm1 hm2
  refine ⟨?_, ?_⟩
  · exact le_trans hm1 (le_of_eq (by ring))
  · exact le_trans hm2 (le_of_eq (by ring))

private theorem continuous_sq_fn_m45
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => (f x) ^ 2) :=
  hf.pow 2

private theorem continuous_const_mul_fn_m45
    {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => c * f x) :=
  continuous_const.mul hf

private theorem singlePlaquette_prolongRGScale_diff_sq_expect_le_m45
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, rgScaleLattice k M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    (p : Plaquette4D (rgScaleLattice k M)) :
    wilsonExpectation N (rgScaleLattice k M) β
      (fun U =>
        ((plaquetteHolonomy U p).1.trace.re / (N : ℝ) -
          (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p).1.trace.re /
            (N : ℝ)) ^ 2) ≤
      (72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_ne : β ≠ 0 := by linarith
  let B₁ : ℝ := (12 * (N : ℝ) * Real.exp (stage1CancelRate N / 6)) / β
  let B₂ : ℝ := (288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hfine1 : ∀ q : Plaquette4D (rgScaleLattice k M),
      wilsonExpectation N (rgScaleLattice k M) β
        (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)) ≤ B₁ :=
    fun q => (fine_plaquette_first_and_second_moment_le_m45 hN heven hM2 hβ hlogLs q).1
  have hfine2 : ∀ q : Plaquette4D (rgScaleLattice k M),
      wilsonExpectation N (rgScaleLattice k M) β
        (fun U => (frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2) ≤ B₂ :=
    fun q => (fine_plaquette_first_and_second_moment_le_m45 hN heven hM2 hβ hlogLs q).2
  have hcont_pure :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade (N := N) k (M := M)).1.2.1
  have hcont_prol :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade (N := N) k (M := M)).1.2.2.1
  have hcont_lhs :
      Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
        ((plaquetteHolonomy U p).1.trace.re / (N : ℝ) -
          (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p).1.trace.re /
            (N : ℝ)) ^ 2) := by
    have c1 : Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
        (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) :=
      (Complex.continuous_re.comp (continuous_plaquetteHolonomy p).subtype_val.matrix_trace).div_const _
    have c2 : Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
        (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p).1.trace.re / (N : ℝ)) :=
      c1.comp (hcont_prol.comp hcont_pure)
    exact (c1.sub c2).pow 2
  rcases plaquetteHolonomy_prolongRGScale_dichotomy_m45 (N := N) k p with h1 | ⟨pc, hpc⟩
  · have hpt : ∀ U : GaugeConfig N (rgScaleLattice k M),
        ((plaquetteHolonomy U p).1.trace.re / (N : ℝ) -
          (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p).1.trace.re /
            (N : ℝ)) ^ 2 ≤
        (1 / (4 * (N : ℝ) ^ 2)) * (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2 := by
      intro U
      have hd := sun_trace_diff_sq_le_frobNormSq_sq_m45 hN1
        (plaquetteHolonomy U p) (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p)
      have h0 : frobNormSq
          ((plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p).1 - 1) = 0 := by
        rw [h1 (pureRGDecimate k U)]
        change frobNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - 1) = 0
        rw [sub_self]; exact frobNormSq_zero_m45
      rw [h0] at hd
      exact le_trans hd (le_of_eq (by ring))
    have hm := wilsonExpectation_mono_cont_m45 β
      (fun U =>
        ((plaquetteHolonomy U p).1.trace.re / (N : ℝ) -
          (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p).1.trace.re /
            (N : ℝ)) ^ 2)
      (fun U => (1 / (4 * (N : ℝ) ^ 2)) * (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2)
      hcont_lhs
      (continuous_const_mul_fn_m45 (1 / (4 * (N : ℝ) ^ 2))
        (continuous_sq_fn_m45 (continuous_frobNormSq_plaquette_m45 p))) hpt
    rw [wilsonExpectation_const_mul] at hm
    have hfp := hfine2 p
    have hstep1 :
        (1 / (4 * (N : ℝ) ^ 2)) * B₂ ≤
          (72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
      have hrew : (1 / (4 * (N : ℝ) ^ 2)) * B₂ =
          (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
        dsimp only [B₂]; field_simp [hNr_ne, hβ_ne]; ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg β)
      have h256 : (0 : ℝ) ≤ (256 : ℝ) ^ k := by positivity
      have hexp : 0 < Real.exp (stage1CancelRate N / 6) := Real.exp_pos _
      nlinarith
    exact le_trans hm (le_trans (mul_le_mul_of_nonneg_left hfp (by positivity)) hstep1)
  · have hcoarse2 :
        wilsonExpectation N (rgScaleLattice k M) β
          (fun U => (frobNormSq ((plaquetteHolonomy (pureRGDecimate k U) pc).1 - 1)) ^ 2) ≤
          ((256 : ℝ) ^ k) * B₂ :=
      (pureRGDecimate_plaquette_moments_le_m45 β k continuous_id hfine1 hfine2 pc).2
    have hpt : ∀ U : GaugeConfig N (rgScaleLattice k M),
        ((plaquetteHolonomy U p).1.trace.re / (N : ℝ) -
          (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p).1.trace.re /
            (N : ℝ)) ^ 2 ≤
        (1 / (4 * (N : ℝ) ^ 2)) *
          ((frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2 +
            (frobNormSq ((plaquetteHolonomy (pureRGDecimate k U) pc).1 - 1)) ^ 2) := by
      intro U
      have hd := sun_trace_diff_sq_le_frobNormSq_sq_m45 hN1
        (plaquetteHolonomy U p) (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p)
      have hpc_eq :
          frobNormSq ((plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p).1 - 1) =
            frobNormSq ((plaquetteHolonomy (pureRGDecimate k U) pc).1 - 1) := by
        rw [hpc (pureRGDecimate k U)]
      rw [hpc_eq] at hd
      exact le_trans hd (le_of_eq (by ring))
    have c_p : Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
        (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2) :=
      continuous_sq_fn_m45 (continuous_frobNormSq_plaquette_m45 p)
    have c_pc : Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
        (frobNormSq ((plaquetteHolonomy (pureRGDecimate k U) pc).1 - 1)) ^ 2) :=
      continuous_sq_fn_m45 ((continuous_frobNormSq_plaquette_m45 pc).comp hcont_pure)
    have hm := wilsonExpectation_mono_cont_m45 β
      (fun U =>
        ((plaquetteHolonomy U p).1.trace.re / (N : ℝ) -
          (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p).1.trace.re /
            (N : ℝ)) ^ 2)
      (fun U =>
        (1 / (4 * (N : ℝ) ^ 2)) *
          ((frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2 +
            (frobNormSq ((plaquetteHolonomy (pureRGDecimate k U) pc).1 - 1)) ^ 2))
      hcont_lhs
      (continuous_const_mul_fn_m45 (1 / (4 * (N : ℝ) ^ 2)) (c_p.add c_pc)) hpt
    rw [wilsonExpectation_const_mul, wilsonExpectation_add β c_p c_pc] at hm
    have hfp := hfine2 p
    calc wilsonExpectation N (rgScaleLattice k M) β
            (fun U =>
              ((plaquetteHolonomy U p).1.trace.re / (N : ℝ) -
                (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) p).1.trace.re /
                  (N : ℝ)) ^ 2)
        ≤ (1 / (4 * (N : ℝ) ^ 2)) * (B₂ + ((256 : ℝ) ^ k) * B₂) :=
          le_trans hm (mul_le_mul_of_nonneg_left (add_le_add hfp hcoarse2) (by positivity))
      _ = (72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
          dsimp only [B₂]
          field_simp [hNr_ne, hβ_ne]
          ring

private theorem pythagoras_upper_from_prolongDiff_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {F : GaugeConfig N (rgScaleLattice k M) → ℝ} (hF_cont : Continuous F)
    (hF_gauge : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, F (gaugeTransform Γ U) = F U)
    {B : ℝ}
    (hdiff :
      wilsonExpectation N (rgScaleLattice k M) β
        (fun U => (F U - F (prolongRGScale k (pureRGDecimate k U))) ^ 2) ≤ B) :
    let w0 := boltzmannWeight (N := N) (L := rgScaleLattice k M) β
    let wk := iteratedPushWeight k w0
    let Ek := iteratedCondExpectation k w0 F
    iteratedExpectedUVVarianceSum k w0 F +
        weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) ≤ B ∧
    iteratedExpectedUVVarianceSum k w0 F ≤ B ∧
    weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) ≤ B ∧
    ∀ τ : ℕ,
      |sliceConnectedCorrelator N (rgScaleLattice k M) β F (2 ^ k * τ) -
          weightedConnectedCorrelator wk Ek τ| ≤ B := by
  let w0 := boltzmannWeight (N := N) (L := rgScaleLattice k M) β
  let wk := iteratedPushWeight k w0
  let Ek := iteratedCondExpectation k w0 F
  have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
  have hw0_pos : ∀ U : GaugeConfig N (rgScaleLattice k M), 0 < w0 U := boltzmannWeight_pos β
  have hw0_gauge :
      ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N)
        (U : GaugeConfig N (rgScaleLattice k M)),
        w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hprol_cont : Continuous (prolongRGScale (N := N) (M := M) k) := hcas.1.2.2.1
  rcases hcas.2.1 hw0_cont hw0_pos hw0_gauge with
    ⟨hkw_cont, hkw_pos, hkw_int, _, _, hkF⟩
  rcases hkF hF_cont hF_gauge with
    ⟨_, _, huv_nn, _, _, _, hpyth⟩
  have hG_cont : Continuous (fun V : GaugeConfig N M => F (prolongRGScale k V)) :=
    hF_cont.comp hprol_cont
  have hvar_id := hpyth hG_cont
  have hw0_eq_wilson :
      weightedExpectation w0
          (fun U => (F U - F (prolongRGScale k (pureRGDecimate k U))) ^ 2) =
        wilsonExpectation N (rgScaleLattice k M) β
          (fun U => (F U - F (prolongRGScale k (pureRGDecimate k U))) ^ 2) := rfl
  have hsum_le :
      iteratedExpectedUVVarianceSum k w0 F +
        weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) ≤ B := by
    rw [hvar_id, hw0_eq_wilson]
    exact hdiff
  have hkw_int_pos : 0 < ∫ V : GaugeConfig N M, wk V ∂(configHaar N M) := by
    dsimp only [wk]
    rw [hkw_int]
    exact partitionFunction_pos N (rgScaleLattice k M) β
  have hdisc_nn :
      0 ≤ weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) := by
    unfold weightedExpectation
    exact div_nonneg
      (integral_nonneg fun V => mul_nonneg (sq_nonneg _) (le_of_lt (hkw_pos V)))
      (le_of_lt hkw_int_pos)
  have huv_le : iteratedExpectedUVVarianceSum k w0 F ≤ B := by linarith
  have hdisc_le :
      weightedExpectation wk (fun V => (Ek V - F (prolongRGScale k V)) ^ 2) ≤ B := by linarith
  have hcorr := hcas.2.2 β hF_cont hF_gauge
  exact ⟨hsum_le, huv_le, hdisc_le, fun τ => le_trans (hcorr.2.2 τ).2 huv_le⟩

private theorem sq_sum_le_card_mul_sum_sq_m45
    {ι : Type*} (s : Finset ι) (d : ι → ℝ) :
    (∑ i ∈ s, d i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (d i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (d i - d j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (d i - d j) ^ 2) =
        2 * (s.card : ℝ) * (∑ i ∈ s, (d i) ^ 2) - 2 * (∑ i ∈ s, d i) ^ 2 := by
    have h1 : ∀ i ∈ s,
        (∑ j ∈ s, (d i - d j) ^ 2) =
          (s.card : ℝ) * (d i) ^ 2 - 2 * d i * (∑ j ∈ s, d j) + ∑ j ∈ s, (d j) ^ 2 := by
      intro i _
      have hsub : ∀ j : ι, (d i - d j) ^ 2 = ((d i) ^ 2 + (-2 * d i) * d j) + (d j) ^ 2 :=
        fun j => by ring
      simp_rw [hsub]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ s, 2 * d x * ∑ j ∈ s, d j) = 2 * (∑ i ∈ s, d i) ^ 2 := by
      have hpull : ∀ x : ι, 2 * d x * (∑ j ∈ s, d j) = (2 * ∑ j ∈ s, d j) * d x :=
        fun x => by ring
      simp_rw [hpull, ← Finset.mul_sum]
      ring
    rw [hmid]
    ring
  linarith

private theorem finset_avg_sq_le_avg_sq_m45
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (d : ι → ℝ) :
    ((∑ i ∈ s, d i) / (s.card : ℝ)) ^ 2 ≤ (∑ i ∈ s, (d i) ^ 2) / (s.card : ℝ) := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs)
  have hc_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hc_pos
  have hcs := sq_sum_le_card_mul_sum_sq_m45 s d
  rw [div_pow, le_div_iff₀ hc_pos]
  calc (∑ i ∈ s, d i) ^ 2 / (s.card : ℝ) ^ 2 * (s.card : ℝ)
      = (∑ i ∈ s, d i) ^ 2 / (s.card : ℝ) := by field_simp [hc_ne]
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, (d i) ^ 2) / (s.card : ℝ) :=
        div_le_div_of_nonneg_right hcs (le_of_lt hc_pos)
    _ = ∑ i ∈ s, (d i) ^ 2 := by field_simp [hc_ne]

private theorem plaquetteAverage_prolongRGScale_diff_sq_expect_le_m45
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, rgScaleLattice k M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (P : ι → Plaquette4D (rgScaleLattice k M)) :
    let F : GaugeConfig N (rgScaleLattice k M) → ℝ :=
      fun U => (∑ i ∈ s, (plaquetteHolonomy U (P i)).1.trace.re / (N : ℝ)) / (s.card : ℝ)
    wilsonExpectation N (rgScaleLattice k M) β
      (fun U => (F U - F (prolongRGScale k (pureRGDecimate k U))) ^ 2) ≤
      (72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
  intro F
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs)
  have hc_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hc_pos
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hcont_pure := hcas.1.2.1
  have hcont_prol := hcas.1.2.2.1
  let d : ι → GaugeConfig N (rgScaleLattice k M) → ℝ := fun i U =>
    (plaquetteHolonomy U (P i)).1.trace.re / (N : ℝ) -
      (plaquetteHolonomy (prolongRGScale k (pureRGDecimate k U)) (P i)).1.trace.re / (N : ℝ)
  have hd_cont : ∀ i : ι, Continuous (d i) := fun i => by
    have c1 : Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
        (plaquetteHolonomy U (P i)).1.trace.re / (N : ℝ)) :=
      (Complex.continuous_re.comp
        (continuous_plaquetteHolonomy (P i)).subtype_val.matrix_trace).div_const _
    exact c1.sub (c1.comp (hcont_prol.comp hcont_pure))
  have hF_cont : Continuous F :=
    (continuous_finsetSum s fun i _ =>
      (Complex.continuous_re.comp
        (continuous_plaquetteHolonomy (P i)).subtype_val.matrix_trace).div_const _).div_const _
  have hpt : ∀ U : GaugeConfig N (rgScaleLattice k M),
      (F U - F (prolongRGScale k (pureRGDecimate k U))) ^ 2 ≤
        (1 / (s.card : ℝ)) * ∑ i ∈ s, (d i U) ^ 2 := by
    intro U
    have hsub : F U - F (prolongRGScale k (pureRGDecimate k U)) =
        (∑ i ∈ s, d i U) / (s.card : ℝ) := by
      dsimp only [F, d]
      rw [← sub_div, Finset.sum_sub_distrib]
    rw [hsub]
    have havg := finset_avg_sq_le_avg_sq_m45 s hs (fun i => d i U)
    linarith [show (∑ i ∈ s, (d i U) ^ 2) / (s.card : ℝ) =
      (1 / (s.card : ℝ)) * ∑ i ∈ s, (d i U) ^ 2 by ring]
  have hm := wilsonExpectation_mono_cont_m45 β
    (fun U => (F U - F (prolongRGScale k (pureRGDecimate k U))) ^ 2)
    (fun U => (1 / (s.card : ℝ)) * ∑ i ∈ s, (d i U) ^ 2)
    (continuous_sq_fn_m45 (hF_cont.sub (hF_cont.comp (hcont_prol.comp hcont_pure))))
    (continuous_const_mul_fn_m45 (1 / (s.card : ℝ))
      (continuous_finsetSum s fun i _ => continuous_sq_fn_m45 (hd_cont i)))
    hpt
  rw [wilsonExpectation_const_mul,
    wilsonExpectation_finset_sum_m45 β s (fun i U => (d i U) ^ 2)
      (fun i _ => (hd_cont i).pow 2)] at hm
  have hsum_le :
      (∑ i ∈ s, wilsonExpectation N (rgScaleLattice k M) β (fun U => (d i U) ^ 2)) ≤
        (s.card : ℝ) *
          ((72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
    have h1 := Finset.sum_le_sum (s := s) fun i _ =>
      singlePlaquette_prolongRGScale_diff_sq_expect_le_m45 hN k heven hM2 hβ hlogLs (P i)
    rwa [Finset.sum_const, nsmul_eq_mul] at h1
  calc wilsonExpectation N (rgScaleLattice k M) β
          (fun U => (F U - F (prolongRGScale k (pureRGDecimate k U))) ^ 2)
      ≤ (1 / (s.card : ℝ)) *
          ((s.card : ℝ) *
            ((72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2)) :=
        le_trans hm (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = (72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
        field_simp [hc_ne]

private theorem rgScaleLattice_spatial_vol_m45 (k : ℕ) (M : Fin 4 → ℕ) :
    ((rgScaleLattice k M 1 * rgScaleLattice k M 2 * rgScaleLattice k M 3 : ℕ) : ℝ) =
      ((8 : ℝ) ^ k) * ((M 1 * M 2 * M 3 : ℕ) : ℝ) := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice]
      simp
  | succ k ih =>
      dsimp only [rgScaleLattice]
      push_cast at ih ⊢
      calc ((2 : ℝ) * (rgScaleLattice k M 1 : ℝ)) *
            ((2 : ℝ) * (rgScaleLattice k M 2 : ℝ)) *
            ((2 : ℝ) * (rgScaleLattice k M 3 : ℝ))
          = 8 * ((rgScaleLattice k M 1 : ℝ) * (rgScaleLattice k M 2 : ℝ) *
              (rgScaleLattice k M 3 : ℝ)) := by ring
        _ = 8 * (((8 : ℝ) ^ k) * ((M 1 : ℝ) * (M 2 : ℝ) * (M 3 : ℝ))) := by rw [ih]
        _ = ((8 : ℝ) ^ (k + 1)) * ((M 1 : ℝ) * (M 2 : ℝ) * (M 3 : ℝ)) := by
            rw [pow_succ']; ring

private theorem rgScaleLattice_even_of_pos_m45
    {k : ℕ} (hk : 1 ≤ k) {M : Fin 4 → ℕ} (hM2 : ∀ α : Fin 4, 2 ≤ M α) :
    ∃ M_half : Fin 4 → ℕ,
      (∀ α : Fin 4, M_half α = rgScaleLattice (k - 1) M α) ∧
      (∀ α : Fin 4, rgScaleLattice k M α = 2 * M_half α) ∧
      (∀ α : Fin 4, 2 ≤ M_half α) := by
  refine ⟨rgScaleLattice (k - 1) M, fun _ => rfl, ?_, ?_⟩
  · intro α
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    rfl
  · intro α
    have hge : ∀ r : ℕ, 2 ≤ rgScaleLattice r M α := by
      intro r
      induction r with
      | zero => exact hM2 α
      | succ r ih => dsimp only [rgScaleLattice]; omega
    exact hge (k - 1)

private theorem singlePlaquette_gaugeTransform_m45
    {N : ℕ} {L : Fin 4 → ℕ} (p : Plaquette4D L)
    (Γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    (plaquetteHolonomy (gaugeTransform Γ U) p).1.trace.re / (N : ℝ) =
      (plaquetteHolonomy U p).1.trace.re / (N : ℝ) := by
  rw [trace_plaquetteHolonomy_gaugeTransform]

private theorem continuous_singlePlaquette_m45
    {N : ℕ} {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) :=
  (Complex.continuous_re.comp
    (continuous_plaquetteHolonomy p).subtype_val.matrix_trace).div_const _

private theorem zeroSliceCubic_prolongRGScale_diff_sq_expect_le_m45
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, rgScaleLattice k M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    (x : Site4D (rgScaleLattice k M)) :
    wilsonExpectation N (rgScaleLattice k M) β
      (fun U =>
        (zeroSliceCubicScalarPlaquette x U -
          zeroSliceCubicScalarPlaquette x (prolongRGScale k (pureRGDecimate k U))) ^ 2) ≤
      (72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
  let s : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 } := Finset.univ
  have hs_ne : s.Nonempty := ⟨⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩, Finset.mem_univ _⟩
  have hcard3 : (s.card : ℝ) = 3 := by
    have hc : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
    dsimp only [s]; rw [Finset.card_univ, hc]; norm_num
  have hfn :
      (zeroSliceCubicScalarPlaquette (N := N) x) =
        fun U : GaugeConfig N (rgScaleLattice k M) =>
          (∑ q ∈ s,
            (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re / (N : ℝ)) /
            (s.card : ℝ) := by
    funext U
    unfold zeroSliceCubicScalarPlaquette
    dsimp only [s]
    rw [hcard3, ← Finset.sum_div]
    ring
  rw [hfn]
  exact plaquetteAverage_prolongRGScale_diff_sq_expect_le_m45 hN k heven hM2 hβ hlogLs
    s hs_ne (zeroSliceSpatialPlanePlaquette x)

private theorem zeroSliceOctahedral_prolongRGScale_diff_sq_expect_le_m45
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, rgScaleLattice k M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    (x : Site4D (rgScaleLattice k M)) :
    wilsonExpectation N (rgScaleLattice k M) β
      (fun U =>
        (zeroSliceOctahedralScalarPlaquette x U -
          zeroSliceOctahedralScalarPlaquette x (prolongRGScale k (pureRGDecimate k U))) ^ 2) ≤
      (72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
  let s : Finset CloverIdx := Finset.univ
  have hs_ne : s.Nonempty :=
    ⟨(⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩, false, false), Finset.mem_univ _⟩
  have hcard12 : (s.card : ℝ) = 12 := by
    dsimp only [s]; rw [Finset.card_univ, card_cloverIdx]; norm_num
  have hfn :
      (zeroSliceOctahedralScalarPlaquette (N := N) x) =
        fun U : GaugeConfig N (rgScaleLattice k M) =>
          (∑ c ∈ s,
            (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re / (N : ℝ)) /
            (s.card : ℝ) := by
    funext U
    unfold zeroSliceOctahedralScalarPlaquette
    dsimp only [s]
    rw [hcard12, ← Finset.sum_div]
    ring
  rw [hfn]
  exact plaquetteAverage_prolongRGScale_diff_sq_expect_le_m45 hN k heven hM2 hβ hlogLs
    s hs_ne (zeroSliceCloverPlaquette x)

private theorem sliceZeroMomentum_eq_zeroSlice_sum_m45
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (U : GaugeConfig N L) :
    sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) U =
      (1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) *
        ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
          zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y) U := by
  unfold sliceZeroMomentumOctahedralClover sliceOctahedralScalarPlaquette
  simp_rw [timeShiftConfig_zero]

private theorem continuous_sliceZeroMomentum0_m45
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] :
    Continuous (sliceZeroMomentumOctahedralClover (N := N) (L := L) 0) := by
  have hfn : sliceZeroMomentumOctahedralClover (N := N) (L := L) 0 =
      fun U => (1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) *
        ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
          zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y) U :=
    funext sliceZeroMomentum_eq_zeroSlice_sum_m45
  rw [hfn]
  exact continuous_const_mul_fn_m45 _
    (continuous_finsetSum _ fun y _ =>
      continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y))

private theorem sliceZeroMomentum0_gaugeTransform_m45
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (Γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) (gaugeTransform Γ U) =
      sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) U := by
  unfold sliceZeroMomentumOctahedralClover sliceOctahedralScalarPlaquette
  refine congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
    (Finset.sum_congr rfl fun y _ => ?_)
  rw [timeShiftConfig_zero, timeShiftConfig_zero]
  exact zeroSliceOctahedralScalarPlaquette_gaugeTransform (embedZeroSliceSite y) Γ U

private theorem zeroMomentumClover_prolongRGScale_diff_sq_expect_le_m45
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, rgScaleLattice k M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) :
    let F : GaugeConfig N (rgScaleLattice k M) → ℝ := sliceZeroMomentumOctahedralClover 0
    wilsonExpectation N (rgScaleLattice k M) β
      (fun U => (F U - F (prolongRGScale k (pureRGDecimate k U))) ^ 2) ≤
      ((8 : ℝ) ^ k * ((M 1 * M 2 * M 3 : ℕ) : ℝ)) *
        ((72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
  intro F
  let Lk := rgScaleLattice k M
  let V3_nat : ℕ := Lk 1 * Lk 2 * Lk 3
  have hV3_pos_nat : 0 < V3_nat :=
    Nat.mul_pos (Nat.mul_pos (NeZero.pos (Lk 1)) (NeZero.pos (Lk 2))) (NeZero.pos (Lk 3))
  have hV3_pos : (0 : ℝ) < (V3_nat : ℝ) := Nat.cast_pos.mpr hV3_pos_nat
  have hV3_ne : (V3_nat : ℝ) ≠ 0 := ne_of_gt hV3_pos
  have hcard_sp :
      ((Finset.univ : Finset (ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3))).card : ℝ) =
        (V3_nat : ℝ) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      ZMod.card, ZMod.card, ZMod.card]
    dsimp only [V3_nat]
    push_cast; ring
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hcont_pure := hcas.1.2.1
  have hcont_prol := hcas.1.2.2.1
  let d : ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3) → GaugeConfig N (rgScaleLattice k M) → ℝ :=
    fun y U =>
      zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y) U -
        zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y)
          (prolongRGScale k (pureRGDecimate k U))
  have hd_cont : ∀ y, Continuous (d y) := fun y =>
    (continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y)).sub
      ((continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y)).comp
        (hcont_prol.comp hcont_pure))
  have hpt : ∀ U : GaugeConfig N (rgScaleLattice k M),
      (F U - F (prolongRGScale k (pureRGDecimate k U))) ^ 2 ≤
        ∑ y : ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3), (d y U) ^ 2 := by
    intro U
    have hsub : F U - F (prolongRGScale k (pureRGDecimate k U)) =
        (1 / Real.sqrt (V3_nat : ℝ)) *
          ∑ y : ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3), d y U := by
      dsimp only [F, d, V3_nat, Lk]
      rw [sliceZeroMomentum_eq_zeroSlice_sum_m45 U,
        sliceZeroMomentum_eq_zeroSlice_sum_m45 (prolongRGScale k (pureRGDecimate k U)),
        ← mul_sub, Finset.sum_sub_distrib]
    rw [hsub, mul_pow, one_div, inv_pow, Real.sq_sqrt (le_of_lt hV3_pos)]
    have hcs := sq_sum_le_card_mul_sum_sq_m45
      (Finset.univ : Finset (ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3)))
      (fun y => d y U)
    rw [hcard_sp] at hcs
    calc ((V3_nat : ℝ))⁻¹ * (∑ y : ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3), d y U) ^ 2
        ≤ ((V3_nat : ℝ))⁻¹ *
            ((V3_nat : ℝ) * ∑ y : ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3), (d y U) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (le_of_lt hV3_pos))
      _ = ∑ y : ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3), (d y U) ^ 2 := by
          field_simp [hV3_ne]
  have hF_cont : Continuous F := continuous_sliceZeroMomentum0_m45
  have hm := wilsonExpectation_mono_cont_m45 β
    (fun U => (F U - F (prolongRGScale k (pureRGDecimate k U))) ^ 2)
    (fun U => ∑ y : ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3), (d y U) ^ 2)
    (continuous_sq_fn_m45 (hF_cont.sub (hF_cont.comp (hcont_prol.comp hcont_pure))))
    (continuous_finsetSum _ fun y _ => continuous_sq_fn_m45 (hd_cont y))
    hpt
  rw [wilsonExpectation_finset_sum_m45 β Finset.univ (fun y U => (d y U) ^ 2)
    (fun y _ => continuous_sq_fn_m45 (hd_cont y))] at hm
  have hsum_le :
      (∑ y : ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3),
        wilsonExpectation N (rgScaleLattice k M) β (fun U => (d y U) ^ 2)) ≤
      (V3_nat : ℝ) *
        ((72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
    have h1 := Finset.sum_le_sum
      (s := (Finset.univ : Finset (ZMod (Lk 1) × ZMod (Lk 2) × ZMod (Lk 3))))
      fun y _ => zeroSliceOctahedral_prolongRGScale_diff_sq_expect_le_m45
        hN k heven hM2 hβ hlogLs (embedZeroSliceSite y)
    rwa [Finset.sum_const, nsmul_eq_mul, hcard_sp] at h1
  have hV3_eq : (V3_nat : ℝ) = ((8 : ℝ) ^ k) * ((M 1 * M 2 * M 3 : ℕ) : ℝ) :=
    rgScaleLattice_spatial_vol_m45 k M
  rw [← hV3_eq]
  exact le_trans hm hsum_le

/-- **Flagship Theorem 1 (Rung-by-Rung UV Variance Telescope, Quadratic Unitary Curvature
Calculus, and Sharp 4D-Volume-Uniform `Θ_{N, k}(β⁻²)` Multi-Scale Conditional RG Variance &
Macroscopic-Lag `2^k · τ` Correlator Sandwiches)**:
1. **Rung-by-Rung Non-Negative UV Variance Cascade**:
   - Across any scale depth `k : ℕ`, `∑_{r ∈ range k} rgRungUVVariance k r w F = iteratedExpectedUVVarianceSum k w F`,
     `rgRungUVVariance k r w F = 0` for `k ≤ r`, and for every continuous, strictly positive,
     gauge-invariant density `w` and continuous gauge-invariant `F`,
     `0 ≤ rgRungUVVariance k r w F ≤ iteratedExpectedUVVarianceSum k w F`;
   - Specializing to `w = boltzmannWeight β` at scale `k + 1`,
     `effectiveRGExpectation β (condRGVariance β F) ≤ iteratedExpectedUVVarianceSum (k + 1) (boltzmannWeight β) F`.
2. **Exact Quadratic Unitary Trace-Curvature Identity, Prolongation Plaquette Dichotomy, and `4^k`
   Prolongation Action Scaling**:
   - For every `1 ≤ N` and `g, g₁, g₂ ∈ SU(N)`,
     `g.1.trace.re / N = 1 - frobNormSq (g.1 - 1) / (2 N)`, `frobNormSq (g.1 - 1) ≤ 4 N`, and
     `(g₁.1.trace.re / N - g₂.1.trace.re / N)² ≤ ((frobNormSq (g₁.1 - 1))² + (frobNormSq (g₂.1 - 1))²) / (4 N²)`;
   - For every `k : ℕ` and fine plaquette `p : Plaquette4D (rgScaleLattice k M)`, either
     `∀ V, plaquetteHolonomy (prolongRGScale k V) p = 1` or
     `∃ pc : Plaquette4D M, ∀ V, plaquetteHolonomy (prolongRGScale k V) p = plaquetteHolonomy V pc`,
     and `wilsonAction β (prolongRGScale k V) = 4^k * wilsonAction β V` for all `1 ≤ N`.
3. **Sharp `Θ_{N, k}(β⁻²)` Multi-Scale Conditional RG Variance & `O_{N, k}(β⁻²)` Macroscopic-Lag
   Correlator Sandwiches (Closing the `β⁻²` vs. `β⁻¹` Exponent Gap Across All `k ≥ 1`)**:
   For every `2 ≤ N`, coarse lattice `M` (`∀ α, 2 ≤ M α`), scale depth `k : ℕ` (`1 ≤ k`), and
   `β ≥ constructiveWeakCouplingThreshold N` satisfying
   `∀ i : Fin 3, Real.log β ≤ (rgScaleLattice k M i.succ : ℝ)`, letting
   `w0 := boltzmannWeight β` on `rgScaleLattice k M`, `wk := iteratedPushWeight k w0`, and
   `U2_k := (72 * (1 + 256^k) * Real.exp (stage1CancelRate N / 6)) / β²`:
   - Every `1 × 1` plaquette `P_p(U) = Re Tr(U_p) / N` and `zeroSliceSpatialPlaquette x`:
     `(N² - 1) / (1152 N² β²) ≤ iteratedExpectedUVVarianceSum k w0 F ≤ U2_k` and
     `∀ τ : ℕ, |C_F(2^k * τ) - C^{wk}_{Ek}(τ)| ≤ U2_k`;
   - `zeroSliceCubicScalarPlaquette x`:
     `(N² - 1) / (10368 N² β²) ≤ iteratedExpectedUVVarianceSum k w0 F ≤ U2_k` and
     `∀ τ : ℕ, |C_F(2^k * τ) - C^{wk}_{Ek}(τ)| ≤ U2_k`;
   - `zeroSliceOctahedralScalarPlaquette x`:
     `(N² - 1) / (165888 N² β²) ≤ iteratedExpectedUVVarianceSum k w0 F ≤ U2_k` and
     `∀ τ : ℕ, |C_F(2^k * τ) - C^{wk}_{Ek}(τ)| ≤ U2_k`;
   - `sliceZeroMomentumOctahedralClover 0`:
     `(N² - 1) / (2592 N² β²) ≤ iteratedExpectedUVVarianceSum k w0 F ≤ (8^k * (M 1 * M 2 * M 3)) * U2_k`
     and `∀ τ : ℕ, |C_F(2^k * τ) - C^{wk}_{Ek}(τ)| ≤ (8^k * (M 1 * M 2 * M 3)) * U2_k`
     (4D-volume-uniform lower bound and Euclidean-time-horizon `M 0`-independent `O(β⁻²)` upper
     bound). -/
theorem quadraticPlaquetteCurvature_and_sharp_inv_beta_sq_multiscale_condRGVariance
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ((∀ (k : ℕ) (w F : GaugeConfig N (rgScaleLattice k M) → ℝ),
        (∑ r ∈ Finset.range k, rgRungUVVariance k r w F) =
          iteratedExpectedUVVarianceSum k w F ∧
        ∀ {r : ℕ}, k ≤ r → rgRungUVVariance k r w F = 0) ∧
      (∀ (k r : ℕ) {w : GaugeConfig N (rgScaleLattice k M) → ℝ},
        Continuous w → (∀ U, 0 < w U) →
        (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, w (gaugeTransform Γ U) = w U) →
        ∀ {F : GaugeConfig N (rgScaleLattice k M) → ℝ},
          Continuous F →
          (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U, F (gaugeTransform Γ U) = F U) →
          0 ≤ rgRungUVVariance k r w F ∧
          rgRungUVVariance k r w F ≤ iteratedExpectedUVVarianceSum k w F) ∧
      (∀ (k : ℕ) (β : ℝ) {F : GaugeConfig N (rgScaleLattice (k + 1) M) → ℝ},
        Continuous F →
        (∀ (Γ : Site4D (rgScaleLattice (k + 1) M) → SUN N) U,
          F (gaugeTransform Γ U) = F U) →
        effectiveRGExpectation (M := rgScaleLattice k M) β (condRGVariance β F) ≤
          iteratedExpectedUVVarianceSum (k + 1)
            (boltzmannWeight (N := N) (L := rgScaleLattice (k + 1) M) β) F)) ∧
    ((1 ≤ N →
        (∀ g : SUN N,
          g.1.trace.re / (N : ℝ) = 1 - frobNormSq (g.1 - 1) / (2 * (N : ℝ)) ∧
          frobNormSq (g.1 - 1) ≤ 4 * (N : ℝ)) ∧
        (∀ g₁ g₂ : SUN N,
          (g₁.1.trace.re / (N : ℝ) - g₂.1.trace.re / (N : ℝ)) ^ 2 ≤
            ((frobNormSq (g₁.1 - 1)) ^ 2 + (frobNormSq (g₂.1 - 1)) ^ 2) /
              (4 * (N : ℝ) ^ 2))) ∧
      (∀ k : ℕ,
        (∀ p : Plaquette4D (rgScaleLattice k M),
          (∀ V : GaugeConfig N M, plaquetteHolonomy (prolongRGScale k V) p = 1) ∨
          ∃ pc : Plaquette4D M,
            ∀ V : GaugeConfig N M,
              plaquetteHolonomy (prolongRGScale k V) p = plaquetteHolonomy V pc) ∧
        (1 ≤ N → ∀ (β : ℝ) (V : GaugeConfig N M),
          wilsonAction β (prolongRGScale k V) = ((4 : ℝ) ^ k) * wilsonAction β V))) ∧
    (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ (k : ℕ), 1 ≤ k →
      ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
        let w0 := boltzmannWeight (N := N) (L := rgScaleLattice k M) β
        let wk := iteratedPushWeight k w0
        let U2_k : ℝ := (72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2
        (∀ p : Plaquette4D (rgScaleLattice k M),
          let F : GaugeConfig N (rgScaleLattice k M) → ℝ :=
            fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
          (((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2) ≤
            iteratedExpectedUVVarianceSum k w0 F ∧
           iteratedExpectedUVVarianceSum k w0 F ≤ U2_k) ∧
          ∀ τ : ℕ,
            |sliceConnectedCorrelator N (rgScaleLattice k M) β F (2 ^ k * τ) -
                weightedConnectedCorrelator wk (iteratedCondExpectation k w0 F) τ| ≤ U2_k) ∧
        (∀ x : Site4D (rgScaleLattice k M),
          (((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2) ≤
              iteratedExpectedUVVarianceSum k w0 (zeroSliceSpatialPlaquette x) ∧
            iteratedExpectedUVVarianceSum k w0 (zeroSliceSpatialPlaquette x) ≤ U2_k ∧
            ∀ τ : ℕ,
              |sliceConnectedCorrelator N (rgScaleLattice k M) β
                  (zeroSliceSpatialPlaquette x) (2 ^ k * τ) -
                weightedConnectedCorrelator wk
                  (iteratedCondExpectation k w0 (zeroSliceSpatialPlaquette x)) τ| ≤ U2_k) ∧
          (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2) ≤
              iteratedExpectedUVVarianceSum k w0 (zeroSliceCubicScalarPlaquette x) ∧
            iteratedExpectedUVVarianceSum k w0 (zeroSliceCubicScalarPlaquette x) ≤ U2_k ∧
            ∀ τ : ℕ,
              |sliceConnectedCorrelator N (rgScaleLattice k M) β
                  (zeroSliceCubicScalarPlaquette x) (2 ^ k * τ) -
                weightedConnectedCorrelator wk
                  (iteratedCondExpectation k w0 (zeroSliceCubicScalarPlaquette x)) τ| ≤ U2_k) ∧
          (((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2 * β ^ 2) ≤
              iteratedExpectedUVVarianceSum k w0 (zeroSliceOctahedralScalarPlaquette x) ∧
            iteratedExpectedUVVarianceSum k w0 (zeroSliceOctahedralScalarPlaquette x) ≤ U2_k ∧
            ∀ τ : ℕ,
              |sliceConnectedCorrelator N (rgScaleLattice k M) β
                  (zeroSliceOctahedralScalarPlaquette x) (2 ^ k * τ) -
                weightedConnectedCorrelator wk
                  (iteratedCondExpectation k w0 (zeroSliceOctahedralScalarPlaquette x)) τ| ≤ U2_k)) ∧
        (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2) ≤
            iteratedExpectedUVVarianceSum k w0 (sliceZeroMomentumOctahedralClover 0) ∧
          iteratedExpectedUVVarianceSum k w0 (sliceZeroMomentumOctahedralClover 0) ≤
            ((8 : ℝ) ^ k * ((M 1 * M 2 * M 3 : ℕ) : ℝ)) * U2_k ∧
          ∀ τ : ℕ,
            |sliceConnectedCorrelator N (rgScaleLattice k M) β
                (sliceZeroMomentumOctahedralClover 0) (2 ^ k * τ) -
              weightedConnectedCorrelator wk
                (iteratedCondExpectation k w0 (sliceZeroMomentumOctahedralClover 0)) τ| ≤
              ((8 : ℝ) ^ k * ((M 1 * M 2 * M 3 : ℕ) : ℝ)) * U2_k)) := by
  refine ⟨⟨fun k w F =>
      ⟨sum_rgRungUVVariance_eq_m45 k w F, fun hr => rgRungUVVariance_eq_zero_of_le_m45 k hr w F⟩,
    fun k r {_w} hwc hwp hwg {_F} hFc hFg =>
      ⟨rgRungUVVariance_nonneg_m45 k r hwc hwp hwg hFc hFg,
       rgRungUVVariance_le_iteratedExpectedUVVarianceSum_m45 k r hwc hwp hwg hFc hFg⟩,
    fun k β {_F} hFc hFg => effectiveRG_condRGVariance_le_iterated_succ_m45 k β hFc hFg⟩,
   ⟨fun hN1 =>
      ⟨fun g => ⟨sun_trace_re_div_eq_one_sub_frobNormSq_m45 hN1 g,
                 sun_frobNormSq_le_four_mul_m45 hN1 g⟩,
       fun g₁ g₂ => sun_trace_diff_sq_le_frobNormSq_sq_m45 hN1 g₁ g₂⟩,
    fun k =>
      ⟨plaquetteHolonomy_prolongRGScale_dichotomy_m45 k,
       fun hN1 β V => wilsonAction_prolongRGScale_m45 hN1 k β V⟩⟩, ?_⟩
  intro hN hM2 k hk β hβ hlogLs
  have hβ1 : 1 ≤ β := by
    have h2 : (2 : ℝ) ≤ constructiveWeakCouplingThreshold N := le_max_left _ _
    linarith
  rcases rgScaleLattice_even_of_pos_m45 hk hM2 with ⟨M_half, hMh_eq, heven, hMh2⟩
  -- For the lower bounds, write `k = k' + 1` so `rgScaleLattice (k' + 1) M = 2 • rgScaleLattice k' M`:
  cases k with
  | zero => omega
  | succ k' =>
      have hM'2 : ∀ α : Fin 4, 2 ≤ rgScaleLattice k' M α := fun α => by
        simpa [hMh_eq α] using hMh2 α
      have hsand := (condRGVariance_uvChord_glauber_coercivity_and_twoSided_glueball_sandwich
        (N := N) (M := rgScaleLattice k' M)).2.2 hN hM'2 hβ hlogLs
      refine ⟨?_, ?_, ?_⟩
      · intro p
        have hup := pythagoras_upper_from_prolongDiff_m45 (k' + 1) β
          (continuous_singlePlaquette_m45 p) (singlePlaquette_gaugeTransform_m45 p)
          (singlePlaquette_prolongRGScale_diff_sq_expect_le_m45 hN (k' + 1) heven hMh2 hβ1 hlogLs p)
        have hlow := le_trans (hsand.1 p).1
          (effectiveRG_condRGVariance_le_iterated_succ_m45 k' β
            (continuous_singlePlaquette_m45 p) (singlePlaquette_gaugeTransform_m45 p))
        exact ⟨⟨hlow, hup.2.1⟩, hup.2.2.2⟩
      · intro x
        have hup_sp := pythagoras_upper_from_prolongDiff_m45 (k' + 1) β
          (continuous_zeroSliceSpatialPlaquette x) (zeroSliceSpatialPlaquette_gaugeTransform x)
          (singlePlaquette_prolongRGScale_diff_sq_expect_le_m45 hN (k' + 1) heven hMh2 hβ1 hlogLs
            (zeroSlicePlaquette12 x))
        have hlow_sp := le_trans (hsand.2.1 x).1.1
          (effectiveRG_condRGVariance_le_iterated_succ_m45 k' β
            (continuous_zeroSliceSpatialPlaquette x) (zeroSliceSpatialPlaquette_gaugeTransform x))
        have hup_cub := pythagoras_upper_from_prolongDiff_m45 (k' + 1) β
          (continuous_zeroSliceCubicScalarPlaquette x)
          (zeroSliceCubicScalarPlaquette_gaugeTransform x)
          (zeroSliceCubic_prolongRGScale_diff_sq_expect_le_m45 hN (k' + 1) heven hMh2 hβ1 hlogLs x)
        have hlow_cub := le_trans (hsand.2.1 x).2.1.1
          (effectiveRG_condRGVariance_le_iterated_succ_m45 k' β
            (continuous_zeroSliceCubicScalarPlaquette x)
            (zeroSliceCubicScalarPlaquette_gaugeTransform x))
        have hup_oct := pythagoras_upper_from_prolongDiff_m45 (k' + 1) β
          (continuous_zeroSliceOctahedralScalarPlaquette x)
          (zeroSliceOctahedralScalarPlaquette_gaugeTransform x)
          (zeroSliceOctahedral_prolongRGScale_diff_sq_expect_le_m45 hN (k' + 1) heven hMh2 hβ1
            hlogLs x)
        have hlow_oct := le_trans (hsand.2.1 x).2.2.1
          (effectiveRG_condRGVariance_le_iterated_succ_m45 k' β
            (continuous_zeroSliceOctahedralScalarPlaquette x)
            (zeroSliceOctahedralScalarPlaquette_gaugeTransform x))
        exact ⟨⟨hlow_sp, hup_sp.2.1, hup_sp.2.2.2⟩,
               ⟨hlow_cub, hup_cub.2.1, hup_cub.2.2.2⟩,
               ⟨hlow_oct, hup_oct.2.1, hup_oct.2.2.2⟩⟩
      · have hup_zm := pythagoras_upper_from_prolongDiff_m45 (k' + 1) β
          continuous_sliceZeroMomentum0_m45 sliceZeroMomentum0_gaugeTransform_m45
          (zeroMomentumClover_prolongRGScale_diff_sq_expect_le_m45 hN (k' + 1) heven hMh2 hβ1
            hlogLs)
        have hlow_zm := le_trans hsand.2.2.1
          (effectiveRG_condRGVariance_le_iterated_succ_m45 k' β
            continuous_sliceZeroMomentum0_m45 sliceZeroMomentum0_gaugeTransform_m45)
        exact ⟨hlow_zm, hup_zm.2.1, hup_zm.2.2.2⟩

/-! ## Section 2: All-Scale (`∀ k : ℕ`) Coarse Effective-RG Osterwalder–Schrader Spectral Positivity,
Three-Point Log-Convexity, Midpoint Turnaround, and Constructive `Ω_N(2^k / β²)` Perimeter Variance
Growth -/

private theorem embedEvenSite_zero_coord_m45
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {y : Site4D M} (hy0 : y 0 = 0) :
    embedEvenSite y 0 = 0 := by
  unfold embedEvenSite
  rw [hy0, ZMod.val_zero]
  simp

private theorem embedRGScaleSite_zero_coord_m45
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {y : Site4D M} (hy0 : y 0 = 0) :
    embedRGScaleSite k y 0 = 0 := by
  induction k with
  | zero => exact hy0
  | succ k ih =>
      dsimp only [embedRGScaleSite]
      exact embedEvenSite_zero_coord_m45 ih

private theorem isZeroSliceSpatialObservable_pureDecimated_m45
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {O : GaugeConfig N M → ℝ} (hO : IsZeroSliceSpatialObservable O) :
    IsZeroSliceSpatialObservable (O ∘ pureDecimatedGaugeConfig) := by
  intro U₁ U₂ hagree
  dsimp only [Function.comp_apply]
  refine hO (pureDecimatedGaugeConfig U₁) (pureDecimatedGaugeConfig U₂) fun ⟨y, μ⟩ hμ0 hy0 => ?_
  dsimp only at hμ0 hy0
  unfold pureDecimatedGaugeConfig
  have hev0 : embedEvenSite y 0 = 0 := embedEvenSite_zero_coord_m45 hy0
  have hsh0 : shiftSite (embedEvenSite y) μ 0 = 0 := by
    unfold shiftSite
    rw [Function.update_of_ne (Ne.symm hμ0)]
    exact hev0
  rw [hagree (embedEvenSite y, μ) hμ0 hev0,
    hagree (shiftSite (embedEvenSite y) μ, μ) hμ0 hsh0]

private theorem isZeroSliceSpatialObservable_pureRGDecimate_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {O : GaugeConfig N M → ℝ} (hO : IsZeroSliceSpatialObservable O) :
    IsZeroSliceSpatialObservable (O ∘ pureRGDecimate k) := by
  induction k with
  | zero => exact hO
  | succ k ih =>
      exact isZeroSliceSpatialObservable_pureDecimated_m45 ih

private theorem pureRGDecimate_pullback_gaugeInvariant_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {O : GaugeConfig N M → ℝ}
    (hO_gauge : ∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
      O (gaugeTransform γ_c V) = O V) :
    ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N)
      (U : GaugeConfig N (rgScaleLattice k M)),
      (O ∘ pureRGDecimate k) (gaugeTransform Γ U) = (O ∘ pureRGDecimate k) U := by
  intro Γ U
  rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
  dsimp only [Function.comp_apply]
  rw [hγ, hO_gauge γ_c]

private theorem embedEvenSite_shiftSiteN_m45
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (y : Site4D M) (μ : Fin 4) (m : ℕ) :
    embedEvenSite (shiftSiteN y μ m) = shiftSiteN (embedEvenSite y) μ (2 * m) := by
  induction m with
  | zero => simp [shiftSiteN]
  | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2]
      dsimp only [shiftSiteN]
      rw [← shift_shift_embedEvenSite_m45 (shiftSiteN y μ m) μ, ih]

private theorem embedRGScaleSite_shiftSiteN_m45
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) (m : ℕ) :
    embedRGScaleSite k (shiftSiteN y μ m) =
      shiftSiteN (embedRGScaleSite k y) μ (2 ^ k * m) := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, embedRGScaleSite]
      simp
  | succ k ih =>
      change embedEvenSite (embedRGScaleSite k (shiftSiteN y μ m)) =
        shiftSiteN (embedEvenSite (embedRGScaleSite k y)) μ (2 ^ (k + 1) * m)
      rw [ih, embedEvenSite_shiftSiteN_m45]
      congr 1
      rw [pow_succ']
      ring

private theorem lineHolonomy_pureDecimatedGaugeConfig_m45
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) (m : ℕ)
    (U : GaugeConfig N (fun α => 2 * M α)) :
    lineHolonomy y μ m (pureDecimatedGaugeConfig U) =
      lineHolonomy (embedEvenSite y) μ (2 * m) U := by
  induction m with
  | zero => simp [lineHolonomy]
  | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2]
      dsimp only [lineHolonomy, shiftSiteN]
      rw [ih]
      unfold pureDecimatedGaugeConfig
      rw [embedEvenSite_shiftSiteN_m45, mul_assoc]

private theorem lineHolonomy_pureRGDecimate_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) (m : ℕ)
    (U : GaugeConfig N (rgScaleLattice k M)) :
    lineHolonomy y μ m (pureRGDecimate k U) =
      lineHolonomy (embedRGScaleSite k y) μ (2 ^ k * m) U := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, pureRGDecimate, embedRGScaleSite]
      simp
  | succ k ih =>
      have hdec :
          lineHolonomy (embedRGScaleSite k y) μ (2 ^ k * m)
              (pureDecimatedGaugeConfig (M := rgScaleLattice k M) U) =
            lineHolonomy (embedEvenSite (embedRGScaleSite k y)) μ (2 * (2 ^ k * m)) U :=
        lineHolonomy_pureDecimatedGaugeConfig_m45 (embedRGScaleSite k y) μ (2 ^ k * m) U
      have hm : 2 * (2 ^ k * m) = 2 ^ (k + 1) * m := by rw [pow_succ']; ring
      change lineHolonomy y μ m (pureRGDecimate k (pureDecimatedGaugeConfig U)) =
        lineHolonomy (embedEvenSite (embedRGScaleSite k y)) μ (2 ^ (k + 1) * m) U
      rw [ih (pureDecimatedGaugeConfig U), hdec, hm]

private theorem plaquetteHolonomy_pureRGDecimate_eq_planarRectLoopHolonomy_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (pc : Plaquette4D M) (U : GaugeConfig N (rgScaleLattice k M)) :
    plaquetteHolonomy (pureRGDecimate k U) pc =
      planarRectLoopHolonomy (embedRGScaleSite k pc.1.1) pc.1.2.1 pc.1.2.2 (2 ^ k) (2 ^ k) U := by
  rcases pc with ⟨⟨y, μ, ν⟩, hμν⟩
  dsimp only
  have h1 : plaquetteHolonomy (pureRGDecimate k U) ⟨(y, (μ, ν)), hμν⟩ =
      planarRectLoopHolonomy y μ ν 1 1 (pureRGDecimate k U) := by
    simp only [planarRectLoopHolonomy, lineHolonomy, shiftSiteN, plaquetteHolonomy]
    group
  rw [h1]
  unfold planarRectLoopHolonomy
  rw [lineHolonomy_pureRGDecimate_m45 k y μ 1 U,
    lineHolonomy_pureRGDecimate_m45 k (shiftSiteN y μ 1) ν 1 U,
    lineHolonomy_pureRGDecimate_m45 k (shiftSiteN y ν 1) μ 1 U,
    lineHolonomy_pureRGDecimate_m45 k y ν 1 U,
    embedRGScaleSite_shiftSiteN_m45 k y μ 1,
    embedRGScaleSite_shiftSiteN_m45 k y ν 1,
    mul_one]

private theorem plaquette_pureRGDecimate_eq_planarRectWilsonLoopRe_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (pc : Plaquette4D M) (U : GaugeConfig N (rgScaleLattice k M)) :
    (plaquetteHolonomy (pureRGDecimate k U) pc).1.trace.re / (N : ℝ) =
      planarRectWilsonLoopRe (embedRGScaleSite k pc.1.1) pc.1.2.1 pc.1.2.2 (2 ^ k) (2 ^ k) U := by
  unfold planarRectWilsonLoopRe
  rw [plaquetteHolonomy_pureRGDecimate_eq_planarRectLoopHolonomy_m45 k pc U]

private theorem zeroSliceSpatialPlaquette_pureRGDecimate_eq_rect_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {y : Site4D M} (hy0 : y 0 = 0) (U : GaugeConfig N (rgScaleLattice k M)) :
    zeroSliceSpatialPlaquette y (pureRGDecimate k U) =
      planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k) U := by
  unfold zeroSliceSpatialPlaquette
  have hrhs : (zeroSlicePlaquette12 y).1.1 = y := by
    dsimp only [zeroSlicePlaquette12]
    ext α
    by_cases hα : α = 0
    · subst hα; simp [hy0]
    · simp [Function.update_of_ne hα]
  have hp := plaquette_pureRGDecimate_eq_planarRectWilsonLoopRe_m45 k (zeroSlicePlaquette12 y) U
  rw [hrhs] at hp
  exact hp

private theorem weightedExpectation_var_corr_pullback_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {O : GaugeConfig N M → ℝ} (hO_cont : Continuous O)
    (hO_gauge : ∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
      O (gaugeTransform γ_c V) = O V) :
    let w0 := boltzmannWeight (N := N) (L := rgScaleLattice k M) β
    let wk := iteratedPushWeight k w0
    weightedExpectation wk O =
      wilsonExpectation N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) ∧
    weightedVariance wk O =
      wilsonVariance N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) ∧
    ∀ τ : ℕ,
      weightedConnectedCorrelator wk O τ =
        sliceConnectedCorrelator N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) (2 ^ k * τ) := by
  let w0 := boltzmannWeight (N := N) (L := rgScaleLattice k M) β
  let wk := iteratedPushWeight k w0
  have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
  have hw0_pos : ∀ U : GaugeConfig N (rgScaleLattice k M), 0 < w0 U := boltzmannWeight_pos β
  have hw0_gauge :
      ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N)
        (U : GaugeConfig N (rgScaleLattice k M)),
        w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hF_cont : Continuous (O ∘ pureRGDecimate k) := hO_cont.comp hcas.1.2.1
  have hF_gauge := pureRGDecimate_pullback_gaugeInvariant_m45 k hO_gauge
  rcases hcas.2.1 hw0_cont hw0_pos hw0_gauge with ⟨_, _, _, _, hk_pull, hk_F⟩
  have hEk_eq : iteratedCondExpectation k w0 (O ∘ pureRGDecimate k) = O :=
    funext (hk_pull hO_cont).2
  have hmean : weightedExpectation wk O =
      wilsonExpectation N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) :=
    (hk_pull hO_cont).1.symm
  have hcorr_cas := hcas.2.2 β hF_cont hF_gauge
  have hFUV_zero :
      (fun U : GaugeConfig N (rgScaleLattice k M) =>
        (O ∘ pureRGDecimate k) U -
          iteratedCondExpectation k w0 (O ∘ pureRGDecimate k) (pureRGDecimate k U)) =
      fun _ => 0 := by
    funext U
    rw [hEk_eq]
    dsimp only [Function.comp_apply]
    ring
  have hvar0 : wilsonVariance N (rgScaleLattice k M) β (fun _ => (0 : ℝ)) = 0 := by
    unfold wilsonVariance wilsonExpectation
    simp only [zero_mul, MeasureTheory.integral_zero, zero_div, sub_self]
    norm_num
  have huv_zero : iteratedExpectedUVVarianceSum k w0 (O ∘ pureRGDecimate k) = 0 := by
    have hv := hcorr_cas.2.1
    rw [hFUV_zero, hvar0] at hv
    exact hv.symm
  have htot := (hk_F hF_cont hF_gauge).2.2.2.2.2.1
  rw [hEk_eq, huv_zero, add_zero] at htot
  have hvar : weightedVariance wk O =
      wilsonVariance N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) := htot.symm
  refine ⟨hmean, hvar, fun τ => ?_⟩
  have hc := (hcorr_cas.2.2 τ).1
  have hcorr0 :
      sliceConnectedCorrelator N (rgScaleLattice k M) β (fun _ => (0 : ℝ)) (2 ^ k * τ) = 0 := by
    unfold sliceConnectedCorrelator wilsonExpectation
    simp only [zero_mul, MeasureTheory.integral_zero, zero_div, sub_self]
  rw [hFUV_zero, hEk_eq, hcorr0, add_zero] at hc
  exact hc.symm

private theorem abstract_periodic_logConvex_hierarchy_m45
    {M₀ : ℕ} (hM₀ : 2 ≤ M₀) (C : ℕ → ℝ)
    (hnn : ∀ τ : ℕ, 0 ≤ C τ)
    (hrefl : ∀ {τ : ℕ}, τ ≤ 2 * M₀ → C (2 * M₀ - τ) = C τ)
    (hlc : ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M₀ → (C τ) ^ 2 ≤ C (τ - 1) * C (τ + 1)) :
    (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ ≤ M₀ → C τ₂ ≤ C τ₁) ∧
    (0 < C M₀ → 1 ≤ C (M₀ + 1) / C M₀) ∧
    (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ < M₀ → 0 < C (τ₂ + 1) →
      0 < C 0 ∧ 0 < C (τ₁ + 1) ∧ 0 < C τ₁ ∧ 0 < C τ₂ ∧
      C 1 / C 0 ≤ C (τ₁ + 1) / C τ₁ ∧
      C (τ₁ + 1) / C τ₁ ≤ C (τ₂ + 1) / C τ₂ ∧
      C (τ₂ + 1) / C τ₂ ≤ 1) := by
  have hM_mirror : C (M₀ + 1) = C (M₀ - 1) := by
    have hr := hrefl (τ := M₀ + 1) (by omega)
    have hsub : 2 * M₀ - (M₀ + 1) = M₀ - 1 := by omega
    rw [hsub] at hr
    exact hr.symm
  have hstep_back : ∀ d : ℕ, d < M₀ → C (M₀ - d) ≤ C (M₀ - d - 1) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp only [Nat.sub_zero]
        have hm := hlc (τ := M₀) (by omega) le_rfl
        rw [hM_mirror] at hm
        have h0a := hnn M₀
        have h0b := hnn (M₀ - 1)
        nlinarith [sq_nonneg (C (M₀ - 1) - C M₀)]
    | succ d ih =>
        intro hd
        let t := M₀ - (d + 1)
        have ht1 : 1 ≤ t := by omega
        have htM : t ≤ M₀ := by omega
        have hsucc_eq : t + 1 = M₀ - d := by omega
        have hprev_le : C (t + 1) ≤ C t := by
          rw [hsucc_eq]
          have hsub : M₀ - d - 1 = t := by omega
          simpa only [hsub] using ih (by omega)
        by_cases hCt : C t = 0
        · change C t ≤ C (t - 1)
          rw [hCt]
          exact hnn (t - 1)
        · have hCt_pos : 0 < C t := lt_of_le_of_ne (hnn t) (Ne.symm hCt)
          have hm := hlc ht1 htM
          have hm2 : (C t) ^ 2 ≤ C (t - 1) * C t :=
            le_trans hm (mul_le_mul_of_nonneg_left hprev_le (hnn (t - 1)))
          have hmul : C t * C t ≤ C t * C (t - 1) := by linarith
          exact le_of_mul_le_mul_left hmul hCt_pos
  have hstep : ∀ t : ℕ, t < M₀ → C (t + 1) ≤ C t := by
    intro t ht
    let d := M₀ - (t + 1)
    have hd : d < M₀ := by omega
    have h1 : M₀ - d = t + 1 := by omega
    have h2 : M₀ - d - 1 = t := by omega
    have hb := hstep_back d hd
    rwa [h2, h1] at hb
  have hanti : ∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ ≤ M₀ → C τ₂ ≤ C τ₁ := by
    intro τ₁ τ₂ h12 h2M
    induction h12 with
    | refl => exact le_rfl
    | @step m _ ih =>
        exact le_trans (hstep m (by omega)) (ih (by omega))
  have hturn : 0 < C M₀ → 1 ≤ C (M₀ + 1) / C M₀ := by
    intro hpos
    rw [one_le_div hpos, hM_mirror]
    exact hanti (by omega) le_rfl
  refine ⟨hanti, hturn, ?_⟩
  intro τ₁ τ₂ h12 h2M hpos21
  have hpos_of_le : ∀ {a : ℕ}, a ≤ τ₂ + 1 → 0 < C a :=
    fun ha => lt_of_lt_of_le hpos21 (hanti ha (by omega))
  have hC0 : 0 < C 0 := hpos_of_le (Nat.zero_le _)
  have hC11 : 0 < C (τ₁ + 1) := hpos_of_le (by omega)
  have hC1 : 0 < C τ₁ := hpos_of_le (by omega)
  have hC2 : 0 < C τ₂ := hpos_of_le (by omega)
  have hrat_step : ∀ {a : ℕ}, a + 1 ≤ τ₂ → C (a + 1) / C a ≤ C (a + 2) / C (a + 1) := by
    intro a ha
    have hCa : 0 < C a := hpos_of_le (by omega)
    have hCa1 : 0 < C (a + 1) := hpos_of_le (by omega)
    rw [div_le_div_iff₀ hCa hCa1]
    have hm := hlc (τ := a + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hm
    nlinarith
  have hrat_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ τ₂ → C (a + 1) / C a ≤ C (b + 1) / C b := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
        exact le_trans (ih (by omega)) (hrat_step (by omega))
  have hle1 : C (τ₂ + 1) / C τ₂ ≤ 1 :=
    (div_le_one hC2).mpr (hanti (Nat.le_succ τ₂) (by omega))
  exact ⟨hC0, hC11, hC1, hC2, hrat_mono (Nat.zero_le τ₁) h12, hrat_mono h12 le_rfl, hle1⟩

private theorem coarseEffectiveRG_os_hierarchy_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β : ℝ} (hβ : 0 ≤ β)
    {O : GaugeConfig N M → ℝ} (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
      O (gaugeTransform γ_c V) = O V)
    (hO_cont : Continuous O) :
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    let C_c := weightedConnectedCorrelator wk O
    (weightedExpectation wk O =
        wilsonExpectation N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) ∧
      weightedVariance wk O =
        wilsonVariance N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) ∧
      ∀ τ : ℕ,
        C_c τ =
          sliceConnectedCorrelator N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) (2 ^ k * τ)) ∧
    (∀ τ : ℕ, 0 ≤ C_c τ) ∧
    (∀ {τ : ℕ}, τ ≤ M 0 → C_c (M 0 - τ) = C_c τ) ∧
    (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M₀ → (C_c τ) ^ 2 ≤ C_c (τ - 1) * C_c (τ + 1)) ∧
    (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ ≤ M₀ → C_c τ₂ ≤ C_c τ₁) ∧
    (0 < C_c M₀ → 1 ≤ C_c (M₀ + 1) / C_c M₀) ∧
    (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ < M₀ → 0 < C_c (τ₂ + 1) →
      0 < C_c 0 ∧ 0 < C_c (τ₁ + 1) ∧ 0 < C_c τ₁ ∧ 0 < C_c τ₂ ∧
      C_c 1 / C_c 0 ≤ C_c (τ₁ + 1) / C_c τ₁ ∧
      C_c (τ₁ + 1) / C_c τ₁ ≤ C_c (τ₂ + 1) / C_c τ₂ ∧
      C_c (τ₂ + 1) / C_c τ₂ ≤ 1) := by
  intro wk C_c
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hpull := weightedExpectation_var_corr_pullback_m45 k β hO_cont hO_gauge
  have hFO_zs : IsZeroSliceSpatialObservable (O ∘ pureRGDecimate k) :=
    isZeroSliceSpatialObservable_pureRGDecimate_m45 k hO_zs
  have hFO_gauge := pureRGDecimate_pullback_gaugeInvariant_m45 k hO_gauge
  have hFO_cont : Continuous (O ∘ pureRGDecimate k) := hO_cont.comp hcas.1.2.1
  have hLk0_dyad : rgScaleLattice k M 0 = 2 ^ k * M 0 := by
    rw [hcas.1.1 0]; rfl
  have heven_Lk0 : rgScaleLattice k M 0 = 2 * (2 ^ k * M₀) := by
    rw [hLk0_dyad, heven_M0]; ring
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hMfine2 : 2 ≤ 2 ^ k * M₀ := by nlinarith
  have hnn : ∀ τ : ℕ, 0 ≤ C_c τ := by
    intro τ
    dsimp only [C_c]
    rw [hpull.2.2 τ]
    exact sliceConnectedCorrelator_nonneg_all_times
      heven_Lk0 hMfine2 hβ hFO_zs hFO_gauge hFO_cont (2 ^ k * τ)
  have hrefl : ∀ {τ : ℕ}, τ ≤ M 0 → C_c (M 0 - τ) = C_c τ := by
    intro τ hτ
    dsimp only [C_c]
    rw [hpull.2.2 (M 0 - τ), hpull.2.2 τ]
    have h2M0 : 2 ^ k * M 0 = 2 * (2 ^ k * M₀) := by rw [heven_M0]; ring
    have hsub : 2 ^ k * (M 0 - τ) = 2 * (2 ^ k * M₀) - 2 ^ k * τ := by
      rw [Nat.mul_sub_left_distrib, h2M0]
    have hle_fine : 2 ^ k * τ ≤ 2 * (2 ^ k * M₀) := by
      rw [← h2M0]; exact Nat.mul_le_mul_left (2 ^ k) hτ
    rw [hsub]
    exact sliceConnectedCorrelator_reflect_period heven_Lk0 β hFO_zs hle_fine
  have hlc : ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M₀ → (C_c τ) ^ 2 ≤ C_c (τ - 1) * C_c (τ + 1) := by
    intro τ hτ1 hτM
    dsimp only [C_c]
    rw [hpull.2.2 τ, hpull.2.2 (τ - 1), hpull.2.2 (τ + 1)]
    cases k with
    | zero =>
        simp only [Nat.pow_zero, one_mul]
        exact sliceConnectedCorrelator_unit_logConvex
          heven_Lk0 hMfine2 hβ hFO_zs hFO_gauge hFO_cont hτ1 (by simpa using hτM)
    | succ k' =>
        have ha_le : 2 ^ k' * (τ - 1) ≤ 2 ^ (k' + 1) * M₀ := by
          rw [pow_succ']
          have : τ - 1 ≤ 2 * M₀ := by omega
          exact le_trans (Nat.mul_le_mul_left (2 ^ k') this) (by ring_nf; exact le_rfl)
        have hb_le : 2 ^ k' * (τ + 1) ≤ 2 ^ (k' + 1) * M₀ := by
          rw [pow_succ']
          have : τ + 1 ≤ 2 * M₀ := by omega
          exact le_trans (Nat.mul_le_mul_left (2 ^ k') this) (by ring_nf; exact le_rfl)
        have hcs := sliceConnectedCorrelator_hankel_cauchy_schwarz
          heven_Lk0 β hFO_zs hFO_cont ha_le hb_le
        have hsum_ab :
            2 ^ k' * (τ - 1) + 2 ^ k' * (τ + 1) = 2 ^ (k' + 1) * τ := by
          have ht : (τ - 1) + (τ + 1) = 2 * τ := by omega
          calc 2 ^ k' * (τ - 1) + 2 ^ k' * (τ + 1)
              = 2 ^ k' * ((τ - 1) + (τ + 1)) := (Nat.mul_add _ _ _).symm
            _ = 2 ^ k' * (2 * τ) := by rw [ht]
            _ = 2 ^ (k' + 1) * τ := by rw [pow_succ']; ring
        have h2a : 2 * (2 ^ k' * (τ - 1)) = 2 ^ (k' + 1) * (τ - 1) := by rw [pow_succ']; ring
        have h2b : 2 * (2 ^ k' * (τ + 1)) = 2 ^ (k' + 1) * (τ + 1) := by rw [pow_succ']; ring
        rwa [hsum_ab, h2a, h2b] at hcs
  have hrefl_2M0 : ∀ {τ : ℕ}, τ ≤ 2 * M₀ → C_c (2 * M₀ - τ) = C_c τ := by
    intro τ hτ
    simpa only [heven_M0] using hrefl (by rwa [heven_M0])
  rcases abstract_periodic_logConvex_hierarchy_m45 hM₀ C_c hnn hrefl_2M0 hlc with
    ⟨hanti, hturn, hrat⟩
  exact ⟨hpull, hnn, hrefl, hlc, hanti, hturn, hrat⟩

private theorem continuous_sub_const_fn_m45
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    Continuous (fun x : X => f x - c) :=
  hf.sub continuous_const

private theorem wilsonVariance_le_expect_sub_one_sq_m45
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {G : GaugeConfig N L → ℝ} (hG : Continuous G) :
    wilsonVariance N L β G ≤ wilsonExpectation N L β (fun U => (G U - 1) ^ 2) := by
  let μ := wilsonExpectation N L β G
  have hone : wilsonExpectation N L β (fun _ => (1 : ℝ)) = 1 := by
    unfold wilsonExpectation partitionFunction
    have hZ_ne : (∫ U : GaugeConfig N L, boltzmannWeight β U ∂(configHaar N L)) ≠ 0 :=
      ne_of_gt (partitionFunction_pos N L β)
    simp only [one_mul]
    exact div_self hZ_ne
  have hconst : ∀ a : ℝ, wilsonExpectation N L β (fun _ : GaugeConfig N L => a) = a := by
    intro a
    have ha : (fun _ : GaugeConfig N L => a) = fun _ => a * (1 : ℝ) := by funext _; ring
    rw [ha, wilsonExpectation_const_mul β a (fun _ => (1 : ℝ)), hone, mul_one]
  let f₁ : GaugeConfig N L → ℝ := fun U => (G U - μ) ^ 2
  let f₂ : GaugeConfig N L → ℝ := fun U => (2 * (μ - 1)) * (G U - μ)
  let f₃ : GaugeConfig N L → ℝ := fun _ => (μ - 1) ^ 2
  have hpt : (fun U : GaugeConfig N L => (G U - 1) ^ 2) =
      fun U => (f₁ U + f₂ U) + f₃ U := by
    funext U; dsimp only [f₁, f₂, f₃]; ring
  have c_dev : Continuous (fun U : GaugeConfig N L => G U - μ) :=
    continuous_sub_const_fn_m45 hG μ
  have c_sq : Continuous f₁ := continuous_sq_fn_m45 c_dev
  have c_lin : Continuous f₂ := continuous_const_mul_fn_m45 (2 * (μ - 1)) c_dev
  have hadd1 :
      wilsonExpectation N L β (fun U => (f₁ U + f₂ U) + f₃ U) =
        wilsonExpectation N L β (fun U => f₁ U + f₂ U) + wilsonExpectation N L β f₃ :=
    wilsonExpectation_add β (continuous_add.comp (c_sq.prodMk c_lin)) continuous_const
  have hadd2 :
      wilsonExpectation N L β (fun U => f₁ U + f₂ U) =
        wilsonExpectation N L β f₁ + wilsonExpectation N L β f₂ :=
    wilsonExpectation_add β c_sq c_lin
  have hlin :
      wilsonExpectation N L β f₂ =
        (2 * (μ - 1)) * wilsonExpectation N L β (fun U => G U - μ) :=
    wilsonExpectation_const_mul β (2 * (μ - 1)) (fun U => G U - μ)
  have hexp :
      wilsonExpectation N L β (fun U => (G U - 1) ^ 2) =
        wilsonVariance N L β G + (μ - 1) ^ 2 := by
    rw [hpt, hadd1, hadd2, hlin, hconst ((μ - 1) ^ 2)]
    have hdev0 : wilsonExpectation N L β (fun U => G U - μ) = 0 := by
      have hsub_eq : (fun U : GaugeConfig N L => G U - μ) =
          fun U => G U + (-μ) := by funext _; ring
      have hadd_dev :
          wilsonExpectation N L β (fun U => G U + (-μ)) =
            wilsonExpectation N L β G + wilsonExpectation N L β (fun _ => -μ) :=
        wilsonExpectation_add β hG continuous_const
      rw [hsub_eq, hadd_dev, hconst (-μ)]
      dsimp only [μ]; ring
    rw [hdev0]
    unfold wilsonVariance
    dsimp only [f₁, μ]
    ring
  linarith [sq_nonneg (μ - 1)]

private theorem coarseEffectiveRG_perimeter_variance_and_drop_m45
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {y : Site4D M} (hy0 : y 0 = 0) :
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    let P_y := zeroSliceSpatialPlaquette (N := N) y
    (1 / 2 : ℝ) ≤ weightedExpectation wk P_y ∧
    (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
      ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
          (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        weightedConnectedCorrelator wk P_y 0 - weightedConnectedCorrelator wk P_y τ) ∧
    ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
        (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      weightedVariance wk P_y ∧
    weightedVariance wk P_y ≤
      (72 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
  intro wk P_y
  have hN1 : 1 ≤ N := by omega
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_wc : constructiveWeakCouplingThreshold N ≤ β :=
    le_trans (le_max_left _ _) hβ_thr
  have hβ_12 : 12 * ((16 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6) ≤ β :=
    le_trans (le_max_right _ _) hβ_thr
  have hβ1 : 1 ≤ β := by
    have h2 : (2 : ℝ) ≤ constructiveWeakCouplingThreshold N := le_max_left _ _
    linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  -- Even decomposition of `rgScaleLattice k M`:
  let Mfine_half : Fin 4 → ℕ := fun α => 2 ^ k * M_half α
  have heven_fine : ∀ α : Fin 4, rgScaleLattice k M α = 2 * Mfine_half α := by
    intro α
    rw [hcas.1.1 α]
    unfold dyadicLattice
    dsimp only [Mfine_half]
    rw [heven_M α]
    ring
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hMfine_half2 : ∀ α : Fin 4, 2 ≤ Mfine_half α := by
    intro α
    dsimp only [Mfine_half]
    exact le_trans (hMh2 α) (by simpa only [one_mul] using Nat.mul_le_mul_right (M_half α) hpow1)
  have hM2 : ∀ α : Fin 4, 2 ≤ M α := by
    intro α; have := hMh2 α; have := heven_M α; omega
  have hLk2 : ∀ α : Fin 4, 2 ≤ rgScaleLattice k M α := by
    intro α; have := hMfine_half2 α; have := heven_fine α; omega
  have hpull := weightedExpectation_var_corr_pullback_m45 (N := N) k β
    (continuous_zeroSliceSpatialPlaquette (N := N) y)
    (zeroSliceSpatialPlaquette_gaugeTransform (N := N) y)
  -- Fine plaquette moments on `rgScaleLattice k M`:
  let B₁ : ℝ := (12 * (N : ℝ) * Real.exp (stage1CancelRate N / 6)) / β
  let B₂ : ℝ := (288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2
  have hfine1 : ∀ q : Plaquette4D (rgScaleLattice k M),
      wilsonExpectation N (rgScaleLattice k M) β
        (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)) ≤ B₁ :=
    fun q => (fine_plaquette_first_and_second_moment_le_m45
      hN heven_fine hMfine_half2 hβ1 hlogLs q).1
  have hfine2 : ∀ q : Plaquette4D (rgScaleLattice k M),
      wilsonExpectation N (rgScaleLattice k M) β
        (fun U => (frobNormSq ((plaquetteHolonomy U q).1 - 1)) ^ 2) ≤ B₂ :=
    fun q => (fine_plaquette_first_and_second_moment_le_m45
      hN heven_fine hMfine_half2 hβ1 hlogLs q).2
  rcases pureRGDecimate_plaquette_moments_le_m45 β k continuous_id hfine1 hfine2
    (zeroSlicePlaquette12 y) with ⟨hdec1, hdec2⟩
  -- 1. Prove `1 / 2 ≤ weightedExpectation wk P_y`:
  have hmean_ge : (1 / 2 : ℝ) ≤ weightedExpectation wk P_y := by
    rw [hpull.1]
    have hone : wilsonExpectation N (rgScaleLattice k M) β (fun _ => (1 : ℝ)) = 1 := by
      unfold wilsonExpectation partitionFunction
      simp only [one_mul]
      exact div_self (ne_of_gt (partitionFunction_pos N (rgScaleLattice k M) β))
    have hpt_def :
        ((zeroSliceSpatialPlaquette (N := N) y) ∘ pureRGDecimate k) =
        fun U => (1 : ℝ) +
          (-(1 / (2 * (N : ℝ)))) *
            frobNormSq ((plaquetteHolonomy (pureRGDecimate k U) (zeroSlicePlaquette12 y)).1 - 1) := by
      funext U
      dsimp only [Function.comp_apply]
      unfold zeroSliceSpatialPlaquette
      rw [sun_trace_re_div_eq_one_sub_frobNormSq_m45 hN1
        (plaquetteHolonomy (pureRGDecimate k U) (zeroSlicePlaquette12 y))]
      ring
    have c_frob : Continuous (fun U : GaugeConfig N (rgScaleLattice k M) =>
        frobNormSq ((plaquetteHolonomy (pureRGDecimate k U) (zeroSlicePlaquette12 y)).1 - 1)) :=
      (continuous_frobNormSq_plaquette_m45 (zeroSlicePlaquette12 y)).comp hcas.1.2.1
    rw [hpt_def,
      wilsonExpectation_add β
        (f := fun _ => (1 : ℝ))
        (g := fun U => (-(1 / (2 * (N : ℝ)))) *
          frobNormSq ((plaquetteHolonomy (pureRGDecimate k U) (zeroSlicePlaquette12 y)).1 - 1))
        continuous_const
        (continuous_const_mul_fn_m45 (-(1 / (2 * (N : ℝ)))) c_frob),
      wilsonExpectation_const_mul, hone]
    have hdef_le :
        (1 / (2 * (N : ℝ))) *
          wilsonExpectation N (rgScaleLattice k M) β
            (fun U =>
              frobNormSq ((plaquetteHolonomy (pureRGDecimate k U) (zeroSlicePlaquette12 y)).1 - 1)) ≤
        1 / 2 := by
      have hstep :
          (1 / (2 * (N : ℝ))) * (((16 : ℝ) ^ k) * B₁) =
            (6 * ((16 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β := by
        dsimp only [B₁]; field_simp [hNr_ne, hβ_ne]; ring
      calc (1 / (2 * (N : ℝ))) *
              wilsonExpectation N (rgScaleLattice k M) β
                (fun U =>
                  frobNormSq
                    ((plaquetteHolonomy (pureRGDecimate k U) (zeroSlicePlaquette12 y)).1 - 1))
          ≤ (1 / (2 * (N : ℝ))) * (((16 : ℝ) ^ k) * B₁) :=
            mul_le_mul_of_nonneg_left hdec1 (by positivity)
        _ = (6 * ((16 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β := hstep
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ hβ_pos]
            linarith
    linarith
  -- 2. Prove variance upper bound `weightedVariance wk P_y ≤ 72 * 256^k * exp(...) / β^2`:
  have hvar_le :
      weightedVariance wk P_y ≤
        (72 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    rw [hpull.2.1]
    have hFO_cont : Continuous ((zeroSliceSpatialPlaquette (N := N) y) ∘ pureRGDecimate k) :=
      (continuous_zeroSliceSpatialPlaquette y).comp hcas.1.2.1
    have hv1 := wilsonVariance_le_expect_sub_one_sq_m45 β hFO_cont
    have hpt_sq :
        (fun U : GaugeConfig N (rgScaleLattice k M) =>
          (((zeroSliceSpatialPlaquette (N := N) y) ∘ pureRGDecimate k) U - 1) ^ 2) =
        fun U => (1 / (4 * (N : ℝ) ^ 2)) *
          (frobNormSq
            ((plaquetteHolonomy (pureRGDecimate k U) (zeroSlicePlaquette12 y)).1 - 1)) ^ 2 := by
      funext U
      dsimp only [Function.comp_apply]
      unfold zeroSliceSpatialPlaquette
      rw [sun_trace_re_div_eq_one_sub_frobNormSq_m45 hN1
        (plaquetteHolonomy (pureRGDecimate k U) (zeroSlicePlaquette12 y))]
      field_simp [hNr_ne]
      ring
    rw [hpt_sq, wilsonExpectation_const_mul] at hv1
    calc wilsonVariance N (rgScaleLattice k M) β
            ((zeroSliceSpatialPlaquette (N := N) y) ∘ pureRGDecimate k)
        ≤ (1 / (4 * (N : ℝ) ^ 2)) * (((256 : ℝ) ^ k) * B₂) :=
          le_trans hv1 (mul_le_mul_of_nonneg_left hdec2 (by positivity))
      _ = (72 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
          dsimp only [B₂]; field_simp [hNr_ne, hβ_ne]; ring
  -- 3. Perimeter-growing `2^k / β^2` positive-time drop via `W_{2^k × 2^k}` identification:
  have hrect_fn :
      ((zeroSliceSpatialPlaquette (N := N) y) ∘ pureRGDecimate k) =
        planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k) := by
    funext U
    exact zeroSliceSpatialPlaquette_pureRGDecimate_eq_rect_m45 k hy0 U
  have hRL1 : 2 ^ k < rgScaleLattice k M 1 := by
    rw [hcas.1.1 1]
    unfold dyadicLattice
    have h2 : 2 ≤ M 1 := hM2 1
    calc 2 ^ k = 2 ^ k * 1 := (Nat.mul_one _).symm
      _ < 2 ^ k * M 1 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hRL2 : 2 ^ k < rgScaleLattice k M 2 := by
    rw [hcas.1.1 2]
    unfold dyadicLattice
    have h2 : 2 ≤ M 2 := hM2 2
    calc 2 ^ k = 2 ^ k * 1 := (Nat.mul_one _).symm
      _ < 2 ^ k * M 2 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hrect_drop := spatialPlanarRectWilsonLoopRe_positiveTime_correlator_drop_ge_inv_beta_sq
    (N := N) (L := rgScaleLattice k M) hN hLk2 (hMfine_half2 0) (heven_fine 0) hβ_pos
    (embedRGScaleSite k y) (embedRGScaleSite_zero_coord_m45 k hy0)
    (by decide : (1 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2)
    hpow1 hRL1 hpow1 hRL2
  have hmean_rect :
      (1 / 2 : ℝ) ≤
        wilsonExpectation N (rgScaleLattice k M) β
          (planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k)) := by
    rw [← hrect_fn, ← hpull.1]
    exact hmean_ge
  have hsq_rect :
      (1 / 4 : ℝ) ≤
        (wilsonExpectation N (rgScaleLattice k M) β
          (planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k))) ^ 2 := by
    nlinarith
  have hN2_sub_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hdrop : ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
      ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
          (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        weightedConnectedCorrelator wk P_y 0 - weightedConnectedCorrelator wk P_y τ := by
    intro τ hτ1 hτM
    rw [hpull.2.2 0, Nat.mul_zero, hpull.2.2 τ, hrect_fn]
    have ht1 : 1 ≤ 2 ^ k * τ := by nlinarith
    have ht_max : 2 ^ k * τ ≤ 2 * Mfine_half 0 - 1 := by
      have hM0_4 : 4 ≤ M 0 := by have := hMh2 0; have := heven_M 0; omega
      have h1 : 2 ^ k * τ ≤ 2 ^ k * (M 0 - 1) := Nat.mul_le_mul_left (2 ^ k) hτM
      have h2 : 2 * Mfine_half 0 = 2 ^ k * M 0 := by
        dsimp only [Mfine_half]; rw [heven_M 0]; ring
      have h3 : 2 ^ k * (M 0 - 1) + 2 ^ k = 2 ^ k * M 0 := by
        calc 2 ^ k * (M 0 - 1) + 2 ^ k
            = 2 ^ k * (M 0 - 1) + 2 ^ k * 1 := by ring
          _ = 2 ^ k * M 0 := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    have hd_raw := hrect_drop.2.2 (2 ^ k * τ) ht1 ht_max
    have hcoeff :
        ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
            (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
            ((((N : ℝ) ^ 2 - 1) / (576 * (N : ℝ) ^ 2 * β ^ 2)) *
              (wilsonExpectation N (rgScaleLattice k M) β
                (planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k))) ^ 2) := by
      have hrew :
          ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
            (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) =
          ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
            ((((N : ℝ) ^ 2 - 1) / (576 * (N : ℝ) ^ 2 * β ^ 2)) * (1 / 4 : ℝ)) := by
        field_simp [hNr_ne, hβ_ne]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq_rect (by positivity))
        (Nat.cast_nonneg _)
    exact le_trans hcoeff hd_raw
  -- 4. Deduce `((2^k + (2^k - 1))) * (N^2 - 1) / (2304 N^2 β^2) ≤ weightedVariance wk P_y`:
  have hvar_eq_corr0 : weightedConnectedCorrelator wk P_y 0 = weightedVariance wk P_y := by
    rw [hpull.2.2 0, Nat.mul_zero, hpull.2.1]
    unfold sliceConnectedCorrelator wilsonVariance
    simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
  have hC1_nn : 0 ≤ weightedConnectedCorrelator wk P_y 1 :=
    (coarseEffectiveRG_os_hierarchy_m45 k (heven_M 0) (hMh2 0) (le_of_lt hβ_pos)
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette y)
      (zeroSliceSpatialPlaquette_gaugeTransform y)
      (continuous_zeroSliceSpatialPlaquette y)).2.1 1
  have hM0_sub1 : 1 ≤ M 0 - 1 := by
    have := hMh2 0; have := heven_M 0; omega
  have hd1 := hdrop (τ := 1) le_rfl hM0_sub1
  have hvar_ge :
      ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
          (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        weightedVariance wk P_y := by
    linarith
  exact ⟨hmean_ge, hdrop, hvar_ge, hvar_le⟩

/-- **Flagship Theorem 2 (All-Scale `∀ k : ℕ` Coarse Effective-RG Osterwalder–Schrader Spectral
Positivity, Three-Point Log-Convexity, Midpoint Turnaround, and Constructive `Ω_N(2^k / β²)`
Perimeter Variance Growth)**:
1. **Exact `k`-Scale Zero-Slice Spatial Pullback & Planar `2^k × 2^k` Rectangular Wilson-Loop
   Identification**:
   - For every scale depth `k : ℕ` and coarse zero-slice spatial observable `O : GaugeConfig N M → ℝ`,
     `IsZeroSliceSpatialObservable (O ∘ pureRGDecimate k)` holds on `rgScaleLattice k M`;
   - For every `k : ℕ`, `y : Site4D M`, `μ : Fin 4`, `m : ℕ`, `pc : Plaquette4D M`, and
     `U : GaugeConfig N (rgScaleLattice k M)`,
     `lineHolonomy y μ m (pureRGDecimate k U) = lineHolonomy (embedRGScaleSite k y) μ (2^k * m) U`,
     `Re Tr(plaquetteHolonomy (pureRGDecimate k U) pc) / N = planarRectWilsonLoopRe (embedRGScaleSite k pc.1.1) pc.1.2.1 pc.1.2.2 (2^k) (2^k) U`,
     and whenever `y 0 = 0`,
     `zeroSliceSpatialPlaquette y (pureRGDecimate k U) = planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2^k) (2^k) U`.
2. **All-Scale (`∀ k : ℕ`) Coarse Effective-RG OS Spectral Positivity, Three-Point Log-Convexity,
   Half-Torus Monotonicity, Periodic Turnaround, and Step-Ratio Hierarchy**:
   On every even-time coarse torus `M` (`M 0 = 2 * M₀`, `2 ≤ M₀`) at `0 ≤ β`, for every scale depth
   `k : ℕ` and every continuous gauge-invariant coarse zero-slice spatial observable `O`, under
   `wk := iteratedPushWeight k (boltzmannWeight β)` and `C_c := weightedConnectedCorrelator wk O`:
   - `weightedExpectation wk O = wilsonExpectation N (rgScaleLattice k M) β (O ∘ pureRGDecimate k)`,
     `weightedVariance wk O = wilsonVariance N (rgScaleLattice k M) β (O ∘ pureRGDecimate k)`, and
     `C_c τ = sliceConnectedCorrelator N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) (2^k * τ)`;
   - `0 ≤ C_c τ` (`∀ τ : ℕ`), `C_c (M 0 - τ) = C_c τ` (`τ ≤ M 0`),
     `(C_c τ)² ≤ C_c (τ - 1) * C_c (τ + 1)` (`1 ≤ τ ≤ M₀`), `C_c τ₂ ≤ C_c τ₁` (`τ₁ ≤ τ₂ ≤ M₀`),
     `0 < C_c M₀ → 1 ≤ C_c (M₀ + 1) / C_c M₀`, and the monotone consecutive step-ratio hierarchy
     `C_c 1 / C_c 0 ≤ C_c (τ₁ + 1) / C_c τ₁ ≤ C_c (τ₂ + 1) / C_c τ₂ ≤ 1` (`τ₁ ≤ τ₂ < M₀`,
     `0 < C_c (τ₂ + 1)`).
3. **Constructive Perimeter-Enhanced `Ω_N(2^k / β²)` vs. `O_N(256^k / β²)` Two-Sided Effective-RG
   Glueball Variance & Positive-Time Drop**:
   For every `2 ≤ N`, scale depth `k : ℕ`, even coarse torus `M α = 2 * M_half α` (`∀ α, 2 ≤ M_half α`),
   `β ≥ constructiveMultiscaleThreshold N k` satisfying
   `∀ i : Fin 3, Real.log β ≤ (rgScaleLattice k M i.succ : ℝ)`, and coarse site `y : Site4D M` with
   `y 0 = 0`, letting `wk := iteratedPushWeight k (boltzmannWeight β)` and
   `P_y := zeroSliceSpatialPlaquette y`:
   - `1 / 2 ≤ weightedExpectation wk P_y`,
   - `((2^k + (2^k - 1) : ℕ) : ℝ) * ((N² - 1) / (2304 N² β²)) ≤ weightedConnectedCorrelator wk P_y 0 - weightedConnectedCorrelator wk P_y τ`
     for all `1 ≤ τ ≤ M 0 - 1`, and
   - `((2^k + (2^k - 1) : ℕ) : ℝ) * ((N² - 1) / (2304 N² β²)) ≤ weightedVariance wk P_y ≤ (72 * 256^k * Real.exp (stage1CancelRate N / 6)) / β²`. -/
theorem multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    (∀ k : ℕ,
      (∀ {O : GaugeConfig N M → ℝ},
        IsZeroSliceSpatialObservable O → IsZeroSliceSpatialObservable (O ∘ pureRGDecimate k)) ∧
      (∀ (y : Site4D M) (μ : Fin 4) (m : ℕ) (U : GaugeConfig N (rgScaleLattice k M)),
        lineHolonomy y μ m (pureRGDecimate k U) =
          lineHolonomy (embedRGScaleSite k y) μ (2 ^ k * m) U) ∧
      (∀ (pc : Plaquette4D M) (U : GaugeConfig N (rgScaleLattice k M)),
        (plaquetteHolonomy (pureRGDecimate k U) pc).1.trace.re / (N : ℝ) =
          planarRectWilsonLoopRe
            (embedRGScaleSite k pc.1.1) pc.1.2.1 pc.1.2.2 (2 ^ k) (2 ^ k) U) ∧
      (∀ {y : Site4D M}, y 0 = 0 → ∀ U : GaugeConfig N (rgScaleLattice k M),
        zeroSliceSpatialPlaquette y (pureRGDecimate k U) =
          planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k) U)) ∧
    (∀ (k : ℕ) {M₀ : ℕ}, M 0 = 2 * M₀ → 2 ≤ M₀ →
      ∀ {β : ℝ}, 0 ≤ β →
      ∀ {O : GaugeConfig N M → ℝ},
        IsZeroSliceSpatialObservable O →
        (∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ_c V) = O V) →
        Continuous O →
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
        let C_c := weightedConnectedCorrelator wk O
        (weightedExpectation wk O =
            wilsonExpectation N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) ∧
          weightedVariance wk O =
            wilsonVariance N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) ∧
          ∀ τ : ℕ,
            C_c τ =
              sliceConnectedCorrelator N (rgScaleLattice k M) β
                (O ∘ pureRGDecimate k) (2 ^ k * τ)) ∧
        (∀ τ : ℕ, 0 ≤ C_c τ) ∧
        (∀ {τ : ℕ}, τ ≤ M 0 → C_c (M 0 - τ) = C_c τ) ∧
        (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M₀ → (C_c τ) ^ 2 ≤ C_c (τ - 1) * C_c (τ + 1)) ∧
        (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ ≤ M₀ → C_c τ₂ ≤ C_c τ₁) ∧
        (0 < C_c M₀ → 1 ≤ C_c (M₀ + 1) / C_c M₀) ∧
        (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ < M₀ → 0 < C_c (τ₂ + 1) →
          0 < C_c 0 ∧ 0 < C_c (τ₁ + 1) ∧ 0 < C_c τ₁ ∧ 0 < C_c τ₂ ∧
          C_c 1 / C_c 0 ≤ C_c (τ₁ + 1) / C_c τ₁ ∧
          C_c (τ₁ + 1) / C_c τ₁ ≤ C_c (τ₂ + 1) / C_c τ₂ ∧
          C_c (τ₂ + 1) / C_c τ₂ ≤ 1)) ∧
    (2 ≤ N → ∀ (k : ℕ) {M_half : Fin 4 → ℕ},
      (∀ α : Fin 4, M α = 2 * M_half α) →
      (∀ α : Fin 4, 2 ≤ M_half α) →
      ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
      ∀ {y : Site4D M}, y 0 = 0 →
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
        let P_y := zeroSliceSpatialPlaquette (N := N) y
        (1 / 2 : ℝ) ≤ weightedExpectation wk P_y ∧
        (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
          ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
              (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            weightedConnectedCorrelator wk P_y 0 - weightedConnectedCorrelator wk P_y τ) ∧
        ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
            (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          weightedVariance wk P_y ∧
        weightedVariance wk P_y ≤
          (72 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2) :=
  ⟨fun k =>
      ⟨fun hO => isZeroSliceSpatialObservable_pureRGDecimate_m45 k hO,
       fun y μ m U => lineHolonomy_pureRGDecimate_m45 k y μ m U,
       fun pc U => plaquette_pureRGDecimate_eq_planarRectWilsonLoopRe_m45 k pc U,
       fun hy0 U => zeroSliceSpatialPlaquette_pureRGDecimate_eq_rect_m45 k hy0 U⟩,
   fun k {_M₀} hev hM₀ {_β} hβ {_O} hOzs hOg hOc =>
     coarseEffectiveRG_os_hierarchy_m45 k hev hM₀ hβ hOzs hOg hOc,
   fun hN k {_Mh} hev hMh2 {_β} hβ hlog {_y} hy0 =>
     coarseEffectiveRG_perimeter_variance_and_drop_m45 hN k hev hMh2 hβ hlog hy0⟩

/-! ## Section 3: Macroscopic `2^k`-Rung `blockFoldedTransfer` 3D Spatial Collar UV–IR
Variance-Loss Decomposition and `β²`-Cancelled Coarse-to-Fine Macroscopic-Lag (`2^k · τ`)
Single-Step Effective-Mass Bridge -/

private theorem sliceConnectedCorrelator_zero_eq_wilsonVariance_m45
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (F : GaugeConfig N L → ℝ) :
    sliceConnectedCorrelator N L β F 0 = wilsonVariance N L β F := by
  unfold sliceConnectedCorrelator wilsonVariance
  simp only [Nat.cast_zero, timeShiftConfig_zero, sq]

private theorem quarterTorus_multiscaleSlabCollarVariance_decomposition_m45
    {N : ℕ} {k : ℕ} (hk : 1 ≤ k)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (hM0 : M 0 = 4) (β : ℝ)
    {F : GaugeConfig N (rgScaleLattice k M) → ℝ}
    (hF_zs : IsZeroSliceSpatialObservable F)
    (hF_gauge : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N)
      (U : GaugeConfig N (rgScaleLattice k M)), F (gaugeTransform Γ U) = F U)
    (hF_cont : Continuous F) :
    let Lk := rgScaleLattice k M
    let w0 := boltzmannWeight (N := N) (L := Lk) β
    let wk := iteratedPushWeight k w0
    let Ek := iteratedCondExpectation k w0 F
    let F_UV : GaugeConfig N Lk → ℝ := fun U => F U - Ek (pureRGDecimate k U)
    let T : ℕ → GaugeConfig N Lk → ℝ := fun r => blockFoldedTransfer (2 * (2 ^ k)) 0 β r F
    wilsonVariance N Lk β (T (2 ^ k)) =
      weightedConnectedCorrelator wk Ek 2 + sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) ∧
    (∑ r ∈ Finset.range (2 ^ k),
      wilsonExpectation N Lk β (fun U => (T r U - T (r + 1) U) ^ 2)) =
      (weightedVariance wk Ek - weightedConnectedCorrelator wk Ek 2) +
        (iteratedExpectedUVVarianceSum k w0 F -
          sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2)) ∧
    0 ≤ iteratedExpectedUVVarianceSum k w0 F -
      sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) ∧
    iteratedExpectedUVVarianceSum k w0 F -
      sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) ≤
      2 * iteratedExpectedUVVarianceSum k w0 F ∧
    weightedVariance wk Ek - weightedConnectedCorrelator wk Ek 2 ≤
      (∑ r ∈ Finset.range (2 ^ k),
        wilsonExpectation N Lk β (fun U => (T r U - T (r + 1) U) ^ 2)) ∧
    (∑ r ∈ Finset.range (2 ^ k),
      wilsonExpectation N Lk β (fun U => (T r U - T (r + 1) U) ^ 2)) ≤
      (weightedVariance wk Ek - weightedConnectedCorrelator wk Ek 2) +
        2 * iteratedExpectedUVVarianceSum k w0 F := by
  intro Lk w0 wk Ek F_UV T
  have hj2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hLk0 : Lk 0 = 4 * (2 ^ k) := by
    dsimp only [Lk]
    rw [hcas.1.1 0]
    unfold dyadicLattice
    rw [hM0]
    ring
  have hqt := wilsonVariance_blockFoldedTransfer_quarterTorus_eq_correlator
    (N := N) (L := Lk) (j := 2 ^ k) hj2 hLk0 β hF_zs hF_gauge hF_cont
  have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
  have hw0_pos : ∀ U : GaugeConfig N Lk, 0 < w0 U := boltzmannWeight_pos β
  have hw0_gauge :
      ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk), w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  rcases hcas.2.1 hw0_cont hw0_pos hw0_gauge with ⟨_, _, _, _, _, hkF⟩
  have hvar_split : wilsonVariance N Lk β F =
      weightedVariance wk Ek + iteratedExpectedUVVarianceSum k w0 F :=
    (hkF hF_cont hF_gauge).2.2.2.2.2.1
  have hcorr_cas := hcas.2.2 β hF_cont hF_gauge
  have hc2 := (hcorr_cas.2.2 2).1
  have habs2 := (hcorr_cas.2.2 2).2
  have hmul_comm : 2 * (2 ^ k) = (2 ^ k) * 2 := Nat.mul_comm 2 (2 ^ k)
  have hvar_Tj :
      wilsonVariance N Lk β (T (2 ^ k)) =
        weightedConnectedCorrelator wk Ek 2 +
          sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) := by
    calc wilsonVariance N Lk β (T (2 ^ k))
        = sliceConnectedCorrelator N Lk β F (2 * (2 ^ k)) := hqt.2.1
      _ = sliceConnectedCorrelator N Lk β F (2 ^ k * 2) := by rw [hmul_comm]
      _ = weightedConnectedCorrelator wk Ek 2 +
            sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) := hc2
  have hC0_eq : sliceConnectedCorrelator N Lk β F 0 = wilsonVariance N Lk β F :=
    sliceConnectedCorrelator_zero_eq_wilsonVariance_m45 β F
  have hloss_eq :
      (∑ r ∈ Finset.range (2 ^ k),
        wilsonExpectation N Lk β (fun U => (T r U - T (r + 1) U) ^ 2)) =
        (weightedVariance wk Ek - weightedConnectedCorrelator wk Ek 2) +
          (iteratedExpectedUVVarianceSum k w0 F -
            sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2)) := by
    calc (∑ r ∈ Finset.range (2 ^ k),
            wilsonExpectation N Lk β (fun U => (T r U - T (r + 1) U) ^ 2))
        = sliceConnectedCorrelator N Lk β F 0 -
            sliceConnectedCorrelator N Lk β F (2 * (2 ^ k)) := hqt.2.2
      _ = wilsonVariance N Lk β F - sliceConnectedCorrelator N Lk β F (2 ^ k * 2) := by
          rw [hC0_eq, hmul_comm]
      _ = (weightedVariance wk Ek + iteratedExpectedUVVarianceSum k w0 F) -
            (weightedConnectedCorrelator wk Ek 2 +
              sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2)) := by
          rw [hvar_split, hc2]
      _ = (weightedVariance wk Ek - weightedConnectedCorrelator wk Ek 2) +
            (iteratedExpectedUVVarianceSum k w0 F -
              sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2)) := by ring
  have hFUV_abs :
      |sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2)| ≤
        iteratedExpectedUVVarianceSum k w0 F := by
    have hdiff_eq :
        sliceConnectedCorrelator N Lk β F (2 ^ k * 2) - weightedConnectedCorrelator wk Ek 2 =
          sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) := by linarith
    rwa [← hdiff_eq]
  rcases abs_le.mp hFUV_abs with ⟨hFUV_lo, hFUV_hi⟩
  have huv_nn :
      0 ≤ iteratedExpectedUVVarianceSum k w0 F -
        sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) := by linarith
  have huv_ub :
      iteratedExpectedUVVarianceSum k w0 F -
        sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) ≤
        2 * iteratedExpectedUVVarianceSum k w0 F := by linarith
  exact ⟨hvar_Tj, hloss_eq, huv_nn, huv_ub, by linarith, by linarith⟩

private theorem quarterTorus_pureRGDecimate_spatialPlaquette_collarVariance_bounds_m45
    {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    (hM0 : M 0 = 4)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {y : Site4D M} (hy0 : y 0 = 0) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let P_y := zeroSliceSpatialPlaquette (N := N) y
    let F_P : GaugeConfig N Lk → ℝ := P_y ∘ pureRGDecimate k
    let T_P : ℕ → GaugeConfig N Lk → ℝ := fun r => blockFoldedTransfer (2 * (2 ^ k)) 0 β r F_P
    (∑ r ∈ Finset.range (2 ^ k),
      wilsonExpectation N Lk β (fun U => (T_P r U - T_P (r + 1) U) ^ 2)) =
      weightedConnectedCorrelator wk P_y 0 - weightedConnectedCorrelator wk P_y 2 ∧
    ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
        (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      (∑ r ∈ Finset.range (2 ^ k),
        wilsonExpectation N Lk β (fun U => (T_P r U - T_P (r + 1) U) ^ 2)) ∧
    (∑ r ∈ Finset.range (2 ^ k),
      wilsonExpectation N Lk β (fun U => (T_P r U - T_P (r + 1) U) ^ 2)) ≤
      (72 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
  intro Lk wk P_y F_P T_P
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hFP_zs : IsZeroSliceSpatialObservable F_P :=
    isZeroSliceSpatialObservable_pureRGDecimate_m45 k
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette y)
  have hFP_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      F_P (gaugeTransform Γ U) = F_P U :=
    pureRGDecimate_pullback_gaugeInvariant_m45 k (zeroSliceSpatialPlaquette_gaugeTransform y)
  have hFP_cont : Continuous F_P :=
    (continuous_zeroSliceSpatialPlaquette y).comp hcas.1.2.1
  have hj2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hLk0 : Lk 0 = 4 * (2 ^ k) := by
    dsimp only [Lk]; rw [hcas.1.1 0]; unfold dyadicLattice; rw [hM0]; ring
  have hqt := wilsonVariance_blockFoldedTransfer_quarterTorus_eq_correlator
    (N := N) (L := Lk) (j := 2 ^ k) hj2 hLk0 β hFP_zs hFP_gauge hFP_cont
  have hpull := weightedExpectation_var_corr_pullback_m45 (N := N) k β
    (continuous_zeroSliceSpatialPlaquette (N := N) y)
    (zeroSliceSpatialPlaquette_gaugeTransform (N := N) y)
  have hexact :
      (∑ r ∈ Finset.range (2 ^ k),
        wilsonExpectation N Lk β (fun U => (T_P r U - T_P (r + 1) U) ^ 2)) =
        weightedConnectedCorrelator wk P_y 0 - weightedConnectedCorrelator wk P_y 2 := by
    have h0 : weightedConnectedCorrelator wk P_y 0 = sliceConnectedCorrelator N Lk β F_P 0 := by
      simpa only [Nat.mul_zero] using hpull.2.2 0
    have h2 : weightedConnectedCorrelator wk P_y 2 =
        sliceConnectedCorrelator N Lk β F_P (2 * (2 ^ k)) := by
      have hp2 := hpull.2.2 2
      rw [Nat.mul_comm (2 ^ k) 2] at hp2
      exact hp2
    rw [h0, h2]
    exact hqt.2.2
  have hper := coarseEffectiveRG_perimeter_variance_and_drop_m45
    hN k heven_M hMh2 hβ_thr hlogLs hy0
  have hdrop2 :
      ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
          (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        weightedConnectedCorrelator wk P_y 0 - weightedConnectedCorrelator wk P_y 2 :=
    hper.2.1 (τ := 2) (by omega) (by omega)
  have hβ_pos : 0 < β := by
    have h2 : (2 : ℝ) ≤ constructiveWeakCouplingThreshold N := le_max_left _ _
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    linarith
  have hC2_nn : 0 ≤ weightedConnectedCorrelator wk P_y 2 :=
    (coarseEffectiveRG_os_hierarchy_m45 k (heven_M 0) (hMh2 0) (le_of_lt hβ_pos)
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette y)
      (zeroSliceSpatialPlaquette_gaugeTransform y)
      (continuous_zeroSliceSpatialPlaquette y)).2.1 2
  have hC0_eq_var : weightedConnectedCorrelator wk P_y 0 = weightedVariance wk P_y := by
    rw [hpull.2.2 0, Nat.mul_zero, hpull.2.1]
    exact sliceConnectedCorrelator_zero_eq_wilsonVariance_m45 β F_P
  have hub :
      weightedConnectedCorrelator wk P_y 0 - weightedConnectedCorrelator wk P_y 2 ≤
        (72 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    linarith [hper.2.2.2]
  exact ⟨hexact, by linarith, by linarith⟩

private theorem wilsonVariance_le_expect_sub_const_sq_m45
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {G : GaugeConfig N L → ℝ} (hG : Continuous G) (c₀ : ℝ) :
    wilsonVariance N L β G ≤ wilsonExpectation N L β (fun U => (G U - c₀) ^ 2) := by
  let μ := wilsonExpectation N L β G
  have hone : wilsonExpectation N L β (fun _ => (1 : ℝ)) = 1 := by
    unfold wilsonExpectation partitionFunction
    have hZ_ne : (∫ U : GaugeConfig N L, boltzmannWeight β U ∂(configHaar N L)) ≠ 0 :=
      ne_of_gt (partitionFunction_pos N L β)
    simp only [one_mul]
    exact div_self hZ_ne
  have hconst : ∀ a : ℝ, wilsonExpectation N L β (fun _ : GaugeConfig N L => a) = a := by
    intro a
    have ha : (fun _ : GaugeConfig N L => a) = fun _ => a * (1 : ℝ) := by funext _; ring
    rw [ha, wilsonExpectation_const_mul β a (fun _ => (1 : ℝ)), hone, mul_one]
  let f₁ : GaugeConfig N L → ℝ := fun U => (G U - μ) ^ 2
  let f₂ : GaugeConfig N L → ℝ := fun U => (2 * (μ - c₀)) * (G U - μ)
  let f₃ : GaugeConfig N L → ℝ := fun _ => (μ - c₀) ^ 2
  have hpt : (fun U : GaugeConfig N L => (G U - c₀) ^ 2) =
      fun U => (f₁ U + f₂ U) + f₃ U := by
    funext U; dsimp only [f₁, f₂, f₃]; ring
  have c_dev : Continuous (fun U : GaugeConfig N L => G U - μ) :=
    continuous_sub_const_fn_m45 hG μ
  have c_sq : Continuous f₁ := continuous_sq_fn_m45 c_dev
  have c_lin : Continuous f₂ := continuous_const_mul_fn_m45 (2 * (μ - c₀)) c_dev
  have hadd1 :
      wilsonExpectation N L β (fun U => (f₁ U + f₂ U) + f₃ U) =
        wilsonExpectation N L β (fun U => f₁ U + f₂ U) + wilsonExpectation N L β f₃ :=
    wilsonExpectation_add β (continuous_add.comp (c_sq.prodMk c_lin)) continuous_const
  have hadd2 :
      wilsonExpectation N L β (fun U => f₁ U + f₂ U) =
        wilsonExpectation N L β f₁ + wilsonExpectation N L β f₂ :=
    wilsonExpectation_add β c_sq c_lin
  have hlin :
      wilsonExpectation N L β f₂ =
        (2 * (μ - c₀)) * wilsonExpectation N L β (fun U => G U - μ) :=
    wilsonExpectation_const_mul β (2 * (μ - c₀)) (fun U => G U - μ)
  have hexp :
      wilsonExpectation N L β (fun U => (G U - c₀) ^ 2) =
        wilsonVariance N L β G + (μ - c₀) ^ 2 := by
    rw [hpt, hadd1, hadd2, hlin, hconst ((μ - c₀) ^ 2)]
    have hdev0 : wilsonExpectation N L β (fun U => G U - μ) = 0 := by
      have hsub_eq : (fun U : GaugeConfig N L => G U - μ) =
          fun U => G U + (-μ) := by funext _; ring
      have hadd_dev :
          wilsonExpectation N L β (fun U => G U + (-μ)) =
            wilsonExpectation N L β G + wilsonExpectation N L β (fun _ => -μ) :=
        wilsonExpectation_add β hG continuous_const
      rw [hsub_eq, hadd_dev, hconst (-μ)]
      dsimp only [μ]; ring
    rw [hdev0]
    unfold wilsonVariance
    dsimp only [f₁, μ]
    ring
  linarith [sq_nonneg (μ - c₀)]

private theorem plaquetteAverage_wilsonVariance_le_inv_beta_sq_m45
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M_half : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, L α = 2 * M_half α) (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (P : ι → Plaquette4D L) :
    let F : GaugeConfig N L → ℝ :=
      fun U => (∑ i ∈ s, (plaquetteHolonomy U (P i)).1.trace.re / (N : ℝ)) / (s.card : ℝ)
    wilsonVariance N L β F ≤
      (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
  intro F
  have hN1 : 1 ≤ N := by omega
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_ne : β ≠ 0 := by linarith
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs)
  have hc_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hc_pos
  have hF_cont : Continuous F :=
    (continuous_finsetSum s fun i _ => continuous_singlePlaquette_m45 (P i)).div_const _
  have hv := wilsonVariance_le_expect_sub_const_sq_m45 β hF_cont 1
  let g : ι → GaugeConfig N L → ℝ := fun i U =>
    (1 / (4 * (N : ℝ) ^ 2)) * (frobNormSq ((plaquetteHolonomy U (P i)).1 - 1)) ^ 2
  have hg_cont : ∀ i : ι, Continuous (g i) := fun i =>
    continuous_const_mul_fn_m45 _
      (continuous_sq_fn_m45 (continuous_frobNormSq_plaquette_m45 (P i)))
  have hpt : ∀ U : GaugeConfig N L,
      (F U - 1) ^ 2 ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, g i U := by
    intro U
    have hsum_one : (1 : ℝ) = (∑ _i ∈ s, (1 : ℝ)) / (s.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hc_ne]
    have hdiff : F U - 1 =
        (∑ i ∈ s, ((plaquetteHolonomy U (P i)).1.trace.re / (N : ℝ) - 1)) / (s.card : ℝ) := by
      dsimp only [F]
      conv_lhs => rw [hsum_one]
      rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [hdiff]
    have hcs := finset_avg_sq_le_avg_sq_m45 s hs
      (fun i => (plaquetteHolonomy U (P i)).1.trace.re / (N : ℝ) - 1)
    have hterm : ∀ i : ι,
        ((plaquetteHolonomy U (P i)).1.trace.re / (N : ℝ) - 1) ^ 2 = g i U := by
      intro i
      dsimp only [g]
      rw [sun_trace_re_div_eq_one_sub_frobNormSq_m45 hN1 (plaquetteHolonomy U (P i))]
      field_simp [hNr_ne]; ring
    simp_rw [hterm] at hcs
    calc ((∑ i ∈ s, ((plaquetteHolonomy U (P i)).1.trace.re / (N : ℝ) - 1)) / (s.card : ℝ)) ^ 2
        ≤ (∑ i ∈ s, g i U) / (s.card : ℝ) := hcs
      _ = (1 / (s.card : ℝ)) * ∑ i ∈ s, g i U := by ring
  have hmono := wilsonExpectation_mono_cont_m45 β
    (fun U => (F U - 1) ^ 2)
    (fun U => (1 / (s.card : ℝ)) * ∑ i ∈ s, g i U)
    (continuous_sq_fn_m45 (continuous_sub_const_fn_m45 hF_cont 1))
    (continuous_const_mul_fn_m45 _ (continuous_finsetSum s fun i _ => hg_cont i))
    hpt
  rw [wilsonExpectation_const_mul β (1 / (s.card : ℝ)) (fun U => ∑ i ∈ s, g i U),
    wilsonExpectation_finset_sum_m45 β s g (fun i _ => hg_cont i)] at hmono
  have hgi_le : ∀ i ∈ s,
      wilsonExpectation N L β (g i) ≤
        (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    intro i _
    have hm2 := (fine_plaquette_first_and_second_moment_le_m45 hN heven hM2 hβ hlogLs (P i)).2
    have hcm : wilsonExpectation N L β (g i) =
        (1 / (4 * (N : ℝ) ^ 2)) *
          wilsonExpectation N L β
            (fun U => (frobNormSq ((plaquetteHolonomy U (P i)).1 - 1)) ^ 2) :=
      wilsonExpectation_const_mul β (1 / (4 * (N : ℝ) ^ 2)) _
    rw [hcm]
    calc (1 / (4 * (N : ℝ) ^ 2)) *
            wilsonExpectation N L β
              (fun U => (frobNormSq ((plaquetteHolonomy U (P i)).1 - 1)) ^ 2)
        ≤ (1 / (4 * (N : ℝ) ^ 2)) *
            ((288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) :=
          mul_le_mul_of_nonneg_left hm2 (by positivity)
      _ = (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
          field_simp [hNr_ne, hβ_ne]; ring
  have hsum_le :
      (∑ i ∈ s, wilsonExpectation N L β (g i)) ≤
        (s.card : ℝ) * ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
    calc (∑ i ∈ s, wilsonExpectation N L β (g i))
        ≤ ∑ _i ∈ s, ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) :=
          Finset.sum_le_sum hgi_le
      _ = (s.card : ℝ) * ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc wilsonVariance N L β F
      ≤ wilsonExpectation N L β (fun U => (F U - 1) ^ 2) := hv
    _ ≤ (1 / (s.card : ℝ)) *
          ((s.card : ℝ) * ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2)) :=
        le_trans hmono (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
        field_simp [hc_ne]

private theorem isZeroSliceSpatialObservable_sliceZeroMomentum0_m45
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] :
    IsZeroSliceSpatialObservable
      (sliceZeroMomentumOctahedralClover (N := N) (L := L) (0 : ZMod (L 0))) := by
  intro U₁ U₂ heq
  rw [sliceZeroMomentum_eq_zeroSlice_sum_m45 U₁, sliceZeroMomentum_eq_zeroSlice_sum_m45 U₂]
  refine congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
    (Finset.sum_congr rfl fun y _ => ?_)
  exact isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette
    (embedZeroSliceSite y) U₁ U₂ heq

private theorem zeroMomentumClover_wilsonVariance_le_inv_beta_sq_m45
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M_half : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, L α = 2 * M_half α) (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) :
    wilsonVariance N L β (sliceZeroMomentumOctahedralClover (0 : ZMod (L 0))) ≤
      (((L 1 * L 2 * L 3 : ℕ) : ℝ) *
        (72 * Real.exp (stage1CancelRate N / 6))) / β ^ 2 := by
  let F : GaugeConfig N L → ℝ := sliceZeroMomentumOctahedralClover (0 : ZMod (L 0))
  let S3 := ZMod (L 1) × ZMod (L 2) × ZMod (L 3)
  let V3_nat : ℕ := L 1 * L 2 * L 3
  have hV3_pos_nat : 0 < V3_nat :=
    Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne (L 1)))
      (Nat.pos_of_ne_zero (NeZero.ne (L 2))))
      (Nat.pos_of_ne_zero (NeZero.ne (L 3)))
  have hV3_pos : (0 : ℝ) < (V3_nat : ℝ) := Nat.cast_pos.mpr hV3_pos_nat
  have hV3_ne : (V3_nat : ℝ) ≠ 0 := ne_of_gt hV3_pos
  have hsqrt_ne : Real.sqrt (V3_nat : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hV3_pos)
  have hcard_S3 : ((Finset.univ : Finset S3).card : ℝ) = (V3_nat : ℝ) := by
    rw [Finset.card_univ]
    dsimp only [S3, V3_nat]
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
    push_cast; ring
  have hF_cont : Continuous F := continuous_sliceZeroMomentum0_m45
  have hv := wilsonVariance_le_expect_sub_const_sq_m45 β hF_cont (Real.sqrt (V3_nat : ℝ))
  let d : S3 → GaugeConfig N L → ℝ := fun y U =>
    zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y) U - 1
  have hd_sq_cont : ∀ y : S3, Continuous (fun U => (d y U) ^ 2) := fun y =>
    continuous_sq_fn_m45
      (continuous_sub_const_fn_m45
        (continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y)) 1)
  have hpt : ∀ U : GaugeConfig N L,
      (F U - Real.sqrt (V3_nat : ℝ)) ^ 2 ≤
        ∑ y ∈ (Finset.univ : Finset S3), (d y U) ^ 2 := by
    intro U
    have hF_eq : F U = (1 / Real.sqrt (V3_nat : ℝ)) *
        ∑ y ∈ (Finset.univ : Finset S3),
          zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y) U :=
      sliceZeroMomentum_eq_zeroSlice_sum_m45 U
    have hsqrt_id : Real.sqrt (V3_nat : ℝ) =
        (1 / Real.sqrt (V3_nat : ℝ)) * ∑ _y ∈ (Finset.univ : Finset S3), (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_S3]
      field_simp [hsqrt_ne]
      exact Real.sq_sqrt (le_of_lt hV3_pos)
    have hsub : F U - Real.sqrt (V3_nat : ℝ) =
        (1 / Real.sqrt (V3_nat : ℝ)) * ∑ y ∈ (Finset.univ : Finset S3), d y U := by
      rw [hF_eq]
      conv_lhs => rhs; rw [hsqrt_id]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, mul_pow, one_div, inv_pow, Real.sq_sqrt (le_of_lt hV3_pos)]
    have hcs := sq_sum_le_card_mul_sum_sq_m45 (Finset.univ : Finset S3) (fun y => d y U)
    rw [hcard_S3] at hcs
    calc (V3_nat : ℝ)⁻¹ * (∑ y ∈ (Finset.univ : Finset S3), d y U) ^ 2
        ≤ (V3_nat : ℝ)⁻¹ * ((V3_nat : ℝ) * ∑ y ∈ (Finset.univ : Finset S3), (d y U) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ∑ y ∈ (Finset.univ : Finset S3), (d y U) ^ 2 := by
          field_simp [hV3_ne]
  have hmono := wilsonExpectation_mono_cont_m45 β
    (fun U => (F U - Real.sqrt (V3_nat : ℝ)) ^ 2)
    (fun U => ∑ y ∈ (Finset.univ : Finset S3), (d y U) ^ 2)
    (continuous_sq_fn_m45 (continuous_sub_const_fn_m45 hF_cont (Real.sqrt (V3_nat : ℝ))))
    (continuous_finsetSum _ fun y _ => hd_sq_cont y)
    hpt
  rw [wilsonExpectation_finset_sum_m45 β (Finset.univ : Finset S3)
    (fun y U => (d y U) ^ 2) (fun y _ => hd_sq_cont y)] at hmono
  -- Bound each `⟨(P_oct(y) - 1)^2⟩_β ≤ 72 exp(c_1(N)/6) / β^2`:
  have hN1 : 1 ≤ N := by omega
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_ne : β ≠ 0 := by linarith
  have hy_le : ∀ y ∈ (Finset.univ : Finset S3),
      wilsonExpectation N L β (fun U => (d y U) ^ 2) ≤
        (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    intro y _
    let s12 : Finset CloverIdx := Finset.univ
    have hs12_ne : s12.Nonempty :=
      ⟨(⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩, false, false), Finset.mem_univ _⟩
    have hcard12 : (s12.card : ℝ) = 12 := by
      dsimp only [s12]; rw [Finset.card_univ, card_cloverIdx]; norm_num
    let g12 : CloverIdx → GaugeConfig N L → ℝ := fun c U =>
      (1 / (4 * (N : ℝ) ^ 2)) *
        (frobNormSq ((plaquetteHolonomy U (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1 - 1)) ^ 2
    have hg12_cont : ∀ c : CloverIdx, Continuous (g12 c) := fun c =>
      continuous_const_mul_fn_m45 _
        (continuous_sq_fn_m45 (continuous_frobNormSq_plaquette_m45 _))
    have hpt12 : ∀ U : GaugeConfig N L,
        (d y U) ^ 2 ≤ (1 / (s12.card : ℝ)) * ∑ c ∈ s12, g12 c U := by
      intro U
      have hd_eq : d y U =
          (∑ c ∈ s12,
            ((plaquetteHolonomy U
              (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1.trace.re / (N : ℝ) - 1)) /
            (s12.card : ℝ) := by
        dsimp only [d]
        unfold zeroSliceOctahedralScalarPlaquette
        dsimp only [s12]
        rw [hcard12, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
        have hc_num : (Finset.univ : Finset CloverIdx).card = 12 := card_cloverIdx
        rw [hc_num]
        push_cast
        field_simp [hNr_ne]
      rw [hd_eq]
      have hcs12 := finset_avg_sq_le_avg_sq_m45 s12 hs12_ne
        (fun c => (plaquetteHolonomy U
          (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1.trace.re / (N : ℝ) - 1)
      have hterm12 : ∀ c : CloverIdx,
          ((plaquetteHolonomy U
            (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1.trace.re / (N : ℝ) - 1) ^ 2 =
          g12 c U := by
        intro c
        dsimp only [g12]
        rw [sun_trace_re_div_eq_one_sub_frobNormSq_m45 hN1 _]
        field_simp [hNr_ne]; ring
      simp_rw [hterm12] at hcs12
      calc ((∑ c ∈ s12,
              ((plaquetteHolonomy U
                (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1.trace.re / (N : ℝ) - 1)) /
              (s12.card : ℝ)) ^ 2
          ≤ (∑ c ∈ s12, g12 c U) / (s12.card : ℝ) := hcs12
        _ = (1 / (s12.card : ℝ)) * ∑ c ∈ s12, g12 c U := by ring
    have hm12 := wilsonExpectation_mono_cont_m45 β
      (fun U => (d y U) ^ 2)
      (fun U => (1 / (s12.card : ℝ)) * ∑ c ∈ s12, g12 c U)
      (hd_sq_cont y)
      (continuous_const_mul_fn_m45 _ (continuous_finsetSum s12 fun c _ => hg12_cont c))
      hpt12
    rw [wilsonExpectation_const_mul β (1 / (s12.card : ℝ)) (fun U => ∑ c ∈ s12, g12 c U),
      wilsonExpectation_finset_sum_m45 β s12 g12 (fun c _ => hg12_cont c)] at hm12
    have hc_le : ∀ c ∈ s12,
        wilsonExpectation N L β (g12 c) ≤
          (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
      intro c _
      have hm2 := (fine_plaquette_first_and_second_moment_le_m45 hN heven hM2 hβ hlogLs
        (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).2
      rw [wilsonExpectation_const_mul β (1 / (4 * (N : ℝ) ^ 2)) _]
      calc (1 / (4 * (N : ℝ) ^ 2)) *
              wilsonExpectation N L β
                (fun U =>
                  (frobNormSq ((plaquetteHolonomy U
                    (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1 - 1)) ^ 2)
          ≤ (1 / (4 * (N : ℝ) ^ 2)) *
              ((288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) :=
            mul_le_mul_of_nonneg_left hm2 (by positivity)
        _ = (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
            field_simp [hNr_ne, hβ_ne]; ring
    have hsum12_le :
        (∑ c ∈ s12, wilsonExpectation N L β (g12 c)) ≤
          (s12.card : ℝ) * ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
      calc (∑ c ∈ s12, wilsonExpectation N L β (g12 c))
          ≤ ∑ _c ∈ s12, ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) :=
            Finset.sum_le_sum hc_le
        _ = (s12.card : ℝ) * ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hs12_card_ne : (s12.card : ℝ) ≠ 0 := by rw [hcard12]; norm_num
    calc wilsonExpectation N L β (fun U => (d y U) ^ 2)
        ≤ (1 / (s12.card : ℝ)) *
            ((s12.card : ℝ) * ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2)) :=
          le_trans hm12 (mul_le_mul_of_nonneg_left hsum12_le (by positivity))
      _ = (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
          field_simp [hs12_card_ne]
  have hsum_y_le :
      (∑ y ∈ (Finset.univ : Finset S3), wilsonExpectation N L β (fun U => (d y U) ^ 2)) ≤
        (V3_nat : ℝ) * ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
    calc (∑ y ∈ (Finset.univ : Finset S3), wilsonExpectation N L β (fun U => (d y U) ^ 2))
        ≤ ∑ _y ∈ (Finset.univ : Finset S3),
            ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) :=
          Finset.sum_le_sum hy_le
      _ = (V3_nat : ℝ) * ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_S3]
  calc wilsonVariance N L β F
      ≤ (V3_nat : ℝ) * ((72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) :=
        le_trans hv (le_trans hmono hsum_y_le)
    _ = (((L 1 * L 2 * L 3 : ℕ) : ℝ) * (72 * Real.exp (stage1CancelRate N / 6))) / β ^ 2 := by
        dsimp only [V3_nat]; ring

private theorem macroscopicLag_stepRatio_of_rescaled_coarse_correlator_floor_m45
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β : ℝ} (hβ_pos : 0 < β)
    {F : GaugeConfig N (rgScaleLattice k M) → ℝ}
    (hF_zs : IsZeroSliceSpatialObservable F)
    (hF_gauge : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N)
      (U : GaugeConfig N (rgScaleLattice k M)), F (gaugeTransform Γ U) = F U)
    (hF_cont : Continuous F)
    {C_var_ub C_uv_ub : ℝ}
    (hvar_ub : sliceConnectedCorrelator N (rgScaleLattice k M) β F 0 ≤ C_var_ub / β ^ 2)
    (huv_ub :
      iteratedExpectedUVVarianceSum k
        (boltzmannWeight (N := N) (L := rgScaleLattice k M) β) F ≤ C_uv_ub / β ^ 2) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
    let C_F := sliceConnectedCorrelator N Lk β F
    let C_IR := weightedConnectedCorrelator wk Ek
    (∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ C_uv_ub) ∧
    (∀ {τ : ℕ}, 1 ≤ τ → τ < M₀ →
      ∀ {c_IR : ℝ}, 0 < c_IR → C_uv_ub + c_IR ≤ β ^ 2 * C_IR τ →
        c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) ∧
        0 < C_F (2 ^ k * τ) ∧
        0 < C_F (2 ^ k * τ + 1) ∧
        Real.exp (-(Real.log (C_var_ub / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
          C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
        C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
        ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M₀ →
          (Real.exp (-(Real.log (C_var_ub / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
            C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ)) := by
  intro Lk wk Ek C_F C_IR
  have hβ2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ_pos
  have hβ2_ne : β ^ 2 ≠ 0 := ne_of_gt hβ2_pos
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hcorr_cas := hcas.2.2 β hF_cont hF_gauge
  have hrescaled_var : β ^ 2 * C_F 0 ≤ C_var_ub := by
    calc β ^ 2 * C_F 0
        ≤ β ^ 2 * (C_var_ub / β ^ 2) := mul_le_mul_of_nonneg_left hvar_ub (le_of_lt hβ2_pos)
      _ = C_var_ub := by field_simp [hβ2_ne]
  have hrescaled_uv :
      β ^ 2 * iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β) F ≤
        C_uv_ub := by
    calc β ^ 2 * iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β) F
        ≤ β ^ 2 * (C_uv_ub / β ^ 2) := mul_le_mul_of_nonneg_left huv_ub (le_of_lt hβ2_pos)
      _ = C_uv_ub := by field_simp [hβ2_ne]
  have hrescaled_diff : ∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ C_uv_ub := by
    intro τ
    have hfactor : β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ =
        β ^ 2 * (C_F (2 ^ k * τ) - C_IR τ) := by ring
    rw [hfactor, abs_mul, abs_of_pos hβ2_pos]
    exact le_trans
      (mul_le_mul_of_nonneg_left (hcorr_cas.2.2 τ).2 (le_of_lt hβ2_pos))
      hrescaled_uv
  refine ⟨hrescaled_diff, fun {τ} hτ1 hτ_lt {c_IR} hc_pos hfloor => ?_⟩
  have habs_τ := abs_le.mp (hrescaled_diff τ)
  have hβ2_CF_ge : c_IR ≤ β ^ 2 * C_F (2 ^ k * τ) := by linarith [habs_τ.1]
  have hCF_ge : c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) := by
    rw [div_le_iff₀ hβ2_pos]
    linarith
  have hCF_pos : 0 < C_F (2 ^ k * τ) := lt_of_lt_of_le (div_pos hc_pos hβ2_pos) hCF_ge
  -- Apply periodic OS secant-root hierarchy on `Lk` with half-period `M_fine0 := 2^k * M₀`:
  let M_fine0 : ℕ := 2 ^ k * M₀
  have hpow_pos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
  have hpow1 : 1 ≤ 2 ^ k := hpow_pos
  have heven_Lk0 : Lk 0 = 2 * M_fine0 := by
    dsimp only [Lk, M_fine0]
    rw [hcas.1.1 0]
    unfold dyadicLattice
    rw [heven_M0]
    ring
  have hMfine0_2 : 2 ≤ M_fine0 := by
    dsimp only [M_fine0]
    nlinarith
  have hm_pos : 0 < 2 ^ k * τ := Nat.mul_pos hpow_pos (by omega)
  have hm_lt : 2 ^ k * τ < M_fine0 := Nat.mul_lt_mul_of_pos_left hτ_lt hpow_pos
  have hos := temporalCorrelator_periodicTurnaround_secantRoot_and_weakCoupling_stepRatio_bounds.1
    heven_Lk0 hMfine0_2 (le_of_lt hβ_pos) hF_zs hF_gauge hF_cont
  rcases hos.2.2.2.2 (t₀ := 0) (m := 2 ^ k * τ) hm_pos hm_lt hCF_pos with
    ⟨hCF_succ_pos, hCF0_pos, _, hsec_exp, hs_pow⟩
  have hratio_le_one : C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 :=
    (hos.2.2.2.1 (τ₁ := 2 ^ k * τ) (τ₂ := 2 ^ k * τ) le_rfl hm_lt hCF_succ_pos).2.2.2.2.2.2.2
  -- Cancel `β^2` in `C_F 0 / C_F (2^k * τ) ≤ C_var_ub / c_IR`:
  have hβ2_CF0_pos : 0 < β ^ 2 * C_F 0 := mul_pos hβ2_pos hCF0_pos
  have hCvar_pos : 0 < C_var_ub := lt_of_lt_of_le hβ2_CF0_pos hrescaled_var
  have hquot_le : C_F 0 / C_F (2 ^ k * τ) ≤ C_var_ub / c_IR := by
    have hcancel : C_F 0 / C_F (2 ^ k * τ) = (β ^ 2 * C_F 0) / (β ^ 2 * C_F (2 ^ k * τ)) :=
      (mul_div_mul_left (C_F 0) (C_F (2 ^ k * τ)) hβ2_ne).symm
    rw [hcancel]
    calc (β ^ 2 * C_F 0) / (β ^ 2 * C_F (2 ^ k * τ))
        ≤ C_var_ub / (β ^ 2 * C_F (2 ^ k * τ)) :=
          div_le_div_of_nonneg_right hrescaled_var (le_of_lt (mul_pos hβ2_pos hCF_pos))
      _ ≤ C_var_ub / c_IR :=
          div_le_div_of_nonneg_left (le_of_lt hCvar_pos) hc_pos hβ2_CF_ge
  have hlog_le : Real.log (C_F 0 / C_F (2 ^ k * τ)) ≤ Real.log (C_var_ub / c_IR) :=
    Real.log_le_log (div_pos hCF0_pos hCF_pos) hquot_le
  have hm_real_pos : (0 : ℝ) < ((2 ^ k * τ : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
  have hexp_arg_le :
      -(Real.log (C_var_ub / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ) ≤
        -(Real.log (C_F 0 / C_F (2 ^ k * τ))) / ((2 ^ k * τ - 0 : ℕ) : ℝ) := by
    rw [Nat.sub_zero]
    exact div_le_div_of_nonneg_right (neg_le_neg hlog_le) (le_of_lt hm_real_pos)
  have hstep_floor :
      Real.exp (-(Real.log (C_var_ub / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
        C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) :=
    le_trans (Real.exp_le_exp.mpr hexp_arg_le) hsec_exp
  refine ⟨hCF_ge, hCF_pos, hCF_succ_pos, hstep_floor, hratio_le_one, fun {s} hs => ?_⟩
  exact le_trans
    (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hstep_floor s)
    (hs_pow hs)

private theorem canonicalGlueballs_macroscopicLag_stepRatio_m45
    {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM2 : ∀ α : Fin 4, 2 ≤ M α) (hM₀ : 2 ≤ M₀)
    {β : ℝ} (hβ1 : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let C_var0 : ℝ := 72 * Real.exp (stage1CancelRate N / 6)
    let C_uv_k : ℝ := 72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)
    let V3_k : ℝ := ((8 : ℝ) ^ k) * ((M 1 * M 2 * M 3 : ℕ) : ℝ)
    (∀ (x : Site4D Lk),
      let F := zeroSliceSpatialPlaquette (N := N) x
      let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
      let C_F := sliceConnectedCorrelator N Lk β F
      let C_IR := weightedConnectedCorrelator wk Ek
      C_F 0 ≤ C_var0 / β ^ 2 ∧
      (∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ C_uv_k) ∧
      (∀ {τ : ℕ}, 1 ≤ τ → τ < M₀ →
        ∀ {c_IR : ℝ}, 0 < c_IR → C_uv_k + c_IR ≤ β ^ 2 * C_IR τ →
          c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) ∧
          Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
            C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
          C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
          ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M₀ →
            (Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
              C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))) ∧
    (∀ (x : Site4D Lk),
      let F := zeroSliceCubicScalarPlaquette (N := N) x
      let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
      let C_F := sliceConnectedCorrelator N Lk β F
      let C_IR := weightedConnectedCorrelator wk Ek
      C_F 0 ≤ C_var0 / β ^ 2 ∧
      (∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ C_uv_k) ∧
      (∀ {τ : ℕ}, 1 ≤ τ → τ < M₀ →
        ∀ {c_IR : ℝ}, 0 < c_IR → C_uv_k + c_IR ≤ β ^ 2 * C_IR τ →
          c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) ∧
          Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
            C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
          C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
          ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M₀ →
            (Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
              C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))) ∧
    (∀ (x : Site4D Lk),
      let F := zeroSliceOctahedralScalarPlaquette (N := N) x
      let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
      let C_F := sliceConnectedCorrelator N Lk β F
      let C_IR := weightedConnectedCorrelator wk Ek
      C_F 0 ≤ C_var0 / β ^ 2 ∧
      (∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ C_uv_k) ∧
      (∀ {τ : ℕ}, 1 ≤ τ → τ < M₀ →
        ∀ {c_IR : ℝ}, 0 < c_IR → C_uv_k + c_IR ≤ β ^ 2 * C_IR τ →
          c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) ∧
          Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
            C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
          C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
          ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M₀ →
            (Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
              C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))) ∧
    (let F := sliceZeroMomentumOctahedralClover (N := N) (L := Lk) (0 : ZMod (Lk 0))
     let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
     let C_F := sliceConnectedCorrelator N Lk β F
     let C_IR := weightedConnectedCorrelator wk Ek
     C_F 0 ≤ (V3_k * C_var0) / β ^ 2 ∧
     (∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ V3_k * C_uv_k) ∧
     (∀ {τ : ℕ}, 1 ≤ τ → τ < M₀ →
       ∀ {c_IR : ℝ}, 0 < c_IR → V3_k * C_uv_k + c_IR ≤ β ^ 2 * C_IR τ →
         c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) ∧
         Real.exp (-(Real.log ((V3_k * C_var0) / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
           C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
         C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
         ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M₀ →
           (Real.exp (-(Real.log ((V3_k * C_var0) / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
             C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))) := by
  intro Lk wk C_var0 C_uv_k V3_k
  have hβ_pos : 0 < β := by linarith
  rcases rgScaleLattice_even_of_pos_m45 hk hM2 with ⟨Mk_half, _, heven_Lk, hMkh2⟩
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · -- 1. `zeroSliceSpatialPlaquette x`:
    have hvar0 :
        sliceConnectedCorrelator N Lk β (zeroSliceSpatialPlaquette x) 0 ≤ C_var0 / β ^ 2 := by
      rw [sliceConnectedCorrelator_zero_eq_wilsonVariance_m45]
      let s1 : Finset Unit := {()}
      have hs1_ne : s1.Nonempty := ⟨(), Finset.mem_singleton_self ()⟩
      have hfn :
          (zeroSliceSpatialPlaquette (N := N) x) =
            fun U : GaugeConfig N Lk =>
              (∑ _u ∈ s1, (plaquetteHolonomy U (zeroSlicePlaquette12 x)).1.trace.re / (N : ℝ)) /
                (s1.card : ℝ) := by
        funext U; unfold zeroSliceSpatialPlaquette; dsimp only [s1]; simp
      rw [hfn]
      exact plaquetteAverage_wilsonVariance_le_inv_beta_sq_m45
        hN heven_Lk hMkh2 hβ1 hlogLs s1 hs1_ne (fun _ => zeroSlicePlaquette12 x)
    have huv : iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β)
        (zeroSliceSpatialPlaquette x) ≤ C_uv_k / β ^ 2 :=
      (pythagoras_upper_from_prolongDiff_m45 k β
        (continuous_zeroSliceSpatialPlaquette x) (zeroSliceSpatialPlaquette_gaugeTransform x)
        (singlePlaquette_prolongRGScale_diff_sq_expect_le_m45 hN k heven_Lk hMkh2 hβ1 hlogLs
          (zeroSlicePlaquette12 x))).2.1
    have hbr := macroscopicLag_stepRatio_of_rescaled_coarse_correlator_floor_m45
      k heven_M0 hM₀ hβ_pos
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
      (zeroSliceSpatialPlaquette_gaugeTransform x)
      (continuous_zeroSliceSpatialPlaquette x)
      hvar0 huv
    exact ⟨hvar0, hbr.1, fun {_τ} hτ1 hτ_lt {_c} hc hfl =>
      let ⟨h1, _, _, h4, h5, h6⟩ := hbr.2 hτ1 hτ_lt hc hfl
      ⟨h1, h4, h5, h6⟩⟩
  · -- 2. `zeroSliceCubicScalarPlaquette x`:
    have hvar0 :
        sliceConnectedCorrelator N Lk β (zeroSliceCubicScalarPlaquette x) 0 ≤ C_var0 / β ^ 2 := by
      rw [sliceConnectedCorrelator_zero_eq_wilsonVariance_m45]
      let s3 : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 } := Finset.univ
      have hs3_ne : s3.Nonempty := ⟨⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩, Finset.mem_univ _⟩
      have hcard3 : (s3.card : ℝ) = 3 := by
        have hc : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
        dsimp only [s3]; rw [Finset.card_univ, hc]; norm_num
      have hfn :
          (zeroSliceCubicScalarPlaquette (N := N) x) =
            fun U : GaugeConfig N Lk =>
              (∑ q ∈ s3,
                (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re / (N : ℝ)) /
                (s3.card : ℝ) := by
        funext U; unfold zeroSliceCubicScalarPlaquette; dsimp only [s3]
        rw [hcard3, ← Finset.sum_div]; ring
      rw [hfn]
      exact plaquetteAverage_wilsonVariance_le_inv_beta_sq_m45
        hN heven_Lk hMkh2 hβ1 hlogLs s3 hs3_ne (zeroSliceSpatialPlanePlaquette x)
    have huv : iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β)
        (zeroSliceCubicScalarPlaquette x) ≤ C_uv_k / β ^ 2 :=
      (pythagoras_upper_from_prolongDiff_m45 k β
        (continuous_zeroSliceCubicScalarPlaquette x)
        (zeroSliceCubicScalarPlaquette_gaugeTransform x)
        (zeroSliceCubic_prolongRGScale_diff_sq_expect_le_m45 hN k heven_Lk hMkh2 hβ1 hlogLs x)).2.1
    have hbr := macroscopicLag_stepRatio_of_rescaled_coarse_correlator_floor_m45
      k heven_M0 hM₀ hβ_pos
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette x)
      (zeroSliceCubicScalarPlaquette_gaugeTransform x)
      (continuous_zeroSliceCubicScalarPlaquette x)
      hvar0 huv
    exact ⟨hvar0, hbr.1, fun {_τ} hτ1 hτ_lt {_c} hc hfl =>
      let ⟨h1, _, _, h4, h5, h6⟩ := hbr.2 hτ1 hτ_lt hc hfl
      ⟨h1, h4, h5, h6⟩⟩
  · -- 3. `zeroSliceOctahedralScalarPlaquette x`:
    have hvar0 :
        sliceConnectedCorrelator N Lk β (zeroSliceOctahedralScalarPlaquette x) 0 ≤
          C_var0 / β ^ 2 := by
      rw [sliceConnectedCorrelator_zero_eq_wilsonVariance_m45]
      let s12 : Finset CloverIdx := Finset.univ
      have hs12_ne : s12.Nonempty :=
        ⟨(⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩, false, false), Finset.mem_univ _⟩
      have hcard12 : (s12.card : ℝ) = 12 := by
        dsimp only [s12]; rw [Finset.card_univ, card_cloverIdx]; norm_num
      have hfn :
          (zeroSliceOctahedralScalarPlaquette (N := N) x) =
            fun U : GaugeConfig N Lk =>
              (∑ c ∈ s12,
                (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re / (N : ℝ)) /
                (s12.card : ℝ) := by
        funext U; unfold zeroSliceOctahedralScalarPlaquette; dsimp only [s12]
        rw [hcard12, ← Finset.sum_div]; ring
      rw [hfn]
      exact plaquetteAverage_wilsonVariance_le_inv_beta_sq_m45
        hN heven_Lk hMkh2 hβ1 hlogLs s12 hs12_ne (zeroSliceCloverPlaquette x)
    have huv : iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β)
        (zeroSliceOctahedralScalarPlaquette x) ≤ C_uv_k / β ^ 2 :=
      (pythagoras_upper_from_prolongDiff_m45 k β
        (continuous_zeroSliceOctahedralScalarPlaquette x)
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform x)
        (zeroSliceOctahedral_prolongRGScale_diff_sq_expect_le_m45
          hN k heven_Lk hMkh2 hβ1 hlogLs x)).2.1
    have hbr := macroscopicLag_stepRatio_of_rescaled_coarse_correlator_floor_m45
      k heven_M0 hM₀ hβ_pos
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x)
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform x)
      (continuous_zeroSliceOctahedralScalarPlaquette x)
      hvar0 huv
    exact ⟨hvar0, hbr.1, fun {_τ} hτ1 hτ_lt {_c} hc hfl =>
      let ⟨h1, _, _, h4, h5, h6⟩ := hbr.2 hτ1 hτ_lt hc hfl
      ⟨h1, h4, h5, h6⟩⟩
  · -- 4. `sliceZeroMomentumOctahedralClover 0`:
    have hvar0 :
        sliceConnectedCorrelator N Lk β
          (sliceZeroMomentumOctahedralClover (0 : ZMod (Lk 0))) 0 ≤
          (V3_k * C_var0) / β ^ 2 := by
      rw [sliceConnectedCorrelator_zero_eq_wilsonVariance_m45]
      have hv := zeroMomentumClover_wilsonVariance_le_inv_beta_sq_m45
        (N := N) hN heven_Lk hMkh2 hβ1 hlogLs
      have hvol : ((Lk 1 * Lk 2 * Lk 3 : ℕ) : ℝ) = V3_k :=
        rgScaleLattice_spatial_vol_m45 k M
      rw [hvol] at hv
      exact hv
    have huv : iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β)
        (sliceZeroMomentumOctahedralClover (0 : ZMod (Lk 0))) ≤
        (V3_k * C_uv_k) / β ^ 2 := by
      have hu := (pythagoras_upper_from_prolongDiff_m45 k β
        continuous_sliceZeroMomentum0_m45 sliceZeroMomentum0_gaugeTransform_m45
        (zeroMomentumClover_prolongRGScale_diff_sq_expect_le_m45
          hN k heven_Lk hMkh2 hβ1 hlogLs)).2.1
      have hrew : V3_k * (C_uv_k / β ^ 2) = (V3_k * C_uv_k) / β ^ 2 := by ring
      rwa [hrew] at hu
    have hbr := macroscopicLag_stepRatio_of_rescaled_coarse_correlator_floor_m45
      k heven_M0 hM₀ hβ_pos
      isZeroSliceSpatialObservable_sliceZeroMomentum0_m45
      sliceZeroMomentum0_gaugeTransform_m45
      continuous_sliceZeroMomentum0_m45
      hvar0 huv
    exact ⟨hvar0, hbr.1, fun {_τ} hτ1 hτ_lt {_c} hc hfl =>
      let ⟨h1, _, _, h4, h5, h6⟩ := hbr.2 hτ1 hτ_lt hc hfl
      ⟨h1, h4, h5, h6⟩⟩

/-- **Flagship Theorem 3 (Macroscopic `2^k`-Rung `blockFoldedTransfer` 3D Spatial Collar UV–IR
Variance-Loss Decomposition and `β²`-Cancelled Coarse-to-Fine Macroscopic-Lag `2^k · τ`
Single-Step Effective-Mass Bridge)**:
1. **Quarter-Torus (`M 0 = 4`, `1 ≤ k`, `rgScaleLattice k M 0 = 4 · 2^k`) Macroscopic `2^k`-Rung
   `blockFoldedTransfer` 3D Collar Variance-Loss Decomposition & Perimeter-Growing Collar
   Fluctuation**:
   - For every `1 ≤ k`, coarse torus `M` with `M 0 = 4`, coupling `β : ℝ`, and gauge-invariant
     continuous zero-slice spatial observable `F : GaugeConfig N (rgScaleLattice k M) → ℝ`, the
     `2^k`-rung macroscopic slab transfer `T r := blockFoldedTransfer (2 · 2^k) 0 β r F` decomposes
     into coarse IR and fine UV parts:
     `Var_β(T (2^k)) = C^{w_k}_{E_k}(2) + C_{F_UV}(2^k · 2)`,
     `∑_{r < 2^k} ⟨(T r - T (r + 1))²⟩_β = (Var_{w_k}(E_k) - C^{w_k}_{E_k}(2)) + (iteratedExpectedUVVarianceSum k w0 F - C_{F_UV}(2^k · 2))`,
     with `0 ≤ iteratedExpectedUVVarianceSum k w0 F - C_{F_UV}(2^k · 2) ≤ 2 · iteratedExpectedUVVarianceSum k w0 F`;
   - In particular, for `F_P = zeroSliceSpatialPlaquette y ∘ pureRGDecimate k` (`y 0 = 0`, `2 ≤ N`,
     `M α = 2 · M_half α`, `2 ≤ M_half α`, `M 0 = 4`, `constructiveMultiscaleThreshold N k ≤ β`,
     `ln β ≤ L_k i`), the UV remainder vanishes identically and cumulative `2^k`-rung 3D collar
     variance loss satisfies the perimeter-growing two-sided `β⁻²` sandwich
     `((2^k + (2^k - 1)) : ℝ) · ((N² - 1) / (2304 N² β²)) ≤ ∑_{r < 2^k} ⟨(T_P r - T_P (r + 1))²⟩_β ≤ (72 · 256^k exp(c_1(N)/6)) / β²`.
2. **`β²`-Cancelled Coarse-to-Fine Macroscopic-Lag (`2^k · τ`) Single-Step & Multi-Step
   Effective-Mass Bridge (General Observable & All Four Canonical `0⁺⁺` Glueball Channels)**:
   - For any gauge-invariant continuous zero-slice spatial observable `F` on `rgScaleLattice k M`
     (`M 0 = 2 · M₀`, `2 ≤ M₀`, `0 < β`) with `C_F(0) ≤ C_var_ub / β²` and
     `iteratedExpectedUVVarianceSum k (boltzmannWeight β) F ≤ C_uv_ub / β²`, rescaled fine and
     coarse correlators satisfy `|β² C_F(2^k τ) - β² C^{w_k}_{E_k}(τ)| ≤ C_uv_ub` for all `τ : ℕ`,
     and whenever `C_uv_ub + c_IR ≤ β² C^{w_k}_{E_k}(τ)` (`1 ≤ τ < M₀`, `0 < c_IR`), exact `β²`
     cancellation yields the **`β`-independent** macroscopic-lag single-step & `s`-step bounds
     `exp(-ln(C_var_ub / c_IR) / (2^k τ)) ≤ C_F(2^k τ + 1) / C_F(2^k τ) ≤ 1` and
     `exp(-ln(C_var_ub / c_IR) / (2^k τ))^s ≤ C_F(2^k τ + s) / C_F(2^k τ)` (`2^k τ + s ≤ 2^k M₀`);
   - Instantiates unconditionally (`2 ≤ N`, `1 ≤ k`, `M 0 = 2 · M₀`, `2 ≤ M α`, `2 ≤ M₀`, `1 ≤ β`,
     `ln β ≤ L_k i`) with `C_var0 = 72 exp(c_1(N)/6)` and `C_uv_k = 72 (1 + 256^k) exp(c_1(N)/6)`
     for `zeroSliceSpatialPlaquette x`, `zeroSliceCubicScalarPlaquette x`, and
     `zeroSliceOctahedralScalarPlaquette x` (4D-volume-uniform!), and with `(V3_k · C_var0, V3_k · C_uv_k)`
     (`V3_k = 8^k M_1 M_2 M_3`) for the momentum-zero `0⁺⁺` glueball channel
     `sliceZeroMomentumOctahedralClover 0`. -/
theorem multiscaleSlabCollarVariance_decomposition_and_macroscopicLag_stepRatio_bridge
    {N : ℕ} :
    ((∀ {k : ℕ}, 1 ≤ k →
        ∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)], M 0 = 4 →
        ∀ (β : ℝ) {F : GaugeConfig N (rgScaleLattice k M) → ℝ},
          IsZeroSliceSpatialObservable F →
          (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N)
            (U : GaugeConfig N (rgScaleLattice k M)), F (gaugeTransform Γ U) = F U) →
          Continuous F →
          let Lk := rgScaleLattice k M
          let w0 := boltzmannWeight (N := N) (L := Lk) β
          let wk := iteratedPushWeight k w0
          let Ek := iteratedCondExpectation k w0 F
          let F_UV : GaugeConfig N Lk → ℝ := fun U => F U - Ek (pureRGDecimate k U)
          let T : ℕ → GaugeConfig N Lk → ℝ := fun r => blockFoldedTransfer (2 * (2 ^ k)) 0 β r F
          wilsonVariance N Lk β (T (2 ^ k)) =
            weightedConnectedCorrelator wk Ek 2 +
              sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) ∧
          (∑ r ∈ Finset.range (2 ^ k),
            wilsonExpectation N Lk β (fun U => (T r U - T (r + 1) U) ^ 2)) =
            (weightedVariance wk Ek - weightedConnectedCorrelator wk Ek 2) +
              (iteratedExpectedUVVarianceSum k w0 F -
                sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2)) ∧
          0 ≤ iteratedExpectedUVVarianceSum k w0 F -
            sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) ∧
          iteratedExpectedUVVarianceSum k w0 F -
            sliceConnectedCorrelator N Lk β F_UV (2 ^ k * 2) ≤
            2 * iteratedExpectedUVVarianceSum k w0 F ∧
          weightedVariance wk Ek - weightedConnectedCorrelator wk Ek 2 ≤
            (∑ r ∈ Finset.range (2 ^ k),
              wilsonExpectation N Lk β (fun U => (T r U - T (r + 1) U) ^ 2)) ∧
          (∑ r ∈ Finset.range (2 ^ k),
            wilsonExpectation N Lk β (fun U => (T r U - T (r + 1) U) ^ 2)) ≤
            (weightedVariance wk Ek - weightedConnectedCorrelator wk Ek 2) +
              2 * iteratedExpectedUVVarianceSum k w0 F) ∧
      (2 ≤ N → ∀ {k : ℕ}, 1 ≤ k →
        ∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, M α = 2 * M_half α) →
          (∀ α : Fin 4, 2 ≤ M_half α) →
          M 0 = 4 →
          ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
          ∀ {y : Site4D M}, y 0 = 0 →
            let Lk := rgScaleLattice k M
            let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
            let P_y := zeroSliceSpatialPlaquette (N := N) y
            let F_P : GaugeConfig N Lk → ℝ := P_y ∘ pureRGDecimate k
            let T_P : ℕ → GaugeConfig N Lk → ℝ :=
              fun r => blockFoldedTransfer (2 * (2 ^ k)) 0 β r F_P
            (∑ r ∈ Finset.range (2 ^ k),
              wilsonExpectation N Lk β (fun U => (T_P r U - T_P (r + 1) U) ^ 2)) =
              weightedConnectedCorrelator wk P_y 0 - weightedConnectedCorrelator wk P_y 2 ∧
            ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
                (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) ≤
              (∑ r ∈ Finset.range (2 ^ k),
                wilsonExpectation N Lk β (fun U => (T_P r U - T_P (r + 1) U) ^ 2)) ∧
            (∑ r ∈ Finset.range (2 ^ k),
              wilsonExpectation N Lk β (fun U => (T_P r U - T_P (r + 1) U) ^ 2)) ≤
              (72 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2)) ∧
    ((∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
        M 0 = 2 * M₀ → 2 ≤ M₀ →
        ∀ {β : ℝ}, 0 < β →
        ∀ {F : GaugeConfig N (rgScaleLattice k M) → ℝ},
          IsZeroSliceSpatialObservable F →
          (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N)
            (U : GaugeConfig N (rgScaleLattice k M)), F (gaugeTransform Γ U) = F U) →
          Continuous F →
          ∀ {C_var_ub C_uv_ub : ℝ},
            sliceConnectedCorrelator N (rgScaleLattice k M) β F 0 ≤ C_var_ub / β ^ 2 →
            iteratedExpectedUVVarianceSum k
              (boltzmannWeight (N := N) (L := rgScaleLattice k M) β) F ≤ C_uv_ub / β ^ 2 →
            let Lk := rgScaleLattice k M
            let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
            let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
            let C_F := sliceConnectedCorrelator N Lk β F
            let C_IR := weightedConnectedCorrelator wk Ek
            (∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ C_uv_ub) ∧
            (∀ {τ : ℕ}, 1 ≤ τ → τ < M₀ →
              ∀ {c_IR : ℝ}, 0 < c_IR → C_uv_ub + c_IR ≤ β ^ 2 * C_IR τ →
                c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) ∧
                0 < C_F (2 ^ k * τ) ∧
                0 < C_F (2 ^ k * τ + 1) ∧
                Real.exp (-(Real.log (C_var_ub / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
                  C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
                C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
                ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M₀ →
                  (Real.exp (-(Real.log (C_var_ub / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
                    C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))) ∧
      (2 ≤ N → ∀ {k : ℕ}, 1 ≤ k →
        ∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
          M 0 = 2 * M₀ → (∀ α : Fin 4, 2 ≤ M α) → 2 ≤ M₀ →
          ∀ {β : ℝ}, 1 ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
            let Lk := rgScaleLattice k M
            let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
            let C_var0 : ℝ := 72 * Real.exp (stage1CancelRate N / 6)
            let C_uv_k : ℝ := 72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)
            let V3_k : ℝ := ((8 : ℝ) ^ k) * ((M 1 * M 2 * M 3 : ℕ) : ℝ)
            (∀ (x : Site4D Lk),
              let F := zeroSliceSpatialPlaquette (N := N) x
              let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
              let C_F := sliceConnectedCorrelator N Lk β F
              let C_IR := weightedConnectedCorrelator wk Ek
              C_F 0 ≤ C_var0 / β ^ 2 ∧
              (∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ C_uv_k) ∧
              (∀ {τ : ℕ}, 1 ≤ τ → τ < M₀ →
                ∀ {c_IR : ℝ}, 0 < c_IR → C_uv_k + c_IR ≤ β ^ 2 * C_IR τ →
                  c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) ∧
                  Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
                    C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
                  C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
                  ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M₀ →
                    (Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
                      C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))) ∧
            (∀ (x : Site4D Lk),
              let F := zeroSliceCubicScalarPlaquette (N := N) x
              let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
              let C_F := sliceConnectedCorrelator N Lk β F
              let C_IR := weightedConnectedCorrelator wk Ek
              C_F 0 ≤ C_var0 / β ^ 2 ∧
              (∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ C_uv_k) ∧
              (∀ {τ : ℕ}, 1 ≤ τ → τ < M₀ →
                ∀ {c_IR : ℝ}, 0 < c_IR → C_uv_k + c_IR ≤ β ^ 2 * C_IR τ →
                  c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) ∧
                  Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
                    C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
                  C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
                  ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M₀ →
                    (Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
                      C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))) ∧
            (∀ (x : Site4D Lk),
              let F := zeroSliceOctahedralScalarPlaquette (N := N) x
              let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
              let C_F := sliceConnectedCorrelator N Lk β F
              let C_IR := weightedConnectedCorrelator wk Ek
              C_F 0 ≤ C_var0 / β ^ 2 ∧
              (∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ C_uv_k) ∧
              (∀ {τ : ℕ}, 1 ≤ τ → τ < M₀ →
                ∀ {c_IR : ℝ}, 0 < c_IR → C_uv_k + c_IR ≤ β ^ 2 * C_IR τ →
                  c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) ∧
                  Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
                    C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
                  C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
                  ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M₀ →
                    (Real.exp (-(Real.log (C_var0 / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
                      C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))) ∧
            (let F := sliceZeroMomentumOctahedralClover (N := N) (L := Lk) (0 : ZMod (Lk 0))
             let Ek := iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F
             let C_F := sliceConnectedCorrelator N Lk β F
             let C_IR := weightedConnectedCorrelator wk Ek
             C_F 0 ≤ (V3_k * C_var0) / β ^ 2 ∧
             (∀ τ : ℕ, |β ^ 2 * C_F (2 ^ k * τ) - β ^ 2 * C_IR τ| ≤ V3_k * C_uv_k) ∧
             (∀ {τ : ℕ}, 1 ≤ τ → τ < M₀ →
               ∀ {c_IR : ℝ}, 0 < c_IR → V3_k * C_uv_k + c_IR ≤ β ^ 2 * C_IR τ →
                 c_IR / β ^ 2 ≤ C_F (2 ^ k * τ) ∧
                 Real.exp (-(Real.log ((V3_k * C_var0) / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
                   C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
                 C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
                 ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M₀ →
                   (Real.exp
                     (-(Real.log ((V3_k * C_var0) / c_IR)) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
                     C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))))) :=
  ⟨⟨fun {_k} hk {_M} _ hM0 β {_F} hFzs hFg hFc =>
      quarterTorus_multiscaleSlabCollarVariance_decomposition_m45 hk hM0 β hFzs hFg hFc,
    fun hN {_k} hk {_M _Mh} _ hev hMh2 hM0 {_β} hβ hlog {_y} hy0 =>
      quarterTorus_pureRGDecimate_spatialPlaquette_collarVariance_bounds_m45
        hN hk hev hMh2 hM0 hβ hlog hy0⟩,
   ⟨fun k {_M} _ {_M₀} hev hM₀ {_β} hβ {_F} hFzs hFg hFc {_Cv _Cu} hvar huv =>
      macroscopicLag_stepRatio_of_rescaled_coarse_correlator_floor_m45
        k hev hM₀ hβ hFzs hFg hFc hvar huv,
    fun hN {_k} hk {_M} _ {_M₀} hev hM2 hM₀ {_β} hβ1 hlog =>
      canonicalGlueballs_macroscopicLag_stepRatio_m45 hN hk hev hM2 hM₀ hβ1 hlog⟩⟩

end TruthMines.YangMills4DMassGap
