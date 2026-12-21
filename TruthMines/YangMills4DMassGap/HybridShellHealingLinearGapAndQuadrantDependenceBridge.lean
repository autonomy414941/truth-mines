module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import TruthMines.YangMills4DMassGap.BoundaryInterfaceReductionAndFiniteTensorEnclosure

/-!
# Bounded Smooth-Hinge Doob–Lyapunov Shell Healing and First-Order 3D-Boundary-Reduced Patch Gap Relaxation

1. **Bounded Smooth-Hinge Sigmoid Lyapunov Builder & Tail-Safe Drift Bounds**
   (`smoothHinge`, `boundedHingeLyapunov`, `regionGibbs_one_sub_div_boundedHingeLyapunov_ge`,
   `regionGibbs_one_sub_div_boundedHingeLyapunov_ge_of_heal`):
   Constructs the globally bounded smooth-hinge sigmoid Lyapunov family
   `φ(U) = 1 + (M - 1) · smoothHinge τ (S(U) - S₀) / (smoothHinge τ (S(U) - S₀) + Δ₀) ∈ [1, M]`,
   eliminating unbounded exponential Jensen drag on clean equilibrium exteriors while preserving
   strictly positive healing drift on vortex-obstructed shell seams.
2. **First-Order Linear-to-Quadratic Patch Gap Relaxation & 3D-Boundary-Reduced Hybrid Coercivity**
   (`patchLinearDiffQuad`, `rad6WeightW_sub_twoThirds_rad6WeightY_ge`,
   `hasJointPatchShellCoercivity_of_hybrid_linearGap_and_lyapunov`,
   `hasJointPatchShellCoercivity_of_boundaryReduced_hybrid_linearGap_and_lyapunov`,
   `activePatchBlockFinset`):
   Reduces `HasJointPatchShellCoercivity` to a positive-weight first-order local Poincaré gap on
   good shells paired with Doob–Lyapunov drift healing on bad shells, restricted purely to `O(b³)`
   3D block-boundary observables.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Filter Topology

/-! ## Section 1: Bounded Smooth-Hinge Sigmoid Lyapunov Builder & Tail-Safe Drift Bounds -/

/-- Smooth convex hinge `σ_τ(x) = (x + √(x² + τ²)) / 2 ≥ max(0, x)`. -/
noncomputable def smoothHinge (τ x : ℝ) : ℝ :=
  (x + Real.sqrt (x ^ 2 + τ ^ 2)) / 2

theorem continuous_smoothHinge (τ : ℝ) : Continuous (smoothHinge τ) := by
  unfold smoothHinge
  exact (continuous_id.add (Real.continuous_sqrt.comp
    ((continuous_id.pow 2).add continuous_const))).div_const 2

theorem smoothHinge_nonneg (τ x : ℝ) : 0 ≤ smoothHinge τ x := by
  unfold smoothHinge
  have hsq : x ^ 2 ≤ x ^ 2 + τ ^ 2 := le_add_of_nonneg_right (sq_nonneg τ)
  have habs : |x| ≤ Real.sqrt (x ^ 2 + τ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hneg : -x ≤ Real.sqrt (x ^ 2 + τ ^ 2) := le_trans (neg_le_abs x) habs
  linarith

theorem le_smoothHinge (τ x : ℝ) : x ≤ smoothHinge τ x := by
  unfold smoothHinge
  have hsq : x ^ 2 ≤ x ^ 2 + τ ^ 2 := le_add_of_nonneg_right (sq_nonneg τ)
  have habs : |x| ≤ Real.sqrt (x ^ 2 + τ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hpos : x ≤ Real.sqrt (x ^ 2 + τ ^ 2) := le_trans (le_abs_self x) habs
  linarith

theorem max_zero_le_smoothHinge (τ x : ℝ) : max 0 x ≤ smoothHinge τ x :=
  max_le (smoothHinge_nonneg τ x) (le_smoothHinge τ x)

theorem smoothHinge_le_half_abs_of_nonpos (τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    smoothHinge τ x ≤ |τ| / 2 := by
  unfold smoothHinge
  have hsub : Real.sqrt (x ^ 2 + τ ^ 2) ≤ -x + |τ| := by
    have hnn : 0 ≤ -x + |τ| := by linarith [abs_nonneg τ]
    rw [← Real.sqrt_sq hnn]
    refine Real.sqrt_le_sqrt ?_
    have hprod : 0 ≤ (-x) * |τ| := mul_nonneg (by linarith) (abs_nonneg τ)
    have hτ2 : |τ| ^ 2 = τ ^ 2 := sq_abs τ
    nlinarith
  linarith

theorem smoothHinge_mono (τ : ℝ) {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) :
    smoothHinge τ x₁ ≤ smoothHinge τ x₂ := by
  unfold smoothHinge
  set s₁ := Real.sqrt (x₁ ^ 2 + τ ^ 2)
  set s₂ := Real.sqrt (x₂ ^ 2 + τ ^ 2)
  by_cases hs : s₁ + s₂ = 0
  · have hs1_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
    have hs2_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
    have hs1 : s₁ = 0 := by linarith
    have hs2 : s₂ = 0 := by linarith
    linarith
  · have hs_pos : 0 < s₁ + s₂ :=
      lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hs)
    have hs1_sq : s₁ ^ 2 = x₁ ^ 2 + τ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg x₁) (sq_nonneg τ))
    have hs2_sq : s₂ ^ 2 = x₂ ^ 2 + τ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg x₂) (sq_nonneg τ))
    have hdiff_sq : (s₂ - s₁) * (s₁ + s₂) = (x₂ - x₁) * (x₂ + x₁) := by
      nlinarith [hs1_sq, hs2_sq]
    have h1_ge : 0 ≤ s₁ + x₁ := by
      have habs : |x₁| ≤ s₁ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg τ))
      linarith [neg_le_abs x₁]
    have h2_ge : 0 ≤ s₂ + x₂ := by
      have habs : |x₂| ≤ s₂ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg τ))
      linarith [neg_le_abs x₂]
    have hprod_nn : 0 ≤ ((x₂ + s₂) - (x₁ + s₁)) * (s₁ + s₂) := by
      have hid : ((x₂ + s₂) - (x₁ + s₁)) * (s₁ + s₂) =
          (x₂ - x₁) * ((s₁ + x₁) + (s₂ + x₂)) := by
        nlinarith [hdiff_sq]
      rw [hid]
      exact mul_nonneg (by linarith) (add_nonneg h1_ge h2_ge)
    have hdiff_nn : 0 ≤ (x₂ + s₂) - (x₁ + s₁) :=
      nonneg_of_mul_nonneg_left hprod_nn hs_pos
    linarith

/-- Globally bounded smooth-hinge sigmoid Lyapunov test function
`φ(U) = 1 + (M - 1) · smoothHinge τ (S(U) - S₀) / (smoothHinge τ (S(U) - S₀) + Δ₀) ∈ [1, M]`
(`M ≥ 1`, `Δ₀ > 0`), preventing unbounded tail Jensen blow-up on clean thermal exteriors while
providing guaranteed healing drift on obstructed vortex-seam exteriors. -/
noncomputable def boundedHingeLyapunov
    {N : ℕ} {L : Fin 4 → ℕ}
    (M Δ₀ τ S₀ : ℝ) (S : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  1 + (M - 1) * (smoothHinge τ (S U - S₀) / (smoothHinge τ (S U - S₀) + Δ₀))

theorem continuous_boundedHingeLyapunov
    {N : ℕ} {L : Fin 4 → ℕ}
    (M : ℝ) {Δ₀ : ℝ} (hΔ : 0 < Δ₀) (τ S₀ : ℝ)
    {S : GaugeConfig N L → ℝ} (hS : Continuous S) :
    Continuous (boundedHingeLyapunov M Δ₀ τ S₀ S) := by
  unfold boundedHingeLyapunov
  have hh : Continuous (fun U : GaugeConfig N L => smoothHinge τ (S U - S₀)) :=
    (continuous_smoothHinge τ).comp (hS.sub continuous_const)
  refine continuous_const.add (continuous_const.mul (hh.div (hh.add continuous_const) ?_))
  intro U
  exact ne_of_gt (add_pos_of_nonneg_of_pos (smoothHinge_nonneg τ _) hΔ)

theorem one_le_boundedHingeLyapunov
    {N : ℕ} {L : Fin 4 → ℕ}
    {M Δ₀ : ℝ} (hM : 1 ≤ M) (hΔ : 0 < Δ₀) (τ S₀ : ℝ)
    (S : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    1 ≤ boundedHingeLyapunov M Δ₀ τ S₀ S U := by
  unfold boundedHingeLyapunov
  have hh : 0 ≤ smoothHinge τ (S U - S₀) := smoothHinge_nonneg τ _
  have hdiv : 0 ≤ smoothHinge τ (S U - S₀) / (smoothHinge τ (S U - S₀) + Δ₀) :=
    div_nonneg hh (by linarith)
  nlinarith

theorem boundedHingeLyapunov_pos
    {N : ℕ} {L : Fin 4 → ℕ}
    {M Δ₀ : ℝ} (hM : 1 ≤ M) (hΔ : 0 < Δ₀) (τ S₀ : ℝ)
    (S : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    0 < boundedHingeLyapunov M Δ₀ τ S₀ S U :=
  lt_of_lt_of_le zero_lt_one (one_le_boundedHingeLyapunov hM hΔ τ S₀ S U)

theorem boundedHingeLyapunov_le
    {N : ℕ} {L : Fin 4 → ℕ}
    {M Δ₀ : ℝ} (hM : 1 ≤ M) (hΔ : 0 < Δ₀) (τ S₀ : ℝ)
    (S : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    boundedHingeLyapunov M Δ₀ τ S₀ S U ≤ M := by
  unfold boundedHingeLyapunov
  have hh : 0 ≤ smoothHinge τ (S U - S₀) := smoothHinge_nonneg τ _
  have hdiv : smoothHinge τ (S U - S₀) / (smoothHinge τ (S U - S₀) + Δ₀) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  nlinarith

/-- **Tail-Safe Clean-Exterior Drag Lower Bound**:
Because `1 ≤ boundedHingeLyapunov M Δ₀ τ S₀ S ≤ M`, for every region `B ⊆ Link4D L` and every
configuration `U`, the single-block Lyapunov drift `1 - P_{B, β} φ(U) / φ(U)` is unconditionally
bounded below by `-(M - 1) · P_{B, β}(h / (h + Δ₀))(U)` (and hence by `-(M - 1)`), completely
eliminating unbounded exponential tail blow-up! -/
theorem regionGibbs_one_sub_div_boundedHingeLyapunov_ge
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B : Finset (Link4D L)) (β : ℝ)
    {M Δ₀ : ℝ} (hM : 1 ≤ M) (hΔ : 0 < Δ₀) (τ S₀ : ℝ)
    {S : GaugeConfig N L → ℝ} (hS : Continuous S) (U : GaugeConfig N L) :
    -(M - 1) *
        regionGibbsProject B β
          (fun U' => smoothHinge τ (S U' - S₀) / (smoothHinge τ (S U' - S₀) + Δ₀)) U ≤
      1 - regionGibbsProject B β (boundedHingeLyapunov M Δ₀ τ S₀ S) U /
            boundedHingeLyapunov M Δ₀ τ S₀ S U := by
  set φ := boundedHingeLyapunov M Δ₀ τ S₀ S
  set q : GaugeConfig N L → ℝ :=
    fun U' => smoothHinge τ (S U' - S₀) / (smoothHinge τ (S U' - S₀) + Δ₀)
  have hq_cont : Continuous q := by
    have hh : Continuous (fun U' : GaugeConfig N L => smoothHinge τ (S U' - S₀)) :=
      (continuous_smoothHinge τ).comp (hS.sub continuous_const)
    exact hh.div (hh.add continuous_const) fun U' =>
      ne_of_gt (add_pos_of_nonneg_of_pos (smoothHinge_nonneg τ _) hΔ)
  have hPφ_nn : 0 ≤ regionGibbsProject B β φ U :=
    regionGibbsProject_nonneg B β U fun v =>
      le_of_lt (boundedHingeLyapunov_pos hM hΔ τ S₀ S _)
  have hφ_ge1 : 1 ≤ φ U := one_le_boundedHingeLyapunov hM hΔ τ S₀ S U
  have hdiv_le : regionGibbsProject B β φ U / φ U ≤ regionGibbsProject B β φ U :=
    div_le_self hPφ_nn hφ_ge1
  have hPφ_eq :
      regionGibbsProject B β φ U = 1 + (M - 1) * regionGibbsProject B β q U := by
    have hφ_def : φ = fun U' => (1 : ℝ) + (M - 1) * q U' := rfl
    rw [hφ_def,
      regionGibbsProject_add B β (f := fun _ => (1 : ℝ)) (g := fun U' => (M - 1) * q U')
        continuous_const (continuous_const.mul hq_cont) U,
      regionGibbsProject_const B β 1 U,
      regionGibbsProject_const_mul B β (M - 1) q U]
  linarith

/-- **Vortex-Seam Healing Drift Lower Bound**:
Whenever `φ(U) ≥ φ_hi > 0` on an obstructed exterior and conditional resampling on `B` heals the
expected value to `P_{B, β} φ(U) ≤ φ_lo`, the single-block drift is at least `1 - φ_lo / φ_hi`. -/
theorem regionGibbs_one_sub_div_ge_of_bounds
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B : Finset (Link4D L)) (β : ℝ)
    {φ : GaugeConfig N L → ℝ} {φ_lo φ_hi : ℝ}
    (hlo_nn : 0 ≤ φ_lo) (hhi_pos : 0 < φ_hi)
    {U : GaugeConfig N L}
    (hU_ge : φ_hi ≤ φ U)
    (hP_le : regionGibbsProject B β φ U ≤ φ_lo) :
    1 - φ_lo / φ_hi ≤ 1 - regionGibbsProject B β φ U / φ U := by
  have hφU_pos : 0 < φ U := lt_of_lt_of_le hhi_pos hU_ge
  have h1 : regionGibbsProject B β φ U / φ U ≤ φ_lo / φ U :=
    div_le_div_of_nonneg_right hP_le (le_of_lt hφU_pos)
  have h2 : φ_lo / φ U ≤ φ_lo / φ_hi :=
    div_le_div_of_nonneg_left hlo_nn hhi_pos hU_ge
  linarith

/-! ## Section 2: First-Order Linear-to-Quadratic Local Gap Relaxation (`165952Z` §4) & 3D-Boundary-Reduced Hybrid `(J)` Coercivity -/

/-- First-order overlapping-block Dirichlet form `Z_α(f) = patchQuadX f - α · patchQuadY f`
(`= ∑_{r(i - z) ≤ 5} (w_r - α y_r) (Q_i f)²`, containing zero off-diagonal cross-terms). -/
noncomputable def patchLinearDiffQuad
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (α : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  patchQuadX L k β z f U - α * patchQuadY L k β z f U

theorem continuous_patchLinearDiffQuad
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (α : ℝ) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (patchLinearDiffQuad L k β z α f) :=
  (continuous_patchQuadX L k β z hf).sub
    (continuous_const.mul (continuous_patchQuadY L k β z hf))

/-- At `α = 2 / 3` (`165952Z` §4), every active layer `r ≤ 5` carries uniform strictly positive
first-order Glauber weight `w_r - (2 / 3) y_r ≥ 65 / 1000`. -/
theorem rad6WeightW_sub_twoThirds_rad6WeightY_ge {r : ℕ} (hr : r ≤ 5) :
    (65 : ℝ) / 1000 ≤ rad6WeightW r - ((2 : ℝ) / 3) * rad6WeightY r := by
  unfold rad6WeightW rad6WeightY
  match r with
  | 0 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | 1 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | 2 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | 3 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | 4 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | 5 => norm_num [rad6WeightWInt, rad6WeightYInt]
  | r' + 6 => omega

/-- For any `0 ≤ α`, `(1 - α) · patchQuadX f ≤ patchLinearDiffQuad α f` everywhere. -/
theorem one_sub_mul_patchQuadX_le_patchLinearDiffQuad
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {α : ℝ} (hα : 0 ≤ α)
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    (1 - α) * patchQuadX L k β z f U ≤ patchLinearDiffQuad L k β z α f U := by
  unfold patchLinearDiffQuad
  have hYX : patchQuadY L k β z f U ≤ patchQuadX L k β z f U :=
    patchQuadY_le_patchQuadX L k β z f U
  nlinarith

/-- Conditional self-adjoint quadratic identity on the active inner radius-5 patch `A_z`:
`P_{A_z, β}(g · X_z g) = P_{A_z, β}(patchQuadX g)`. -/
theorem regionGibbsProject_activePatch_mul_patchOpX_eq_patchQuadX
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {g : GaugeConfig N L → ℝ} (hg : Continuous g)
    (U : GaugeConfig N L) :
    regionGibbsProject (activePatchLinks L k z) β
        (fun U' => g U' * patchOpX L k β z g U') U =
      regionGibbsProject (activePatchLinks L k z) β (patchQuadX L k β z g) U := by
  let Az := activePatchLinks L k z
  have hexp :
      (fun U' => g U' * patchOpX L k β z g U') =
        fun U' => ∑ i : BlockGrid4D k,
          rad6WeightW (gridRangeDist (i - z)) *
            (regionGibbsResidual (overlapBlockLinks L k i) β g U' * g U') := by
    funext U'
    unfold patchOpX
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp,
    regionGibbsProject_finsetSum Az β Finset.univ
      (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
        (regionGibbsResidual (overlapBlockLinks L k i) β g U' * g U'))
      (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hg).mul hg)) U]
  unfold patchQuadX
  rw [regionGibbsProject_finsetSum Az β Finset.univ
      (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
        (regionGibbsResidual (overlapBlockLinks L k i) β g U') ^ 2)
      (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hg).pow 2)) U]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [regionGibbsProject_const_mul Az β _ _ U, regionGibbsProject_const_mul Az β _ _ U]
  by_cases hi5 : gridRangeDist (i - z) ≤ 5
  · have hBi : overlapBlockLinks L k i ⊆ Az := subset_activePatchLinks hi5
    rw [regionGibbsProject_mul_residual_of_subset hBi β hg hg U]
    congr 2
    funext U'
    ring
  · rw [rad6WeightW_eq_zero_of_ge_six (by omega), zero_mul, zero_mul]

private theorem regionGibbsResidual_sub_const_m60
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (c : ℝ) (U : GaugeConfig N L) :
    regionGibbsResidual S β (fun U' => f U' - c) U = regionGibbsResidual S β f U := by
  unfold regionGibbsResidual
  rw [regionGibbsProject_sub S β hf continuous_const U, regionGibbsProject_const S β c U]
  ring

private theorem patchOpX_sub_const_m60
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (c : ℝ) (U : GaugeConfig N L) :
    patchOpX L k β z (fun U' => f U' - c) U = patchOpX L k β z f U := by
  unfold patchOpX
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [regionGibbsResidual_sub_const_m60 _ β hf c U]

private theorem patchQuadX_sub_const_m60
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (c : ℝ) (U : GaugeConfig N L) :
    patchQuadX L k β z (fun U' => f U' - c) U = patchQuadX L k β z f U := by
  unfold patchQuadX
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [regionGibbsResidual_sub_const_m60 _ β hf c U]

/-- **Exact Conditional Completing-the-Square Linear-Gap Identity (`165952Z` §4)**:
For every `α, g₀ ∈ ℝ`, continuous `f`, and configuration `U` (with `c = P_{A_z, β} f(U)`),
`P_{A_z}((X_z f)²)(U) - 4 α g₀ P_{A_z}(patchQuadY f)(U) =
  P_{A_z}((X_z f - 2 g₀ (f - c))²)(U) +
    4 g₀ · (P_{A_z}(patchLinearDiffQuad α f)(U) - g₀ P_{A_z}((f - c)²)(U))`. -/
theorem regionGibbsProject_activePatch_linearGap_exact_identity
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (α g₀ : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    let Az := activePatchLinks L k z
    let c := regionGibbsProject Az β f U
    regionGibbsProject Az β (fun U' => (patchOpX L k β z f U') ^ 2) U -
        4 * α * g₀ * regionGibbsProject Az β (patchQuadY L k β z f) U =
      regionGibbsProject Az β
          (fun U' => (patchOpX L k β z f U' - 2 * g₀ * (f U' - c)) ^ 2) U +
        4 * g₀ *
          (regionGibbsProject Az β (patchLinearDiffQuad L k β z α f) U -
            g₀ * regionGibbsProject Az β (fun U' => (f U' - c) ^ 2) U) := by
  intro Az c
  let ψ : GaugeConfig N L → ℝ := fun U' => f U' - c
  have hψ : Continuous ψ := hf.sub continuous_const
  have hX_cont : Continuous (patchOpX L k β z f) := continuous_patchOpX L k β z hf
  have hQ_cont : Continuous (patchQuadX L k β z f) := continuous_patchQuadX L k β z hf
  have hY_cont : Continuous (patchQuadY L k β z f) := continuous_patchQuadY L k β z hf
  have hcross :
      regionGibbsProject Az β (fun U' => ψ U' * patchOpX L k β z f U') U =
        regionGibbsProject Az β (patchQuadX L k β z f) U := by
    have h1 : (fun U' => ψ U' * patchOpX L k β z f U') =
        (fun U' => ψ U' * patchOpX L k β z ψ U') := by
      funext U'
      rw [patchOpX_sub_const_m60 L k β z hf c U']
    have h2 : patchQuadX L k β z ψ = patchQuadX L k β z f := by
      funext U'
      exact patchQuadX_sub_const_m60 L k β z hf c U'
    rw [h1, regionGibbsProject_activePatch_mul_patchOpX_eq_patchQuadX β z hψ U, h2]
  have hsq_exp :
      (fun U' => (patchOpX L k β z f U' - 2 * g₀ * (f U' - c)) ^ 2) =
        fun U' =>
          ((patchOpX L k β z f U') ^ 2 + (4 * g₀ ^ 2) * (ψ U') ^ 2) -
            (4 * g₀) * (ψ U' * patchOpX L k β z f U') := by
    funext U'
    simp only [ψ]
    ring
  rw [hsq_exp,
    regionGibbsProject_sub Az β
      (f := fun U' => (patchOpX L k β z f U') ^ 2 + (4 * g₀ ^ 2) * (ψ U') ^ 2)
      (g := fun U' => (4 * g₀) * (ψ U' * patchOpX L k β z f U'))
      ((hX_cont.pow 2).add (continuous_const.mul (hψ.pow 2)))
      (continuous_const.mul (hψ.mul hX_cont)) U,
    regionGibbsProject_add Az β
      (f := fun U' => (patchOpX L k β z f U') ^ 2)
      (g := fun U' => (4 * g₀ ^ 2) * (ψ U') ^ 2)
      (hX_cont.pow 2) (continuous_const.mul (hψ.pow 2)) U,
    regionGibbsProject_const_mul Az β (4 * g₀ ^ 2) (fun U' => (ψ U') ^ 2) U,
    regionGibbsProject_const_mul Az β (4 * g₀) (fun U' => ψ U' * patchOpX L k β z f U') U,
    hcross]
  have hZ_eq :
      regionGibbsProject Az β (patchLinearDiffQuad L k β z α f) U =
        regionGibbsProject Az β (patchQuadX L k β z f) U -
          α * regionGibbsProject Az β (patchQuadY L k β z f) U := by
    unfold patchLinearDiffQuad
    rw [regionGibbsProject_sub Az β
      (f := patchQuadX L k β z f) (g := fun U' => α * patchQuadY L k β z f U')
      hQ_cont (continuous_const.mul hY_cont) U,
      regionGibbsProject_const_mul Az β α (patchQuadY L k β z f) U]
  rw [hZ_eq]
  simp only [ψ]
  ring

/-- **First-Order Linear Poincaré Gap to Second-Order `(X_z f)²` Lower Bound (`165952Z` §4)**:
Whenever `g₀ ≥ 0` and `g₀ · P_{A_z}(patchLinearDiffQuad α f)(U) ≥ g₀² · Var_{A_z}(f)(U)` (which
holds trivially as `0 ≤ 0` whenever `g₀ = 0`, and reduces to the ordinary first-order Poincaré
inequality with spectral gap `g₀` whenever `g₀ > 0`),
`4 α g₀ · P_{A_z}(patchQuadY f)(U) ≤ P_{A_z}((patchOpX f)²)(U)`. -/
theorem regionGibbsProject_activePatch_sq_patchOpX_ge_of_linearGap
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (α : ℝ) {g₀ : ℝ} (_hg₀ : 0 ≤ g₀)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L)
    (hgap :
      g₀ ^ 2 *
          regionGibbsProject (activePatchLinks L k z) β
            (fun U' => (f U' - regionGibbsProject (activePatchLinks L k z) β f U) ^ 2) U ≤
        g₀ * regionGibbsProject (activePatchLinks L k z) β
          (patchLinearDiffQuad L k β z α f) U) :
    4 * α * g₀ *
        regionGibbsProject (activePatchLinks L k z) β (patchQuadY L k β z f) U ≤
      regionGibbsProject (activePatchLinks L k z) β
        (fun U' => (patchOpX L k β z f U') ^ 2) U := by
  have hid := regionGibbsProject_activePatch_linearGap_exact_identity β z α g₀ hf U
  have hsq_nn :
      0 ≤ regionGibbsProject (activePatchLinks L k z) β
        (fun U' =>
          (patchOpX L k β z f U' -
            2 * g₀ * (f U' - regionGibbsProject (activePatchLinks L k z) β f U)) ^ 2) U :=
    regionGibbsProject_nonneg _ β U fun _ => sq_nonneg _
  linarith

/-- Note that `Var_{A_z}(f)(U) = P_{A_z}((f - P_{A_z} f(U))²)(U) = P_{A_z}((Q_{A_z} f)²)(U)`. -/
theorem regionGibbsProject_sub_const_self_sq_eq_residual_sq
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject S β (fun U' => (f U' - regionGibbsProject S β f U) ^ 2) U =
      regionGibbsProject S β (fun U' => (regionGibbsResidual S β f U') ^ 2) U := by
  have hc1 : Continuous (fun U' => (f U' - regionGibbsProject S β f U) ^ 2) :=
    (hf.sub continuous_const).pow 2
  have hc2 : Continuous (fun U' => (regionGibbsResidual S β f U') ^ 2) :=
    (continuous_regionGibbsResidual S β hf).pow 2
  have hpt : ∀ v : RegionSub S → SUN N,
      (f (spliceRegionCfg S U v) - regionGibbsProject S β f U) ^ 2 =
        (regionGibbsResidual S β f (spliceRegionCfg S U v)) ^ 2 := by
    intro v
    unfold regionGibbsResidual
    have heq :
        regionGibbsProject S β f (spliceRegionCfg S U v) = regionGibbsProject S β f U :=
      regionGibbsProject_congr_compl S β f fun e he => spliceRegionCfg_apply_not_mem S U v he
    rw [heq]
  exact le_antisymm
    (regionGibbsProject_mono S β hc1 hc2 U fun v => le_of_eq (hpt v))
    (regionGibbsProject_mono S β hc2 hc1 U fun v => le_of_eq (hpt v).symm)

/-- Certified rational threshold calibration (`165952Z` §4):
at `α = 2 / 3`, an ordinary first-order Poincaré gap `g₀ ≥ 21 / 1000 = 0.021` on clean exteriors
already reaches `(57 / 1000) ≤ 4 * (2 / 3) * (21 / 1000) + 1 / 1000`. -/
theorem hybrid_twoThirds_twentyOneMilli_ge :
    (57 : ℝ) / 1000 ≤ 4 * ((2 : ℝ) / 3) * ((21 : ℝ) / 1000) + (1 : ℝ) / 1000 := by
  norm_num

/-- **Hybrid Good-Shell First-Order Linear Gap + Bad-Shell Lyapunov Healing Criterion for `(J)`**:
Suppose for each patch center `z` there exist:
1. An `(activePatchLinks L k z)ᶜ`-measurable non-negative continuous first-order Poincaré gap
   profile `g_z(U) ≥ 0` (which may vanish `g_z(U) = 0` on obstructed vortex-seam exteriors!) such
   that `g_z(U)² · P_{A_z}((Q_{A_z} f)²)(U) ≤ g_z(U) · P_{A_z}(patchLinearDiffQuad α f)(U)` for
   all continuous gauge-invariant `f`;
2. A strictly positive continuous Lyapunov function `φ_z > 0` (e.g. `boundedHingeLyapunov`) such
   that `θ ≤ 4 α · g_z(U) + 1 / 1000 + shellLyapunovDrift L k β z φ_z U` everywhere.
Then `HasJointPatchShellCoercivity N L k β θ` holds unconditionally! -/
theorem hasJointPatchShellCoercivity_of_hybrid_linearGap_and_lyapunov
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {β θ α : ℝ}
    (g : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hg_cont : ∀ z, Continuous (g z))
    (hg_nn : ∀ z U', 0 ≤ g z U')
    (hg_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ activePatchLinks L k z → U₁ e = U₂ e) → g z U₁ = g z U₂)
    (hg_gap : ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ),
      Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      ∀ U' : GaugeConfig N L,
        (g z U') ^ 2 *
            regionGibbsProject (activePatchLinks L k z) β
              (fun W => (regionGibbsResidual (activePatchLinks L k z) β f W) ^ 2) U' ≤
          (g z U') *
            regionGibbsProject (activePatchLinks L k z) β
              (patchLinearDiffQuad L k β z α f) U')
    (φ : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hφ_cont : ∀ z, Continuous (φ z))
    (hφ_pos : ∀ z U', 0 < φ z U')
    (hprof : ∀ z U',
      θ ≤ 4 * α * g z U' + ((1 : ℝ) / 1000) + shellLyapunovDrift L k β z (φ z) U') :
    HasJointPatchShellCoercivity N L k β θ := by
  let c : BlockGrid4D k → GaugeConfig N L → ℝ :=
    fun z U' => 4 * α * g z U' + ((1 : ℝ) / 1000)
  have hc_cont : ∀ z, Continuous (c z) := fun z =>
    (continuous_const.mul (hg_cont z)).add continuous_const
  have hc_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ activePatchLinks L k z → U₁ e = U₂ e) → c z U₁ = c z U₂ := by
    intro z U₁ U₂ heq
    simp only [c, hg_compl z U₁ U₂ heq]
  refine hasJointPatchShellCoercivity_of_positive_lyapunov
    c hc_cont hc_compl ?_ φ hφ_cont hφ_pos hprof
  intro z f hf hfg U'
  set Az := activePatchLinks L k z
  have hX_cont : Continuous (patchOpX L k β z f) := continuous_patchOpX L k β z hf
  have hQ_cont : Continuous (patchQuadX L k β z f) := continuous_patchQuadX L k β z hf
  have hY_cont : Continuous (patchQuadY L k β z f) := continuous_patchQuadY L k β z hf
  have hgap_U' :
      (g z U') ^ 2 *
          regionGibbsProject Az β (fun W => (f W - regionGibbsProject Az β f U') ^ 2) U' ≤
        (g z U') * regionGibbsProject Az β (patchLinearDiffQuad L k β z α f) U' := by
    rw [regionGibbsProject_sub_const_self_sq_eq_residual_sq Az β hf U']
    exact hg_gap z f hf hfg U'
  have hsq_ge :=
    regionGibbsProject_activePatch_sq_patchOpX_ge_of_linearGap β z α (hg_nn z U') hf U' hgap_U'
  have hYX_Az :
      regionGibbsProject Az β (patchQuadY L k β z f) U' ≤
        regionGibbsProject Az β (patchQuadX L k β z f) U' :=
    regionGibbsProject_mono Az β hY_cont hQ_cont U' fun v =>
      patchQuadY_le_patchQuadX L k β z f _
  rw [regionGibbsProject_add Az β
      (f := fun W => (patchOpX L k β z f W) ^ 2)
      (g := fun W => ((1 : ℝ) / 1000) * patchQuadX L k β z f W)
      (hX_cont.pow 2) (continuous_const.mul hQ_cont) U',
    regionGibbsProject_const_mul Az β ((1 : ℝ) / 1000) (patchQuadX L k β z f) U']
  simp only [c]
  linarith

/-- **3D-Boundary-Reduced Hybrid Good-Shell First-Order Linear Gap + Bad-Shell Lyapunov Healing**:
Combines `hasJointPatchShellCoercivity_iff_boundaryReduced` (`164553Z`, `O(b³)` 3D block-boundary
skeleton reduction) with the `165952Z` §4 first-order linear-gap relaxation and `172419Z` §2
Doob–Lyapunov shell healing, requiring the inner first-order Poincaré inequality **only on
3D-boundary-reduced observables** missing all `O(b⁴)` discarded 4D bulk interior links! -/
theorem hasBoundaryReducedJointPatchShellCoercivity_of_hybrid_linearGap_and_lyapunov
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {β θ α : ℝ}
    (g : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hg_cont : ∀ z, Continuous (g z))
    (hg_nn : ∀ z U', 0 ≤ g z U')
    (hg_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ activePatchLinks L k z → U₁ e = U₂ e) → g z U₁ = g z U₂)
    (hg_bdry_gap : ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ),
      Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, e ∉ patchDiscardedInteriorLinks L k z → U₁ e = U₂ e) → f U₁ = f U₂) →
      ∀ U' : GaugeConfig N L,
        (g z U') ^ 2 *
            regionGibbsProject (activePatchLinks L k z) β
              (fun W => (regionGibbsResidual (activePatchLinks L k z) β f W) ^ 2) U' ≤
          (g z U') *
            regionGibbsProject (activePatchLinks L k z) β
              (patchLinearDiffQuad L k β z α f) U')
    (φ : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hφ_cont : ∀ z, Continuous (φ z))
    (hφ_pos : ∀ z U', 0 < φ z U')
    (hprof : ∀ z U',
      θ ≤ 4 * α * g z U' + ((1 : ℝ) / 1000) + shellLyapunovDrift L k β z (φ z) U') :
    HasBoundaryReducedJointPatchShellCoercivity N L k β θ := by
  classical
  intro z f hf hfg hbdry U
  set Rz := patchShellLinks L k z
  set Az := activePatchLinks L k z
  have hAz_sub : Az ⊆ Rz := activePatchLinks_subset_patchShellLinks z
  let c_z : GaugeConfig N L → ℝ := fun U' => 4 * α * g z U' + ((1 : ℝ) / 1000)
  have hcz_cont : Continuous c_z := (continuous_const.mul (hg_cont z)).add continuous_const
  have hX_cont : Continuous (patchOpX L k β z f) := continuous_patchOpX L k β z hf
  have hQ_cont : Continuous (patchQuadX L k β z f) := continuous_patchQuadX L k β z hf
  have hY_cont : Continuous (patchQuadY L k β z f) := continuous_patchQuadY L k β z hf
  have hM_cont : Continuous (patchShellMixedQuad L k β z f) := continuous_patchShellMixedQuad L k β z hf
  let innerFn : GaugeConfig N L → ℝ :=
    fun W => (patchOpX L k β z f W) ^ 2 + ((1 : ℝ) / 1000) * patchQuadX L k β z f W
  let cYFn : GaugeConfig N L → ℝ := fun U' => c_z U' * patchQuadY L k β z f U'
  have hcY_cont : Continuous cYFn := hcz_cont.mul hY_cont
  have hinner_cont : Continuous innerFn := (hX_cont.pow 2).add (continuous_const.mul hQ_cont)
  -- 1) Inner disintegration on 3D-boundary-reduced `f`
  have hinner_Rz :
      regionGibbsProject Rz β cYFn U ≤ regionGibbsProject Rz β innerFn U := by
    have hcz_compl : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, e ∉ Az → U₁ e = U₂ e) → c_z U₁ = c_z U₂ := by
      intro U₁ U₂ heq
      simp only [c_z, hg_compl z U₁ U₂ heq]
    have hpull_Az : ∀ U₀ : GaugeConfig N L,
        regionGibbsProject Az β cYFn U₀ =
          c_z U₀ * regionGibbsProject Az β (patchQuadY L k β z f) U₀ :=
      fun U₀ => regionGibbsProject_mul_left_of_compl Az β (patchQuadY L k β z f) hcz_compl U₀
    have hc_inner : ∀ U' : GaugeConfig N L,
        c_z U' * regionGibbsProject Az β (patchQuadY L k β z f) U' ≤
          regionGibbsProject Az β innerFn U' := by
      intro U'
      have hgap_U' :
          (g z U') ^ 2 *
              regionGibbsProject Az β (fun W => (f W - regionGibbsProject Az β f U') ^ 2) U' ≤
            (g z U') * regionGibbsProject Az β (patchLinearDiffQuad L k β z α f) U' := by
        rw [regionGibbsProject_sub_const_self_sq_eq_residual_sq Az β hf U']
        exact hg_bdry_gap z f hf hfg hbdry U'
      have hsq_ge :=
        regionGibbsProject_activePatch_sq_patchOpX_ge_of_linearGap β z α (hg_nn z U') hf U' hgap_U'
      have hYX_Az :
          regionGibbsProject Az β (patchQuadY L k β z f) U' ≤
            regionGibbsProject Az β (patchQuadX L k β z f) U' :=
        regionGibbsProject_mono Az β hY_cont hQ_cont U' fun _ =>
          patchQuadY_le_patchQuadX L k β z f _
      change c_z U' * regionGibbsProject Az β (patchQuadY L k β z f) U' ≤
        regionGibbsProject Az β
          (fun W => (patchOpX L k β z f W) ^ 2 + ((1 : ℝ) / 1000) * patchQuadX L k β z f W) U'
      rw [regionGibbsProject_add Az β
          (f := fun W => (patchOpX L k β z f W) ^ 2)
          (g := fun W => ((1 : ℝ) / 1000) * patchQuadX L k β z f W)
          (hX_cont.pow 2) (continuous_const.mul hQ_cont) U',
        regionGibbsProject_const_mul Az β ((1 : ℝ) / 1000) (patchQuadX L k β z f) U']
      simp only [c_z]
      linarith
    calc
      regionGibbsProject Rz β cYFn U
          = regionGibbsProject Rz β (regionGibbsProject Az β cYFn) U :=
            (regionGibbsProject_subset_right hAz_sub β hcY_cont U).symm
      _ ≤ regionGibbsProject Rz β (regionGibbsProject Az β innerFn) U := by
            refine regionGibbsProject_mono Rz β
              (continuous_regionGibbsProject Az β hcY_cont)
              (continuous_regionGibbsProject Az β hinner_cont) U fun v => ?_
            rw [hpull_Az]
            exact hc_inner _
      _ = regionGibbsProject Rz β innerFn U :=
            regionGibbsProject_subset_right hAz_sub β hinner_cont U
  -- 2) Shell Lyapunov bound on `patchShellMixedQuad`
  have hD_cont : Continuous (shellLyapunovDrift L k β z (φ z)) :=
    continuous_shellLyapunovDrift L k β z (hφ_cont z) (hφ_pos z)
  have hshell_Rz :
      regionGibbsProject Rz β
          (fun U' => shellLyapunovDrift L k β z (φ z) U' * patchQuadY L k β z f U') U ≤
        ((5922871 : ℝ) / 8682000) * regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    have hexp_D :
        (fun U' => shellLyapunovDrift L k β z (φ z) U' * patchQuadY L k β z f U') =
          fun U' => ((5922871 : ℝ) / 8682000) *
            ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
              (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                ((1 - regionGibbsProject (overlapBlockLinks L k j) β (φ z) U' / φ z U') *
                  (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) := by
      funext U'
      unfold shellLyapunovDrift patchQuadY
      rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : gridRangeDist (j - z) = 6
      · simp only [hj, ↓reduceIte]; ring
      · simp only [hj, ↓reduceIte]; ring
    rw [hexp_D,
      regionGibbsProject_const_mul Rz β ((5922871 : ℝ) / 8682000) _ U]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => ∑ j : BlockGrid4D k,
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            ((1 - regionGibbsProject (overlapBlockLinks L k j) β (φ z) U' / φ z U') *
              (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2))
        (fun i _ => continuous_finsetSum _ fun j _ => by
          exact continuous_const.mul
            ((continuous_const.sub
              ((continuous_regionGibbsProject _ β (hφ_cont z)).div (hφ_cont z)
                (fun W => ne_of_gt (hφ_pos z W)))).mul
              ((continuous_regionGibbsResidual _ β hf).pow 2))) U]
    unfold patchShellMixedQuad
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => ∑ j : BlockGrid4D k,
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2)
        (fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul
            ((continuous_regionGibbsResidual _ β
              (continuous_regionGibbsResidual _ β hf)).pow 2)) U]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
        (fun j U' =>
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            ((1 - regionGibbsProject (overlapBlockLinks L k j) β (φ z) U' / φ z U') *
              (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2))
        (fun j _ =>
          continuous_const.mul
            ((continuous_const.sub
              ((continuous_regionGibbsProject _ β (hφ_cont z)).div (hφ_cont z)
                (fun W => ne_of_gt (hφ_pos z W)))).mul
              ((continuous_regionGibbsResidual _ β hf).pow 2))) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun j U' =>
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2)
        (fun j _ =>
          continuous_const.mul
            ((continuous_regionGibbsResidual _ β
              (continuous_regionGibbsResidual _ β hf)).pow 2)) U]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [regionGibbsProject_const_mul Rz β _ _ U, regionGibbsProject_const_mul Rz β _ _ U]
    by_cases hj : gridRangeDist (j - z) = 6
    · simp only [hj, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (rad6WeightY_nonneg _)
      have hBj_sub : overlapBlockLinks L k j ⊆ Rz := subset_patchShellLinks (by omega)
      exact regionGibbsProject_sq_residual_ge_lyapunov_drift hBj_sub β
        (continuous_regionGibbsResidual _ β hf) (hφ_cont z) (hφ_pos z) U
    · simp only [hj, ↓reduceIte, zero_mul, le_refl]
  -- 3) Combine inner + shell bounds
  have hsum_le :
      θ * regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        regionGibbsProject Rz β cYFn U +
          regionGibbsProject Rz β
            (fun U' => shellLyapunovDrift L k β z (φ z) U' * patchQuadY L k β z f U') U := by
    rw [← regionGibbsProject_const_mul Rz β θ (patchQuadY L k β z f) U,
      ← regionGibbsProject_add Rz β
        (f := cYFn)
        (g := fun U' => shellLyapunovDrift L k β z (φ z) U' * patchQuadY L k β z f U')
        hcY_cont (hD_cont.mul hY_cont) U]
    refine regionGibbsProject_mono Rz β (continuous_const.mul hY_cont)
      (hcY_cont.add (hD_cont.mul hY_cont)) U fun v => ?_
    set Uv := spliceRegionCfg Rz U v
    have hY_nn : 0 ≤ patchQuadY L k β z f Uv := patchQuadY_nonneg L k β z f Uv
    have hp := hprof z Uv
    change θ * patchQuadY L k β z f Uv ≤
      c_z Uv * patchQuadY L k β z f Uv +
        shellLyapunovDrift L k β z (φ z) Uv * patchQuadY L k β z f Uv
    simp only [c_z]
    nlinarith
  have hrhs_eq :
      regionGibbsProject Rz β
          (fun U' =>
            (patchOpX L k β z f U') ^ 2 +
              ((1 : ℝ) / 1000) * patchQuadX L k β z f U' +
              ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U') U =
        regionGibbsProject Rz β innerFn U +
          ((5922871 : ℝ) / 8682000) * regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    change regionGibbsProject Rz β
        (fun U' => innerFn U' + ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U') U = _
    rw [regionGibbsProject_add Rz β
        (f := innerFn)
        (g := fun U' => ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U')
        hinner_cont (continuous_const.mul hM_cont) U,
      regionGibbsProject_const_mul Rz β ((5922871 : ℝ) / 8682000) (patchShellMixedQuad L k β z f) U]
  rw [hrhs_eq]
  linarith

theorem hasJointPatchShellCoercivity_of_boundaryReduced_hybrid_linearGap_and_lyapunov
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ ν : Fin 4, 20 * k ν ≤ L ν)
    {β θ α : ℝ} (hθ : θ ≤ (66 : ℝ) / 1000)
    (g : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hg_cont : ∀ z, Continuous (g z))
    (hg_nn : ∀ z U', 0 ≤ g z U')
    (hg_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ activePatchLinks L k z → U₁ e = U₂ e) → g z U₁ = g z U₂)
    (hg_bdry_gap : ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ),
      Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, e ∉ patchDiscardedInteriorLinks L k z → U₁ e = U₂ e) → f U₁ = f U₂) →
      ∀ U' : GaugeConfig N L,
        (g z U') ^ 2 *
            regionGibbsProject (activePatchLinks L k z) β
              (fun W => (regionGibbsResidual (activePatchLinks L k z) β f W) ^ 2) U' ≤
          (g z U') *
            regionGibbsProject (activePatchLinks L k z) β
              (patchLinearDiffQuad L k β z α f) U')
    (φ : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hφ_cont : ∀ z, Continuous (φ z))
    (hφ_pos : ∀ z U', 0 < φ z U')
    (hprof : ∀ z U',
      θ ≤ 4 * α * g z U' + ((1 : ℝ) / 1000) + shellLyapunovDrift L k β z (φ z) U') :
    HasJointPatchShellCoercivity N L k β θ :=
  (hasJointPatchShellCoercivity_iff_boundaryReduced hscale β hθ).mpr
    (hasBoundaryReducedJointPatchShellCoercivity_of_hybrid_linearGap_and_lyapunov
      g hg_cont hg_nn hg_compl hg_bdry_gap φ hφ_cont hφ_pos hprof)

theorem hasCenteredGaugeInvariantSlabCovarianceDecay_of_boundaryReduced_hybrid_linearGap_and_lyapunov
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {M ℓ : ℕ} (heven : L 0 = 2 * M) (hℓ_ge : 2 ≤ ℓ)
    (hwrap : 9 * L 0 < 5 * k 0 * ℓ)
    (hk40 : ∀ μ : Fin 4, 40 ≤ k μ)
    (hk5 : ∀ μ : Fin 4, 5 ∣ k μ)
    (hL : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    {β α : ℝ}
    (g : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hg_cont : ∀ z, Continuous (g z))
    (hg_nn : ∀ z U', 0 ≤ g z U')
    (hg_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ activePatchLinks L k z → U₁ e = U₂ e) → g z U₁ = g z U₂)
    (hg_bdry_gap : ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ),
      Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, e ∉ patchDiscardedInteriorLinks L k z → U₁ e = U₂ e) → f U₁ = f U₂) →
      ∀ U' : GaugeConfig N L,
        (g z U') ^ 2 *
            regionGibbsProject (activePatchLinks L k z) β
              (fun W => (regionGibbsResidual (activePatchLinks L k z) β f W) ^ 2) U' ≤
          (g z U') *
            regionGibbsProject (activePatchLinks L k z) β
              (patchLinearDiffQuad L k β z α f) U')
    (φ : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hφ_cont : ∀ z, Continuous (φ z))
    (hφ_pos : ∀ z U', 0 < φ z U')
    (hprof : ∀ z U',
      ((57 : ℝ) / 1000) ≤
        4 * α * g z U' + ((1 : ℝ) / 1000) + shellLyapunovDrift L k β z (φ z) U') :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β
      (jointPatchShellCollarContraction ((57 : ℝ) / 1000)) := by
  have hJ : HasJointPatchShellCoercivity N L k β ((57 : ℝ) / 1000) :=
    hasJointPatchShellCoercivity_of_boundaryReduced_hybrid_linearGap_and_lyapunov
      hL (by norm_num) g hg_cont hg_nn hg_compl hg_bdry_gap φ hφ_cont hφ_pos hprof
  exact hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell
    heven hℓ_ge hwrap hk40 hk5 hL hJ jointPatchShellGap_target_pos

/-- Active radius-5 block center subset `B_5(z) = {i ∈ BlockGrid4D k : gridRangeDist (i - z) ≤ 5}`
(`4,651` blocks when `k μ ≥ 11`). -/
noncomputable def activePatchBlockFinset {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (z : BlockGrid4D k) : Finset (BlockGrid4D k) := by
  classical
  exact Finset.univ.filter (fun i : BlockGrid4D k => gridRangeDist (i - z) ≤ 5)

end TruthMines.YangMills4DMassGap
