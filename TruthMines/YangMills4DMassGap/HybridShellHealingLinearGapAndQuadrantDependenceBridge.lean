module

public import TruthMines.YangMills4DMassGap.JointPatchShellMatrixCriteriaAndTwoBoxRankComparisonBridge
public import TruthMines.YangMills4DMassGap.BoundaryInterfaceReductionAndFiniteTensorEnclosure

/-!
# Bounded Smooth-Hinge Shell Healing, First-Order Linear-to-Quadratic Local Gap Relaxation (`165952Z` §4), Galerkin Margin Sufficiency (`165952Z` §3), and Exact Hoeffding–Lehmann Quadrant-Dependence Bounds for `(U)`

Unites the 4D-to-3D block-boundary interface reduction (`164553Z`, `BoundaryInterfaceReductionAndFiniteTensorEnclosure`),
the Doob–Lyapunov shell-healing framework (`172419Z` §2, `PositiveLyapunovAndArbitraryDensityPatchShellBridge`),
the first-order linear-gap relaxation and Galerkin finite-subspace sufficiency criteria (`165952Z` §§3–4),
and an exact Fubini–Hoeffding–Lehmann positive-quadrant-dependence (`PQD`) representation for the
open-box smoothed rank witness `(U)` (`163334Z`, `165035Z`):

1. **Bounded Smooth-Hinge Sigmoid Lyapunov Builder & Tail-Safe Drift Bounds**
   (`smoothHinge`, `boundedHingeLyapunov`,
   `regionGibbs_one_sub_div_boundedHingeLyapunov_ge`,
   `regionGibbs_one_sub_div_boundedHingeLyapunov_ge_of_heal`):
   - Constructs the globally bounded smooth-hinge sigmoid Lyapunov family
     `φ(U) = 1 + (M - 1) · smoothHinge τ (S(U) - S₀) / (smoothHinge τ (S(U) - S₀) + Δ₀) ∈ [1, M]`
     (`M ≥ 1`, `Δ₀ > 0`), eliminating unbounded exponential Jensen drag on clean equilibrium
     exteriors (`1 - P_{B, β} φ / φ ≥ -(M - 1) · P_{B, β}(h / (h + Δ₀))`) while preserving strong
     strictly positive healing drift `1 - φ_lo / φ_hi > 0` on vortex-obstructed shell seams.

2. **First-Order Linear-to-Quadratic Patch Gap Relaxation (`165952Z` §4) & 3D-Boundary-Reduced
   Hybrid Coercivity (`(J)`)**
   (`patchLinearDiffQuad`, `rad6WeightW_sub_twoThirds_rad6WeightY_ge`,
   `regionGibbsProject_activePatch_linearGap_exact_identity`,
   `regionGibbsProject_activePatch_sq_patchOpX_ge_of_linearGap`,
   `hasJointPatchShellCoercivity_of_hybrid_linearGap_and_lyapunov`,
   `hasJointPatchShellCoercivity_of_boundaryReduced_hybrid_linearGap_and_lyapunov`,
   `hasCenteredGaugeInvariantSlabCovarianceDecay_of_boundaryReduced_hybrid_linearGap_and_lyapunov`):
   - Proves the exact conditional completing-the-square identity
     `P_{A_z}((X_z f)²) - 4 α g₀ P_{A_z}(⟨f, Y_z f⟩) = P_{A_z}((X_z f - 2 g₀ (f - P_{A_z} f(U)))²) + 4 g₀ (P_{A_z}(⟨f, (X_z - α Y_z) f⟩) - g₀ Var_{A_z}(f))`,
     eliminating all `21.6` million off-diagonal second-order residual cross-terms `(Q_i f)(Q_j f)`
     in favor of an ordinary positive-weight first-order Poincaré gap `g_z(U) ≥ 0` of `X_z - α Y_z`
     on good shells (`g_z(U) = 0` permitted on bad vortex shells!) paired with `shellLyapunovDrift`
     healing on bad shells, restricted via `hasJointPatchShellCoercivity_iff_boundaryReduced` purely
     to `O(b³)` 3D block-boundary observables.

3. **Arbitrary-Margin Galerkin / Casimir Finite-Subspace Sufficiency Theorem (`165952Z` §3)**
   (`activeWeightSumW`, `activeWeightSumY`, `shellMixedWeightSum`,
   `galerkinPatchShellErrorFactor`,
   `hasBoundaryReducedJointPatchShellCoercivity_of_galerkin_margin`,
   `hasJointPatchShellCoercivity_of_boundaryReduced_galerkin_margin`):
   - Proves for arbitrary `τ ∈ (0, 1)` and any target margin `(1 - τ) θ' ≥ θ` that `L²(P_{R_z})`
     approximation within `δ` of 3D-boundary-reduced observables by elements `h` carrying a positive
     variance margin `ε ≥ galerkinPatchShellErrorFactor z θ τ * δ²` implies full non-perturbative
     `HasJointPatchShellCoercivity N L k β θ`.

4. **Exact Fubini–Hoeffding–Lehmann Quadrant-Dependence Representation, Weak-Correlation `PQD`
   Lower Bound for `(U)`, & Grand Unified Continuum Master Bridge**
   (`wilsonExpectation_swap`, `thresholdReflectedShiftedCov`,
   `osCorrelator_smoothedMarginalRankWitness_eq_hoeffding_covariance`,
   `osCorrelator_smoothedMarginalRankWitness_ge_of_approx_pqd`,
   `exists_continuum_osQuotient_massGap_of_boundaryReducedHybrid_and_approxPQD`):
   - Proves the exact identity
     `osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y) τ = 3 𝔼_{V₁} 𝔼_{V₂}[Cov_U(K_ε(Y(Θ U) - Y(V₁)), K_ε(Y(T^τ U) - Y(V₂)))]`,
     deducing the weak-correlation positive-quadrant-dependence lower bound
     `3 p_band² (c_cov + η_neg) - 3 η_neg ≤ osCorrelator ...` (with zero `(1 - q_conc)` discordance
     penalty!) and uniting it with the 3D-boundary-reduced hybrid `(J)` criterion into the
     continuum 4D `SU(N)` OS Hilbert-space mass-gap master theorem.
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

/-! ## Section 3: Arbitrary-Margin Finite-Subspace Galerkin / Casimir Sufficiency Theorem (`165952Z` §3) -/

/-- Total active radial weight `W_z = ∑_i w(r(i - z))`. -/
noncomputable def activeWeightSumW {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) : ℝ :=
  ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))

/-- Total core radial weight `Y_z = ∑_i y(r(i - z))`. -/
noncomputable def activeWeightSumY {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) : ℝ :=
  ∑ i : BlockGrid4D k, rad6WeightY (gridRangeDist (i - z))

/-- Total mixed patch-shell weight `M_z = ∑_i ∑_{j : r(j - z) = 6} y(r(i - z))`. -/
noncomputable def shellMixedWeightSum {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) : ℝ :=
  ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
    if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0

theorem activeWeightSumW_nonneg {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) :
    0 ≤ activeWeightSumW z :=
  Finset.sum_nonneg fun _ _ => rad6WeightW_nonneg _

theorem activeWeightSumY_nonneg {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) :
    0 ≤ activeWeightSumY z :=
  Finset.sum_nonneg fun _ _ => rad6WeightY_nonneg _

theorem shellMixedWeightSum_nonneg {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) :
    0 ≤ shellMixedWeightSum z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j _ => by
    by_cases hj : gridRangeDist (j - z) = 6
    · simp only [hj, ↓reduceIte]; exact rad6WeightY_nonneg _
    · simp only [hj, ↓reduceIte]; exact le_refl 0

/-- Conditional `L²` contraction `P_R((Q_S e)²) ≤ P_R(e²)` whenever `S ⊆ R`. -/
theorem regionGibbsProject_sq_residual_le_sq_of_subset
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S R : Finset (Link4D L)} (hsub : S ⊆ R) (β : ℝ)
    {e : GaugeConfig N L → ℝ} (he : Continuous e) (U : GaugeConfig N L) :
    regionGibbsProject R β (fun U' => (regionGibbsResidual S β e U') ^ 2) U ≤
      regionGibbsProject R β (fun U' => (e U') ^ 2) U := by
  have hpyth := regionGibbsProject_pythagoras_of_subset hsub β he U
  have hproj_nn :
      0 ≤ regionGibbsProject R β (fun U' => (regionGibbsProject S β e U') ^ 2) U :=
    regionGibbsProject_nonneg R β U fun _ => sq_nonneg _
  linarith

theorem regionGibbsProject_patchQuadY_le_weightSum_mul_sq
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {e : GaugeConfig N L → ℝ} (he : Continuous e)
    (U : GaugeConfig N L) :
    regionGibbsProject (patchShellLinks L k z) β (patchQuadY L k β z e) U ≤
      activeWeightSumY z *
        regionGibbsProject (patchShellLinks L k z) β (fun U' => (e U') ^ 2) U := by
  set Rz := patchShellLinks L k z
  unfold patchQuadY activeWeightSumY
  rw [regionGibbsProject_finsetSum Rz β Finset.univ
      (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
        (regionGibbsResidual (overlapBlockLinks L k i) β e U') ^ 2)
      (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β he).pow 2)) U,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [regionGibbsProject_const_mul Rz β _ _ U]
  by_cases hi4 : gridRangeDist (i - z) ≤ 4
  · refine mul_le_mul_of_nonneg_left ?_ (rad6WeightY_nonneg _)
    exact regionGibbsProject_sq_residual_le_sq_of_subset (subset_patchShellLinks (by omega)) β he U
  · rw [rad6WeightY_eq_zero_of_ge_five (by omega), zero_mul, zero_mul]

theorem regionGibbsProject_patchQuadX_le_weightSum_mul_sq
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {e : GaugeConfig N L → ℝ} (he : Continuous e)
    (U : GaugeConfig N L) :
    regionGibbsProject (patchShellLinks L k z) β (patchQuadX L k β z e) U ≤
      activeWeightSumW z *
        regionGibbsProject (patchShellLinks L k z) β (fun U' => (e U') ^ 2) U := by
  set Rz := patchShellLinks L k z
  unfold patchQuadX activeWeightSumW
  rw [regionGibbsProject_finsetSum Rz β Finset.univ
      (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
        (regionGibbsResidual (overlapBlockLinks L k i) β e U') ^ 2)
      (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β he).pow 2)) U,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [regionGibbsProject_const_mul Rz β _ _ U]
  by_cases hi5 : gridRangeDist (i - z) ≤ 5
  · refine mul_le_mul_of_nonneg_left ?_ (rad6WeightW_nonneg _)
    exact regionGibbsProject_sq_residual_le_sq_of_subset (subset_patchShellLinks (by omega)) β he U
  · rw [rad6WeightW_eq_zero_of_ge_six (by omega), zero_mul, zero_mul]

/-- Pointwise Cauchy–Schwarz `(patchOpX e)² ≤ activeWeightSumW z * patchQuadX e`. -/
theorem sq_patchOpX_le_activeWeightSumW_mul_patchQuadX
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (e : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    (patchOpX L k β z e U) ^ 2 ≤ activeWeightSumW z * patchQuadX L k β z e U := by
  unfold patchOpX patchQuadX activeWeightSumW
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BlockGrid4D k))
    (fun i => Real.sqrt (rad6WeightW (gridRangeDist (i - z))))
    (fun i => Real.sqrt (rad6WeightW (gridRangeDist (i - z))) *
      regionGibbsResidual (overlapBlockLinks L k i) β e U)
  have hlhs :
      (∑ i : BlockGrid4D k,
        Real.sqrt (rad6WeightW (gridRangeDist (i - z))) *
          (Real.sqrt (rad6WeightW (gridRangeDist (i - z))) *
            regionGibbsResidual (overlapBlockLinks L k i) β e U)) =
      ∑ i : BlockGrid4D k,
        rad6WeightW (gridRangeDist (i - z)) *
          regionGibbsResidual (overlapBlockLinks L k i) β e U := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (rad6WeightW_nonneg _)]
  have hr1 :
      (∑ i : BlockGrid4D k, (Real.sqrt (rad6WeightW (gridRangeDist (i - z)))) ^ 2) =
        ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) := by
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (rad6WeightW_nonneg _)
  have hr2 :
      (∑ i : BlockGrid4D k,
        (Real.sqrt (rad6WeightW (gridRangeDist (i - z))) *
          regionGibbsResidual (overlapBlockLinks L k i) β e U) ^ 2) =
      ∑ i : BlockGrid4D k,
        rad6WeightW (gridRangeDist (i - z)) *
          (regionGibbsResidual (overlapBlockLinks L k i) β e U) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (rad6WeightW_nonneg _)]
  rw [hlhs, hr1, hr2] at hcs
  exact hcs

theorem regionGibbsProject_sq_patchOpX_le_sq_weightSum_mul_sq
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {e : GaugeConfig N L → ℝ} (he : Continuous e)
    (U : GaugeConfig N L) :
    regionGibbsProject (patchShellLinks L k z) β
        (fun U' => (patchOpX L k β z e U') ^ 2) U ≤
      (activeWeightSumW z) ^ 2 *
        regionGibbsProject (patchShellLinks L k z) β (fun U' => (e U') ^ 2) U := by
  set Rz := patchShellLinks L k z
  have h1 :
      regionGibbsProject Rz β (fun U' => (patchOpX L k β z e U') ^ 2) U ≤
        activeWeightSumW z * regionGibbsProject Rz β (patchQuadX L k β z e) U := by
    rw [← regionGibbsProject_const_mul Rz β (activeWeightSumW z) (patchQuadX L k β z e) U]
    exact regionGibbsProject_mono Rz β
      ((continuous_patchOpX L k β z he).pow 2)
      (continuous_const.mul (continuous_patchQuadX L k β z he)) U fun _ =>
        sq_patchOpX_le_activeWeightSumW_mul_patchQuadX L k β z e _
  have h2 := regionGibbsProject_patchQuadX_le_weightSum_mul_sq β z he U
  have hW_nn := activeWeightSumW_nonneg z
  nlinarith

theorem regionGibbsProject_patchShellMixedQuad_le_weightSum_mul_sq
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {e : GaugeConfig N L → ℝ} (he : Continuous e)
    (U : GaugeConfig N L) :
    regionGibbsProject (patchShellLinks L k z) β (patchShellMixedQuad L k β z e) U ≤
      shellMixedWeightSum z *
        regionGibbsProject (patchShellLinks L k z) β (fun U' => (e U') ^ 2) U := by
  set Rz := patchShellLinks L k z
  unfold patchShellMixedQuad shellMixedWeightSum
  rw [regionGibbsProject_finsetSum Rz β Finset.univ
      (fun i U' => ∑ j : BlockGrid4D k,
        (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
          (regionGibbsResidual (overlapBlockLinks L k j) β
            (regionGibbsResidual (overlapBlockLinks L k i) β e) U') ^ 2)
      (fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul
          ((continuous_regionGibbsResidual _ β (continuous_regionGibbsResidual _ β he)).pow 2)) U,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [regionGibbsProject_finsetSum Rz β Finset.univ
      (fun j U' =>
        (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
          (regionGibbsResidual (overlapBlockLinks L k j) β
            (regionGibbsResidual (overlapBlockLinks L k i) β e) U') ^ 2)
      (fun j _ =>
        continuous_const.mul
          ((continuous_regionGibbsResidual _ β (continuous_regionGibbsResidual _ β he)).pow 2)) U,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [regionGibbsProject_const_mul Rz β _ _ U]
  by_cases hj : gridRangeDist (j - z) = 6
  · simp only [hj, ↓reduceIte]
    by_cases hi4 : gridRangeDist (i - z) ≤ 4
    · refine mul_le_mul_of_nonneg_left ?_ (rad6WeightY_nonneg _)
      have h1 := regionGibbsProject_sq_residual_le_sq_of_subset
        (subset_patchShellLinks (by omega) : overlapBlockLinks L k j ⊆ Rz) β
        (continuous_regionGibbsResidual (overlapBlockLinks L k i) β he) U
      have h2 := regionGibbsProject_sq_residual_le_sq_of_subset
        (subset_patchShellLinks (by omega) : overlapBlockLinks L k i ⊆ Rz) β he U
      exact le_trans h1 h2
    · rw [rad6WeightY_eq_zero_of_ge_five (by omega), zero_mul, zero_mul]
  · simp only [hj, ↓reduceIte, zero_mul, le_refl]

/-- Explicit Galerkin `L²(P_{R_z})` perturbation constant (`165952Z` §3) at Young parameter `τ > 0`:
`((1 - τ) / τ) · (W_z² + (1 / 1000) W_z + (5922871 / 8682000) M_z) + ((1 + τ) / τ) · θ · Y_z`. -/
noncomputable def galerkinPatchShellErrorFactor
    {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) (θ τ : ℝ) : ℝ :=
  ((1 - τ) / τ) *
      ((activeWeightSumW z) ^ 2 + ((1 : ℝ) / 1000) * activeWeightSumW z +
        ((5922871 : ℝ) / 8682000) * shellMixedWeightSum z) +
    ((1 + τ) / τ) * θ * activeWeightSumY z

private theorem young_sq_lower_m60 {τ : ℝ} (hτ : 0 < τ) (a b : ℝ) :
    (1 - τ) * a ^ 2 - ((1 - τ) / τ) * b ^ 2 ≤ (a + b) ^ 2 := by
  have hsq : 0 ≤ (τ * a + b) ^ 2 := sq_nonneg _
  have hid :
      (a + b) ^ 2 - ((1 - τ) * a ^ 2 - ((1 - τ) / τ) * b ^ 2) = (τ * a + b) ^ 2 / τ := by
    have hne : τ ≠ 0 := ne_of_gt hτ
    field_simp [hne]
    ring
  have hdiv : 0 ≤ (τ * a + b) ^ 2 / τ := div_nonneg hsq (le_of_lt hτ)
  linarith

private theorem young_sq_upper_m60 {τ : ℝ} (hτ : 0 < τ) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + τ) * a ^ 2 + ((1 + τ) / τ) * b ^ 2 := by
  have hsq : 0 ≤ (τ * a - b) ^ 2 := sq_nonneg _
  have hid :
      ((1 + τ) * a ^ 2 + ((1 + τ) / τ) * b ^ 2) - (a + b) ^ 2 = (τ * a - b) ^ 2 / τ := by
    have hne : τ ≠ 0 := ne_of_gt hτ
    field_simp [hne]
    ring
  have hdiv : 0 ≤ (τ * a - b) ^ 2 / τ := div_nonneg hsq (le_of_lt hτ)
  linarith

private theorem regionGibbsResidual_add_m60
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ)
    {h e : GaugeConfig N L → ℝ} (hh : Continuous h) (he : Continuous e)
    (U : GaugeConfig N L) :
    regionGibbsResidual S β (fun U' => h U' + e U') U =
      regionGibbsResidual S β h U + regionGibbsResidual S β e U := by
  unfold regionGibbsResidual
  rw [regionGibbsProject_add S β hh he U]
  ring

/-- **Arbitrary-Margin Galerkin / Casimir Finite-Subspace Sufficiency Theorem (`165952Z` §3)**:
Suppose `0 ≤ θ`, `0 < τ < 1`, `(1 + τ) / (1 - τ) * θ ≤ θ'`, and every 3D-boundary-reduced
gauge-invariant observable `f` admits at configuration `U` a continuous approximant `h` (e.g. from
a finite Casimir tensor subspace `𝒱_J`) and reference energy `V_h ≥ 0` (e.g. `Var_{R_z}(h)(U)`)
such that:
1. `P_{R_z}((f - h)²)(U) ≤ δ² · V_h`;
2. `θ' · P_{R_z}(patchQuadY h)(U) + ε · V_h ≤ P_{R_z}((X_z h)² + (1/1000) patchQuadX h + (5922871/8682000) patchShellMixedQuad h)(U)`;
3. `galerkinPatchShellErrorFactor z θ τ * δ² ≤ (1 - τ) * ε`.
Then `HasBoundaryReducedJointPatchShellCoercivity N L k β θ` holds on **all** 3D-boundary-reduced
observables! -/
theorem hasBoundaryReducedJointPatchShellCoercivity_of_galerkin_margin
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {β θ θ' τ δ ε : ℝ}
    (hθ_nn : 0 ≤ θ) (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hθ' : ((1 + τ) / (1 - τ)) * θ ≤ θ')
    (hmargin : galerkinPatchShellErrorFactor (k := k) (0 : BlockGrid4D k) θ τ * δ ^ 2 ≤ (1 - τ) * ε)
    (happrox : ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ),
      Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, e ∉ patchDiscardedInteriorLinks L k z → U₁ e = U₂ e) → f U₁ = f U₂) →
      ∀ U : GaugeConfig N L,
        galerkinPatchShellErrorFactor z θ τ * δ ^ 2 ≤ (1 - τ) * ε ∧
        ∃ (h : GaugeConfig N L → ℝ) (V_h : ℝ),
          Continuous h ∧ 0 ≤ V_h ∧
          regionGibbsProject (patchShellLinks L k z) β (fun U' => (f U' - h U') ^ 2) U ≤
            δ ^ 2 * V_h ∧
          θ' * regionGibbsProject (patchShellLinks L k z) β (patchQuadY L k β z h) U + ε * V_h ≤
            regionGibbsProject (patchShellLinks L k z) β
              (fun U' =>
                (patchOpX L k β z h U') ^ 2 +
                  ((1 : ℝ) / 1000) * patchQuadX L k β z h U' +
                  ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z h U') U) :
    HasBoundaryReducedJointPatchShellCoercivity N L k β θ := by
  let _ := hmargin
  intro z f hf hfg hbdry U
  rcases happrox z f hf hfg hbdry U with ⟨hmz, h, V_h, hh, hV_nn, herr, hh_coerc⟩
  set Rz := patchShellLinks L k z
  let e : GaugeConfig N L → ℝ := fun U' => f U' - h U'
  have he : Continuous e := hf.sub hh
  have hf_eq : f = fun U' => h U' + e U' := by funext U'; simp [e]
  have h1mτ : 0 < 1 - τ := by linarith
  -- 1) Upper bound on `P_{Rz}(patchQuadY f)`
  have hY_pt : ∀ U' : GaugeConfig N L,
      patchQuadY L k β z f U' ≤
        (1 + τ) * patchQuadY L k β z h U' + ((1 + τ) / τ) * patchQuadY L k β z e U' := by
    intro U'
    unfold patchQuadY
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hQi : regionGibbsResidual (overlapBlockLinks L k i) β f U' =
        regionGibbsResidual (overlapBlockLinks L k i) β h U' +
          regionGibbsResidual (overlapBlockLinks L k i) β e U' := by
      conv_lhs => rw [hf_eq]
      exact regionGibbsResidual_add_m60 _ β hh he U'
    rw [hQi]
    have hy := young_sq_upper_m60 hτ_pos
      (regionGibbsResidual (overlapBlockLinks L k i) β h U')
      (regionGibbsResidual (overlapBlockLinks L k i) β e U')
    have hw_nn := rad6WeightY_nonneg (gridRangeDist (i - z))
    nlinarith
  have hY_Rz :
      regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        (1 + τ) * regionGibbsProject Rz β (patchQuadY L k β z h) U +
          ((1 + τ) / τ) * activeWeightSumY z *
            regionGibbsProject Rz β (fun U' => (e U') ^ 2) U := by
    have hc1 := continuous_patchQuadY L k β z hh
    have hc2 := continuous_patchQuadY L k β z he
    have hmono := regionGibbsProject_mono Rz β
      (f := patchQuadY L k β z f)
      (g := fun U' => (1 + τ) * patchQuadY L k β z h U' + ((1 + τ) / τ) * patchQuadY L k β z e U')
      (continuous_patchQuadY L k β z hf)
      ((continuous_const.mul hc1).add (continuous_const.mul hc2)) U fun v => hY_pt _
    rw [regionGibbsProject_add Rz β
        (f := fun U' => (1 + τ) * patchQuadY L k β z h U')
        (g := fun U' => ((1 + τ) / τ) * patchQuadY L k β z e U')
        (continuous_const.mul hc1) (continuous_const.mul hc2) U,
      regionGibbsProject_const_mul Rz β (1 + τ) _ U,
      regionGibbsProject_const_mul Rz β ((1 + τ) / τ) _ U] at hmono
    have hYe := regionGibbsProject_patchQuadY_le_weightSum_mul_sq β z he U
    have hcoeff_nn : 0 ≤ (1 + τ) / τ := div_nonneg (by linarith) (le_of_lt hτ_pos)
    have hmul_Ye :
        ((1 + τ) / τ) * regionGibbsProject Rz β (patchQuadY L k β z e) U ≤
          ((1 + τ) / τ) * activeWeightSumY z *
            regionGibbsProject Rz β (fun U' => (e U') ^ 2) U := by
      have hm := mul_le_mul_of_nonneg_left hYe hcoeff_nn
      linarith
    linarith
  -- 2) Lower bound on `P_{Rz}(RHS f)`
  have hRHS_pt : ∀ U' : GaugeConfig N L,
      (1 - τ) *
          ((patchOpX L k β z h U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z h U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z h U') -
        ((1 - τ) / τ) *
          ((patchOpX L k β z e U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z e U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z e U') ≤
      (patchOpX L k β z f U') ^ 2 +
        ((1 : ℝ) / 1000) * patchQuadX L k β z f U' +
        ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U' := by
    intro U'
    have hX_add : patchOpX L k β z f U' =
        patchOpX L k β z h U' + patchOpX L k β z e U' := by
      unfold patchOpX
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hQi : regionGibbsResidual (overlapBlockLinks L k i) β f U' =
          regionGibbsResidual (overlapBlockLinks L k i) β h U' +
            regionGibbsResidual (overlapBlockLinks L k i) β e U' := by
        conv_lhs => rw [hf_eq]
        exact regionGibbsResidual_add_m60 _ β hh he U'
      rw [hQi]; ring
    have h1 := young_sq_lower_m60 hτ_pos (patchOpX L k β z h U') (patchOpX L k β z e U')
    rw [← hX_add] at h1
    have h2 :
        (1 - τ) * patchQuadX L k β z h U' - ((1 - τ) / τ) * patchQuadX L k β z e U' ≤
          patchQuadX L k β z f U' := by
      unfold patchQuadX
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hQi : regionGibbsResidual (overlapBlockLinks L k i) β f U' =
          regionGibbsResidual (overlapBlockLinks L k i) β h U' +
            regionGibbsResidual (overlapBlockLinks L k i) β e U' := by
        conv_lhs => rw [hf_eq]
        exact regionGibbsResidual_add_m60 _ β hh he U'
      rw [hQi]
      have hy := young_sq_lower_m60 hτ_pos
        (regionGibbsResidual (overlapBlockLinks L k i) β h U')
        (regionGibbsResidual (overlapBlockLinks L k i) β e U')
      have hw_nn := rad6WeightW_nonneg (gridRangeDist (i - z))
      nlinarith
    have h3 :
        (1 - τ) * patchShellMixedQuad L k β z h U' -
            ((1 - τ) / τ) * patchShellMixedQuad L k β z e U' ≤
          patchShellMixedQuad L k β z f U' := by
      unfold patchShellMixedQuad
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hQji :
          regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β f) U' =
            regionGibbsResidual (overlapBlockLinks L k j) β
                (regionGibbsResidual (overlapBlockLinks L k i) β h) U' +
              regionGibbsResidual (overlapBlockLinks L k j) β
                (regionGibbsResidual (overlapBlockLinks L k i) β e) U' := by
        have hQi_fn :
            regionGibbsResidual (overlapBlockLinks L k i) β f =
              fun W => regionGibbsResidual (overlapBlockLinks L k i) β h W +
                regionGibbsResidual (overlapBlockLinks L k i) β e W := by
          funext W; conv_lhs => rw [hf_eq]
          exact regionGibbsResidual_add_m60 _ β hh he W
        rw [hQi_fn]
        exact regionGibbsResidual_add_m60 _ β
          (continuous_regionGibbsResidual _ β hh)
          (continuous_regionGibbsResidual _ β he) U'
      rw [hQji]
      have hy := young_sq_lower_m60 hτ_pos
        (regionGibbsResidual (overlapBlockLinks L k j) β
          (regionGibbsResidual (overlapBlockLinks L k i) β h) U')
        (regionGibbsResidual (overlapBlockLinks L k j) β
          (regionGibbsResidual (overlapBlockLinks L k i) β e) U')
      have hc_nn : 0 ≤ (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) := by
        by_cases hj : gridRangeDist (j - z) = 6
        · simp only [hj, ↓reduceIte]; exact rad6WeightY_nonneg _
        · simp only [hj, ↓reduceIte]; exact le_refl 0
      nlinarith
    linarith
  let rhsFn : (GaugeConfig N L → ℝ) → GaugeConfig N L → ℝ :=
    fun g W =>
      (patchOpX L k β z g W) ^ 2 +
        ((1 : ℝ) / 1000) * patchQuadX L k β z g W +
        ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z g W
  have hrhs_cont : ∀ {g : GaugeConfig N L → ℝ}, Continuous g → Continuous (rhsFn g) := by
    intro g hg
    exact (((continuous_patchOpX L k β z hg).pow 2).add
      (continuous_const.mul (continuous_patchQuadX L k β z hg))).add
      (continuous_const.mul (continuous_patchShellMixedQuad L k β z hg))
  have hRHS_e_le :
      regionGibbsProject Rz β (rhsFn e) U ≤
        ((activeWeightSumW z) ^ 2 + ((1 : ℝ) / 1000) * activeWeightSumW z +
          ((5922871 : ℝ) / 8682000) * shellMixedWeightSum z) *
          regionGibbsProject Rz β (fun U' => (e U') ^ 2) U := by
    have he1 : Continuous (fun W => (patchOpX L k β z e W) ^ 2) :=
      (continuous_patchOpX L k β z he).pow 2
    have he2 : Continuous (fun W => ((1 : ℝ) / (1000 : ℝ)) * patchQuadX L k β z e W) :=
      (continuous_const (y := (1 : ℝ) / (1000 : ℝ))).mul (continuous_patchQuadX L k β z he)
    have he3 : Continuous (fun W => ((5922871 : ℝ) / (8682000 : ℝ)) * patchShellMixedQuad L k β z e W) :=
      (continuous_const (y := (5922871 : ℝ) / (8682000 : ℝ))).mul
        (continuous_patchShellMixedQuad L k β z he)
    have he12 : Continuous (fun W =>
        (patchOpX L k β z e W) ^ 2 + ((1 : ℝ) / (1000 : ℝ)) * patchQuadX L k β z e W) :=
      he1.add he2
    change regionGibbsProject Rz β
        (fun W =>
          ((patchOpX L k β z e W) ^ 2 + ((1 : ℝ) / (1000 : ℝ)) * patchQuadX L k β z e W) +
            ((5922871 : ℝ) / (8682000 : ℝ)) * patchShellMixedQuad L k β z e W) U ≤ _
    rw [regionGibbsProject_add Rz β
        (f := fun W => (patchOpX L k β z e W) ^ 2 + ((1 : ℝ) / (1000 : ℝ)) * patchQuadX L k β z e W)
        (g := fun W => ((5922871 : ℝ) / (8682000 : ℝ)) * patchShellMixedQuad L k β z e W)
        he12 he3 U,
      regionGibbsProject_add Rz β
        (f := fun W => (patchOpX L k β z e W) ^ 2)
        (g := fun W => ((1 : ℝ) / (1000 : ℝ)) * patchQuadX L k β z e W)
        he1 he2 U,
      regionGibbsProject_const_mul Rz β ((1 : ℝ) / (1000 : ℝ)) _ U,
      regionGibbsProject_const_mul Rz β ((5922871 : ℝ) / (8682000 : ℝ)) _ U]
    have b1 := regionGibbsProject_sq_patchOpX_le_sq_weightSum_mul_sq β z he U
    have b2 := regionGibbsProject_patchQuadX_le_weightSum_mul_sq β z he U
    have b3 := regionGibbsProject_patchShellMixedQuad_le_weightSum_mul_sq β z he U
    linarith
  have hRHS_f_ge :
      (1 - τ) * regionGibbsProject Rz β (rhsFn h) U -
          ((1 - τ) / τ) *
            ((activeWeightSumW z) ^ 2 + ((1 : ℝ) / 1000) * activeWeightSumW z +
              ((5922871 : ℝ) / 8682000) * shellMixedWeightSum z) *
            regionGibbsProject Rz β (fun U' => (e U') ^ 2) U ≤
        regionGibbsProject Rz β (rhsFn f) U := by
    have hch := hrhs_cont hh
    have hce := hrhs_cont he
    have hmono := regionGibbsProject_mono Rz β
      (f := fun U' => (1 - τ) * rhsFn h U' - ((1 - τ) / τ) * rhsFn e U')
      (g := rhsFn f)
      ((continuous_const.mul hch).sub (continuous_const.mul hce))
      (hrhs_cont hf) U fun v => hRHS_pt _
    rw [regionGibbsProject_sub Rz β
        (f := fun U' => (1 - τ) * rhsFn h U')
        (g := fun U' => ((1 - τ) / τ) * rhsFn e U')
        (continuous_const.mul hch) (continuous_const.mul hce) U,
      regionGibbsProject_const_mul Rz β (1 - τ) _ U,
      regionGibbsProject_const_mul Rz β ((1 - τ) / τ) _ U] at hmono
    have hcoeff_nn : 0 ≤ (1 - τ) / τ := div_nonneg (le_of_lt h1mτ) (le_of_lt hτ_pos)
    have hmul_e := mul_le_mul_of_nonneg_left hRHS_e_le hcoeff_nn
    linarith
  -- 3) Combine `hh_coerc`, `herr`, and `hmz` cleanly step by step
  have hYh_nn : 0 ≤ regionGibbsProject Rz β (patchQuadY L k β z h) U :=
    regionGibbsProject_nonneg Rz β U fun _ => patchQuadY_nonneg L k β z h _
  have hθ_mul : (1 + τ) * θ ≤ (1 - τ) * θ' := by
    have hdiv := mul_le_mul_of_nonneg_left hθ' (le_of_lt h1mτ)
    have hne : 1 - τ ≠ 0 := ne_of_gt h1mτ
    have hsimp : (1 - τ) * (((1 + τ) / (1 - τ)) * θ) = (1 + τ) * θ := by
      field_simp [hne]
    linarith
  have hgal_nn : 0 ≤ galerkinPatchShellErrorFactor z θ τ := by
    unfold galerkinPatchShellErrorFactor
    have hc1 : 0 ≤ (1 - τ) / τ := div_nonneg (le_of_lt h1mτ) (le_of_lt hτ_pos)
    have hc2 : 0 ≤ (1 + τ) / τ := div_nonneg (by linarith) (le_of_lt hτ_pos)
    have hw1 := activeWeightSumW_nonneg z
    have hw2 := activeWeightSumY_nonneg z
    have hw3 := shellMixedWeightSum_nonneg z
    positivity
  have herr_gal :
      galerkinPatchShellErrorFactor z θ τ *
          regionGibbsProject Rz β (fun U' => (e U') ^ 2) U ≤
        (1 - τ) * ε * V_h := by
    have h1 := mul_le_mul_of_nonneg_left herr hgal_nn
    have h2 := mul_le_mul_of_nonneg_right hmz hV_nn
    linarith
  have h1mτ_coerc :
      (1 - τ) * θ' * regionGibbsProject Rz β (patchQuadY L k β z h) U + (1 - τ) * ε * V_h ≤
        (1 - τ) * regionGibbsProject Rz β (rhsFn h) U := by
    have hm := mul_le_mul_of_nonneg_left hh_coerc (le_of_lt h1mτ)
    linarith
  have hθ_Yh :
      θ * (1 + τ) * regionGibbsProject Rz β (patchQuadY L k β z h) U ≤
        (1 - τ) * θ' * regionGibbsProject Rz β (patchQuadY L k β z h) U := by
    have hm := mul_le_mul_of_nonneg_right hθ_mul hYh_nn
    linarith
  have hθ_Yf :
      θ * regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        θ * (1 + τ) * regionGibbsProject Rz β (patchQuadY L k β z h) U +
          ((1 + τ) / τ) * θ * activeWeightSumY z *
            regionGibbsProject Rz β (fun U' => (e U') ^ 2) U := by
    have hm := mul_le_mul_of_nonneg_left hY_Rz hθ_nn
    linarith
  unfold galerkinPatchShellErrorFactor at herr_gal
  change θ * regionGibbsProject Rz β (patchQuadY L k β z f) U ≤ regionGibbsProject Rz β (rhsFn f) U
  linarith

theorem hasJointPatchShellCoercivity_of_boundaryReduced_galerkin_margin
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ ν : Fin 4, 20 * k ν ≤ L ν)
    {β θ θ' τ δ ε : ℝ}
    (hθ_nn : 0 ≤ θ) (hθ_le : θ ≤ (66 : ℝ) / 1000)
    (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hθ' : ((1 + τ) / (1 - τ)) * θ ≤ θ')
    (happrox : ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ),
      Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      (∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, e ∉ patchDiscardedInteriorLinks L k z → U₁ e = U₂ e) → f U₁ = f U₂) →
      ∀ U : GaugeConfig N L,
        galerkinPatchShellErrorFactor z θ τ * δ ^ 2 ≤ (1 - τ) * ε ∧
        ∃ (h : GaugeConfig N L → ℝ) (V_h : ℝ),
          Continuous h ∧ 0 ≤ V_h ∧
          regionGibbsProject (patchShellLinks L k z) β (fun U' => (f U' - h U') ^ 2) U ≤
            δ ^ 2 * V_h ∧
          θ' * regionGibbsProject (patchShellLinks L k z) β (patchQuadY L k β z h) U + ε * V_h ≤
            regionGibbsProject (patchShellLinks L k z) β
              (fun U' =>
                (patchOpX L k β z h U') ^ 2 +
                  ((1 : ℝ) / 1000) * patchQuadX L k β z h U' +
                  ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z h U') U) :
    HasJointPatchShellCoercivity N L k β θ := by
  rw [hasJointPatchShellCoercivity_iff_boundaryReduced hscale β hθ_le]
  have hm0 : galerkinPatchShellErrorFactor (k := k) (0 : BlockGrid4D k) θ τ * δ ^ 2 ≤ (1 - τ) * ε :=
    (happrox 0 (fun _ => 0) continuous_const (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => 1)).1
  exact hasBoundaryReducedJointPatchShellCoercivity_of_galerkin_margin
    hθ_nn hτ_pos hτ_lt hθ' hm0 happrox

/-! ## Section 4: Exact Fubini–Hoeffding–Lehmann Quadrant-Dependence Representation, Weak-Correlation `PQD` Lower Bound for `(U)`, & Grand Unified Continuum Master Bridge -/

private theorem wExp_const_m60 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β c : ℝ) :
    wilsonExpectation N L β (fun _ => c) = c := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun _ => c) U₀,
    regionGibbsProject_const Finset.univ β c U₀]

private theorem wExp_const_mul_m60 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β c : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => c * f U) = c * wilsonExpectation N L β f := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun U => c * f U) U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β f U₀,
    regionGibbsProject_const_mul Finset.univ β c f U₀]

private theorem wExp_add_m60 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => f U + g U) =
      wilsonExpectation N L β f + wilsonExpectation N L β g := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun U => f U + g U) U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β f U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β g U₀,
    regionGibbsProject_add Finset.univ β hf hg U₀]

private theorem wExp_sub_m60 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => f U - g U) =
      wilsonExpectation N L β f - wilsonExpectation N L β g :=
  wilsonExpectation_sub_cont β hf hg

private theorem wExp_mono_m60 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ U, f U ≤ g U) :
    wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β f U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β g U₀]
  exact regionGibbsProject_mono Finset.univ β hf hg U₀ fun _ => hle _

/-- **Fubini Interchange for Normalized 4D `SU(N)` Wilson Expectations**:
for every jointly continuous `Φ : GaugeConfig N L × GaugeConfig N L → ℝ`,
`𝔼_U[𝔼_V[Φ(U, V)]] = 𝔼_V[𝔼_U[Φ(U, V)]]`. -/
theorem wilsonExpectation_swap
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (Φ : GaugeConfig N L → GaugeConfig N L → ℝ)
    (hΦ : Continuous (fun p : GaugeConfig N L × GaugeConfig N L => Φ p.1 p.2)) :
    wilsonExpectation N L β (fun U => wilsonExpectation N L β (fun V => Φ U V)) =
      wilsonExpectation N L β (fun V => wilsonExpectation N L β (fun U => Φ U V)) := by
  let μ := configHaar N L
  let Z := partitionFunction N L β
  let Ψ : GaugeConfig N L → GaugeConfig N L → ℝ :=
    fun U V => Φ U V * boltzmannWeight β V * boltzmannWeight β U
  have hΨ_cont : Continuous (fun p : GaugeConfig N L × GaugeConfig N L => Ψ p.1 p.2) :=
    (hΦ.mul ((continuous_boltzmannWeight β).comp continuous_snd)).mul
      ((continuous_boltzmannWeight β).comp continuous_fst)
  have hint : Integrable (fun p : GaugeConfig N L × GaugeConfig N L => Ψ p.1 p.2) (μ.prod μ) :=
    hΨ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs :
      wilsonExpectation N L β (fun U => wilsonExpectation N L β (fun V => Φ U V)) =
        (Z⁻¹ * ∫ U, (∫ V, Ψ U V ∂μ) ∂μ) / Z := by
    unfold wilsonExpectation
    change (∫ U, ((∫ V, Φ U V * boltzmannWeight β V ∂μ) / Z) * boltzmannWeight β U ∂μ) / Z = _
    congr 1
    have hpt : ∀ U : GaugeConfig N L,
        ((∫ V, Φ U V * boltzmannWeight β V ∂μ) / Z) * boltzmannWeight β U =
          Z⁻¹ * ∫ V, Ψ U V ∂μ := by
      intro U
      have hmul :
          (∫ V, Φ U V * boltzmannWeight β V ∂μ) * boltzmannWeight β U =
            ∫ V, Ψ U V ∂μ := by
        dsimp only [Ψ]
        exact (integral_mul_const (boltzmannWeight β U)
          (fun V => Φ U V * boltzmannWeight β V)).symm
      rw [div_eq_mul_inv, mul_right_comm, hmul]
      ring
    simp_rw [hpt]
    exact integral_const_mul Z⁻¹ _
  have hrhs :
      wilsonExpectation N L β (fun V => wilsonExpectation N L β (fun U => Φ U V)) =
        (Z⁻¹ * ∫ V, (∫ U, Ψ U V ∂μ) ∂μ) / Z := by
    unfold wilsonExpectation
    change (∫ V, ((∫ U, Φ U V * boltzmannWeight β U ∂μ) / Z) * boltzmannWeight β V ∂μ) / Z = _
    congr 1
    have hpt : ∀ V : GaugeConfig N L,
        ((∫ U, Φ U V * boltzmannWeight β U ∂μ) / Z) * boltzmannWeight β V =
          Z⁻¹ * ∫ U, Ψ U V ∂μ := by
      intro V
      have hmul :
          (∫ U, Φ U V * boltzmannWeight β U ∂μ) * boltzmannWeight β V =
            ∫ U, Ψ U V ∂μ := by
        have hcomm : (fun U => (Φ U V * boltzmannWeight β U) * boltzmannWeight β V) =
            (fun U => Ψ U V) := by
          funext U; dsimp only [Ψ]; ring
        rw [← integral_mul_const (boltzmannWeight β V) (fun U => Φ U V * boltzmannWeight β U),
          hcomm]
      rw [div_eq_mul_inv, mul_right_comm, hmul]
      ring
    simp_rw [hpt]
    exact integral_const_mul Z⁻¹ _
  rw [hlhs, hrhs]
  have hswap :
      (∫ U, (∫ V, Ψ U V ∂μ) ∂μ) = ∫ V, (∫ U, Ψ U V ∂μ) ∂μ := by
    rw [← integral_prod (fun p : GaugeConfig N L × GaugeConfig N L => Ψ p.1 p.2) hint,
      integral_prod_symm (fun p : GaugeConfig N L × GaugeConfig N L => Ψ p.1 p.2) hint]
  rw [hswap]

/-- Reflected-shifted threshold covariance kernel
`Cov_U(K_ε(Y(Θ U) - s), K_ε(Y(T^τ U) - t))` appearing in the Hoeffding–Lehmann quadrant-dependence
expansion of `osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y) τ`. -/
noncomputable def thresholdReflectedShiftedCov
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β ε : ℝ) (Y : GaugeConfig N L → ℝ) (τ : ℕ) (s t : ℝ) : ℝ :=
  wilsonExpectation N L β
      (fun U =>
        smoothRankKernel ε (Y (siteReflectConfig U) - s) *
          smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - t)) -
    wilsonExpectation N L β (fun U => smoothRankKernel ε (Y (siteReflectConfig U) - s)) *
      wilsonExpectation N L β
        (fun U => smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - t))

private theorem continuous_wExp_smoothRankKernel_single_m60
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {A : GaugeConfig N L → ℝ} (hA : Continuous A) :
    Continuous (fun s : ℝ => wilsonExpectation N L β (fun U => smoothRankKernel ε (A U - s))) := by
  rw [Metric.continuous_iff]
  intro s δ hδ
  refine ⟨δ * ε, mul_pos hδ hε, fun s' hs' => ?_⟩
  rw [Real.dist_eq] at hs' ⊢
  have hc1 : Continuous (fun U : GaugeConfig N L => smoothRankKernel ε (A U - s')) :=
    (continuous_smoothRankKernel_pair ε).comp (hA.prodMk continuous_const)
  have hc2 : Continuous (fun U : GaugeConfig N L => smoothRankKernel ε (A U - s)) :=
    (continuous_smoothRankKernel_pair ε).comp (hA.prodMk continuous_const)
  rw [← wExp_sub_m60 β hc1 hc2]
  have hpt : ∀ U : GaugeConfig N L,
      |smoothRankKernel ε (A U - s') - smoothRankKernel ε (A U - s)| ≤ |s' - s| / ε := by
    intro U
    have hd := abs_smoothRankKernel_sub_le (a := A U - s') (b := A U - s) hε
    have heq : (A U - s') - (A U - s) = -(s' - s) := by ring
    rw [heq, abs_neg] at hd
    exact hd
  have hup :
      wilsonExpectation N L β
          (fun U => smoothRankKernel ε (A U - s') - smoothRankKernel ε (A U - s)) ≤
        |s' - s| / ε := by
    rw [← wExp_const_m60 (N := N) (L := L) β (|s' - s| / ε)]
    exact wExp_mono_m60 β (hc1.sub hc2) continuous_const fun U => (abs_le.mp (hpt U)).2
  have hlo :
      -(|s' - s| / ε) ≤
        wilsonExpectation N L β
          (fun U => smoothRankKernel ε (A U - s') - smoothRankKernel ε (A U - s)) := by
    rw [← wExp_const_m60 (N := N) (L := L) β (-(|s' - s| / ε))]
    exact wExp_mono_m60 β continuous_const (hc1.sub hc2) fun U => (abs_le.mp (hpt U)).1
  have habs :
      |wilsonExpectation N L β
          (fun U => smoothRankKernel ε (A U - s') - smoothRankKernel ε (A U - s))| ≤
        |s' - s| / ε :=
    abs_le.mpr ⟨hlo, hup⟩
  have hlt : |s' - s| / ε < δ := (div_lt_iff₀ hε).mpr hs'
  exact lt_of_le_of_lt habs hlt

private theorem continuous_wExp_smoothRankKernel_prod_m60
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {A B : GaugeConfig N L → ℝ} (hA : Continuous A) (hB : Continuous B) :
    Continuous
      (fun p : ℝ × ℝ =>
        wilsonExpectation N L β
          (fun U => smoothRankKernel ε (A U - p.1) * smoothRankKernel ε (B U - p.2))) := by
  rw [Metric.continuous_iff]
  intro p δ hδ
  refine ⟨δ * ε / 2, div_pos (mul_pos hδ hε) zero_lt_two, fun p' hp' => ?_⟩
  rw [Real.dist_eq]
  have hd1 : |p'.1 - p.1| < δ * ε / 2 :=
    lt_of_le_of_lt (le_max_left |p'.1 - p.1| |p'.2 - p.2|) hp'
  have hd2 : |p'.2 - p.2| < δ * ε / 2 :=
    lt_of_le_of_lt (le_max_right |p'.1 - p.1| |p'.2 - p.2|) hp'
  have hc1 : Continuous (fun U : GaugeConfig N L =>
      smoothRankKernel ε (A U - p'.1) * smoothRankKernel ε (B U - p'.2)) :=
    ((continuous_smoothRankKernel_pair ε).comp (hA.prodMk continuous_const)).mul
      ((continuous_smoothRankKernel_pair ε).comp (hB.prodMk continuous_const))
  have hc2 : Continuous (fun U : GaugeConfig N L =>
      smoothRankKernel ε (A U - p.1) * smoothRankKernel ε (B U - p.2)) :=
    ((continuous_smoothRankKernel_pair ε).comp (hA.prodMk continuous_const)).mul
      ((continuous_smoothRankKernel_pair ε).comp (hB.prodMk continuous_const))
  rw [← wExp_sub_m60 β hc1 hc2]
  set Bnd := (|p'.1 - p.1| + |p'.2 - p.2|) / ε
  have hpt : ∀ U : GaugeConfig N L,
      |smoothRankKernel ε (A U - p'.1) * smoothRankKernel ε (B U - p'.2) -
        smoothRankKernel ε (A U - p.1) * smoothRankKernel ε (B U - p.2)| ≤ Bnd := by
    intro U
    set a₁ := smoothRankKernel ε (A U - p'.1)
    set a₂ := smoothRankKernel ε (A U - p.1)
    set b₁ := smoothRankKernel ε (B U - p'.2)
    set b₂ := smoothRankKernel ε (B U - p.2)
    have hb1 : |b₁| ≤ 1 := abs_smoothRankKernel_le_one ε _
    have ha2 : |a₂| ≤ 1 := abs_smoothRankKernel_le_one ε _
    have hda : |a₁ - a₂| ≤ |p'.1 - p.1| / ε := by
      have hd := abs_smoothRankKernel_sub_le (a := A U - p'.1) (b := A U - p.1) hε
      have heq : (A U - p'.1) - (A U - p.1) = -(p'.1 - p.1) := by ring
      rw [heq, abs_neg] at hd; exact hd
    have hdb : |b₁ - b₂| ≤ |p'.2 - p.2| / ε := by
      have hd := abs_smoothRankKernel_sub_le (a := B U - p'.2) (b := B U - p.2) hε
      have heq : (B U - p'.2) - (B U - p.2) = -(p'.2 - p.2) := by ring
      rw [heq, abs_neg] at hd; exact hd
    have hsplit : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
    calc
      |a₁ * b₁ - a₂ * b₂|
          = |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| := by rw [hsplit]
      _ ≤ |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
      _ = |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by rw [abs_mul, abs_mul]
      _ ≤ |a₁ - a₂| * 1 + 1 * |b₁ - b₂| :=
            add_le_add
              (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right ha2 (abs_nonneg _))
      _ ≤ |p'.1 - p.1| / ε + |p'.2 - p.2| / ε := by
            nlinarith [hda, hdb]
      _ = Bnd := by simp only [Bnd]; ring
  have hup :
      wilsonExpectation N L β
          (fun U =>
            smoothRankKernel ε (A U - p'.1) * smoothRankKernel ε (B U - p'.2) -
              smoothRankKernel ε (A U - p.1) * smoothRankKernel ε (B U - p.2)) ≤ Bnd := by
    rw [← wExp_const_m60 (N := N) (L := L) β Bnd]
    exact wExp_mono_m60 β (hc1.sub hc2) continuous_const fun U => (abs_le.mp (hpt U)).2
  have hlo :
      -Bnd ≤
        wilsonExpectation N L β
          (fun U =>
            smoothRankKernel ε (A U - p'.1) * smoothRankKernel ε (B U - p'.2) -
              smoothRankKernel ε (A U - p.1) * smoothRankKernel ε (B U - p.2)) := by
    rw [← wExp_const_m60 (N := N) (L := L) β (-Bnd)]
    exact wExp_mono_m60 β continuous_const (hc1.sub hc2) fun U => (abs_le.mp (hpt U)).1
  have habs :
      |wilsonExpectation N L β
          (fun U =>
            smoothRankKernel ε (A U - p'.1) * smoothRankKernel ε (B U - p'.2) -
              smoothRankKernel ε (A U - p.1) * smoothRankKernel ε (B U - p.2))| ≤ Bnd :=
    abs_le.mpr ⟨hlo, hup⟩
  have hBnd_lt : Bnd < δ := by
    have hsum : |p'.1 - p.1| + |p'.2 - p.2| < δ * ε := by linarith
    exact (div_lt_iff₀ hε).mpr hsum
  exact lt_of_le_of_lt habs hBnd_lt

theorem continuous_thresholdReflectedShiftedCov_pair
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) (τ : ℕ) :
    Continuous (fun p : ℝ × ℝ => thresholdReflectedShiftedCov N L β ε Y τ p.1 p.2) := by
  unfold thresholdReflectedShiftedCov
  have hA : Continuous (fun U : GaugeConfig N L => Y (siteReflectConfig U)) :=
    hY.comp continuous_siteReflectConfig
  have hB : Continuous (fun U : GaugeConfig N L => Y (timeShiftConfig (τ : ZMod (L 0)) U)) :=
    hY.comp (continuous_timeShiftConfig _)
  exact (continuous_wExp_smoothRankKernel_prod_m60 β hε hA hB).sub
    (((continuous_wExp_smoothRankKernel_single_m60 β hε hA).comp continuous_fst).mul
      ((continuous_wExp_smoothRankKernel_single_m60 β hε hB).comp continuous_snd))

/-- **Exact Hoeffding–Lehmann Quadrant-Dependence Representation of `(U)`**:
For every `N, L, β`, `ε > 0`, continuous `Y`, and time shift `τ`,
`osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y) τ =
  3 · 𝔼_{V₁}[𝔼_{V₂}[thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂)]]`. -/
theorem osCorrelator_smoothedMarginalRankWitness_eq_hoeffding_covariance
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) (τ : ℕ) :
    osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y) τ =
      3 *
        wilsonExpectation N L β
          (fun V₁ =>
            wilsonExpectation N L β
              (fun V₂ => thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂))) := by
  rw [osCorrelator_smoothedMarginalRankWitness_eq_expectation β ε hY τ]
  have hA : Continuous (fun U : GaugeConfig N L => Y (siteReflectConfig U)) :=
    hY.comp continuous_siteReflectConfig
  have hB : Continuous (fun U : GaugeConfig N L => Y (timeShiftConfig (τ : ZMod (L 0)) U)) :=
    hY.comp (continuous_timeShiftConfig _)
  -- 1) Rewrite `F(Θ U) * F(T^τ U)` as `3 * 𝔼_{V₁}[𝔼_{V₂}[K_ε(Y(Θ U) - Y V₁) * K_ε(Y(T^τ U) - Y V₂)]]`
  have hpt_U : ∀ U : GaugeConfig N L,
      smoothedMarginalRankWitness N L β ε Y (siteReflectConfig U) *
          smoothedMarginalRankWitness N L β ε Y (timeShiftConfig (τ : ZMod (L 0)) U) =
        (3 : ℝ) *
          wilsonExpectation N L β
            (fun V₁ =>
              wilsonExpectation N L β
                (fun V₂ =>
                  smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                    smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))) := by
    intro U
    unfold smoothedMarginalRankWitness
    set I₁ := wilsonExpectation N L β (fun V₁ => smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁))
    set I₂ := wilsonExpectation N L β
      (fun V₂ => smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))
    have hinner :
        wilsonExpectation N L β
            (fun V₁ =>
              wilsonExpectation N L β
                (fun V₂ =>
                  smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                    smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))) =
          I₁ * I₂ := by
      have hpull2 : ∀ V₁ : GaugeConfig N L,
          wilsonExpectation N L β
              (fun V₂ =>
                smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                  smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)) =
            smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) * I₂ := by
        intro V₁
        exact wExp_const_mul_m60 β (smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁)) _
      simp_rw [hpull2]
      have hcomm :
          (fun V₁ : GaugeConfig N L =>
            smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) * I₂) =
          (fun V₁ : GaugeConfig N L =>
            I₂ * smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁)) := by
        funext V₁; ring
      rw [hcomm, wExp_const_mul_m60 β I₂ _]
      ring
    rw [hinner]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) :=
      Real.mul_self_sqrt (by norm_num)
    calc
      (Real.sqrt 3 * I₁) * (Real.sqrt 3 * I₂)
          = (Real.sqrt 3 * Real.sqrt 3) * (I₁ * I₂) := by ring
      _ = 3 * (I₁ * I₂) := by rw [hsq3]
  simp_rw [hpt_U]
  rw [wExp_const_mul_m60 β 3 _]
  congr 1
  -- 2) Apply Fubini (`wilsonExpectation_swap`) twice to move `U` inside `(V₁, V₂)`
  let G : GaugeConfig N L → GaugeConfig N L → ℝ := fun U V₁ =>
    wilsonExpectation N L β
      (fun V₂ =>
        smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
          smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))
  have hG_eq : ∀ U V₁ : GaugeConfig N L,
      G U V₁ =
        smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
          wilsonExpectation N L β
            (fun V₂ => smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)) := by
    intro U V₁
    exact wExp_const_mul_m60 β (smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁)) _
  have hG_cont : Continuous (fun p : GaugeConfig N L × GaugeConfig N L => G p.1 p.2) := by
    have hrew : (fun p : GaugeConfig N L × GaugeConfig N L => G p.1 p.2) =
        fun p =>
          smoothRankKernel ε (Y (siteReflectConfig p.1) - Y p.2) *
            ((1 / Real.sqrt 3) *
              smoothedMarginalRankWitness N L β ε Y (timeShiftConfig (τ : ZMod (L 0)) p.1)) := by
      funext p
      rw [hG_eq p.1 p.2]
      unfold smoothedMarginalRankWitness
      have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      congr 1
      field_simp [hs3]
    rw [hrew]
    exact ((continuous_smoothRankKernel_pair ε).comp
      ((hA.comp continuous_fst).prodMk (hY.comp continuous_snd))).mul
      (continuous_const.mul
        ((continuous_smoothedMarginalRankWitness β hε hY).comp
          ((continuous_timeShiftConfig _).comp continuous_fst)))
  rw [show (fun U => wilsonExpectation N L β (fun V₁ => G U V₁)) = _ from rfl]
  rw [wilsonExpectation_swap β G hG_cont]
  have hswap_V2 : ∀ V₁ : GaugeConfig N L,
      wilsonExpectation N L β (fun U => G U V₁) =
        wilsonExpectation N L β
          (fun V₂ =>
            wilsonExpectation N L β
              (fun U =>
                smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                  smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))) := by
    intro V₁
    refine wilsonExpectation_swap β
      (fun U V₂ =>
        smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
          smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)) ?_
    exact (((continuous_smoothRankKernel_pair ε).comp
      ((hA.comp continuous_fst).prodMk continuous_const)).mul
      ((continuous_smoothRankKernel_pair ε).comp
        ((hB.comp continuous_fst).prodMk (hY.comp continuous_snd))))
  have hswap_V2_fn :
      (fun V₁ => wilsonExpectation N L β (fun U => G U V₁)) =
        fun V₁ =>
          wilsonExpectation N L β
            (fun V₂ =>
              wilsonExpectation N L β
                (fun U =>
                  smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                    smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))) := by
    funext V₁; exact hswap_V2 V₁
  rw [hswap_V2_fn]
  -- 3) Show the subtracted product-of-means term integrates to `0` over `(V₁, V₂)`
  let μ₁ : GaugeConfig N L → ℝ := fun V₁ =>
    wilsonExpectation N L β (fun U => smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁))
  let μ₂ : GaugeConfig N L → ℝ := fun V₂ =>
    wilsonExpectation N L β
      (fun U => smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))
  have hμ₁_cont : Continuous μ₁ :=
    (continuous_wExp_smoothRankKernel_single_m60 β hε hA).comp hY
  have hμ₂_cont : Continuous μ₂ :=
    (continuous_wExp_smoothRankKernel_single_m60 β hε hB).comp hY
  have hEμ₁_zero : wilsonExpectation N L β μ₁ = 0 := by
    have hrefl : ∀ V₁ : GaugeConfig N L,
        μ₁ V₁ = wilsonExpectation N L β (fun U => smoothRankKernel ε (Y U - Y V₁)) := by
      intro V₁
      unfold μ₁
      exact wilsonExpectation_siteReflectConfig β (fun U => smoothRankKernel ε (Y U - Y V₁))
    rw [show μ₁ = fun V₁ => wilsonExpectation N L β (fun U => smoothRankKernel ε (Y U - Y V₁)) from
      funext hrefl]
    rw [wilsonExpectation_swap β
      (fun V₁ U => smoothRankKernel ε (Y U - Y V₁))
      ((continuous_smoothRankKernel_pair ε).comp
        ((hY.comp continuous_snd).prodMk (hY.comp continuous_fst)))]
    have hF_zero := wilsonExpectation_smoothedMarginalRankWitness_eq_zero β ε hY
    unfold smoothedMarginalRankWitness at hF_zero
    rw [wExp_const_mul_m60 β (Real.sqrt 3) _] at hF_zero
    have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    exact (mul_eq_zero.mp hF_zero).resolve_left hs3
  have hcov_rhs :
      wilsonExpectation N L β
          (fun V₁ =>
            wilsonExpectation N L β
              (fun V₂ => thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂))) =
        wilsonExpectation N L β
          (fun V₁ =>
            wilsonExpectation N L β
              (fun V₂ =>
                wilsonExpectation N L β
                  (fun U =>
                    smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                      smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)))) -
          wilsonExpectation N L β μ₁ * wilsonExpectation N L β μ₂ := by
    have hprod_cont : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
        wilsonExpectation N L β
          (fun U =>
            smoothRankKernel ε (Y (siteReflectConfig U) - Y p.1) *
              smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y p.2))) :=
      (continuous_wExp_smoothRankKernel_prod_m60 β hε hA hB).comp
        ((hY.comp continuous_fst).prodMk (hY.comp continuous_snd))
    have hinner_sub : ∀ V₁ : GaugeConfig N L,
        wilsonExpectation N L β
            (fun V₂ => thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂)) =
          wilsonExpectation N L β
              (fun V₂ =>
                wilsonExpectation N L β
                  (fun U =>
                    smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                      smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))) -
            μ₁ V₁ * wilsonExpectation N L β μ₂ := by
      intro V₁
      unfold thresholdReflectedShiftedCov
      have hf_v2 : Continuous (fun V₂ : GaugeConfig N L =>
          wilsonExpectation N L β
            (fun U =>
              smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))) :=
        hprod_cont.comp (continuous_const.prodMk continuous_id)
      rw [wExp_sub_m60 β
        (f := fun V₂ =>
          wilsonExpectation N L β
            (fun U =>
              smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)))
        (g := fun V₂ => μ₁ V₁ * μ₂ V₂)
        hf_v2 (continuous_const.mul hμ₂_cont),
        wExp_const_mul_m60 β (μ₁ V₁) μ₂]
    simp_rw [hinner_sub]
    have hE1_cont : Continuous (fun V₁ : GaugeConfig N L =>
        wilsonExpectation N L β
          (fun V₂ =>
            wilsonExpectation N L β
              (fun U =>
                smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                  smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)))) := by
      -- Direct swap back to `wilsonExpectation N L β (fun U => G U V₁)` for continuity:
      have hback :
          (fun V₁ : GaugeConfig N L =>
            wilsonExpectation N L β
              (fun V₂ =>
                wilsonExpectation N L β
                  (fun U =>
                    smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                      smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)))) =
          fun V₁ => wilsonExpectation N L β (fun U => G U V₁) := by
        funext V₁; exact (hswap_V2 V₁).symm
      rw [hback]
      -- `V₁ ↦ 𝔼_U[G U V₁]` is `(1 / ε)`-Lipschitz in `Y V₁`:
      let f_s : ℝ → ℝ := fun s =>
        wilsonExpectation N L β
          (fun U =>
            smoothRankKernel ε (Y (siteReflectConfig U) - s) *
              ((1 / Real.sqrt 3) *
                smoothedMarginalRankWitness N L β ε Y (timeShiftConfig (τ : ZMod (L 0)) U)))
      have hrew_fs : (fun V₁ => wilsonExpectation N L β (fun U => G U V₁)) = f_s ∘ Y := by
        funext V₁
        dsimp only [f_s, Function.comp]
        congr 1; funext U
        rw [hG_eq U V₁]
        unfold smoothedMarginalRankWitness
        have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        congr 1; field_simp [hs3]
      rw [hrew_fs]
      refine Continuous.comp ?_ hY
      rw [Metric.continuous_iff]
      intro s δ hδ
      refine ⟨δ * ε, mul_pos hδ hε, fun s' hs' => ?_⟩
      rw [Real.dist_eq] at hs' ⊢
      let H : GaugeConfig N L → ℝ := fun U =>
        (1 / Real.sqrt 3) *
          smoothedMarginalRankWitness N L β ε Y (timeShiftConfig (τ : ZMod (L 0)) U)
      have hH_cont : Continuous H :=
        continuous_const.mul
          ((continuous_smoothedMarginalRankWitness β hε hY).comp
            (continuous_timeShiftConfig _))
      have hH_abs : ∀ U, |H U| ≤ 1 := by
        intro U
        dsimp only [H]
        rw [abs_mul, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num)))]
        have hb := abs_smoothedMarginalRankWitness_le_sqrt_three β ε hY
          (timeShiftConfig (τ : ZMod (L 0)) U)
        have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have h1 : (1 / Real.sqrt 3) * Real.sqrt 3 = 1 := by field_simp [hs3]
        calc
          (1 / Real.sqrt 3) * |smoothedMarginalRankWitness N L β ε Y _|
              ≤ (1 / Real.sqrt 3) * Real.sqrt 3 :=
                mul_le_mul_of_nonneg_left hb (by positivity)
          _ = 1 := h1
      have hc1 : Continuous (fun U => smoothRankKernel ε (Y (siteReflectConfig U) - s') * H U) :=
        ((continuous_smoothRankKernel_pair ε).comp (hA.prodMk continuous_const)).mul hH_cont
      have hc2 : Continuous (fun U => smoothRankKernel ε (Y (siteReflectConfig U) - s) * H U) :=
        ((continuous_smoothRankKernel_pair ε).comp (hA.prodMk continuous_const)).mul hH_cont
      dsimp only [f_s]
      change |wilsonExpectation N L β (fun U => smoothRankKernel ε (Y (siteReflectConfig U) - s') * H U) -
        wilsonExpectation N L β (fun U => smoothRankKernel ε (Y (siteReflectConfig U) - s) * H U)| < δ
      rw [← wExp_sub_m60 β hc1 hc2]
      have hpt_s : ∀ U,
          |smoothRankKernel ε (Y (siteReflectConfig U) - s') * H U -
            smoothRankKernel ε (Y (siteReflectConfig U) - s) * H U| ≤ |s' - s| / ε := by
        intro U
        rw [← sub_mul, abs_mul]
        have hd := abs_smoothRankKernel_sub_le
          (a := Y (siteReflectConfig U) - s') (b := Y (siteReflectConfig U) - s) hε
        have heq : (Y (siteReflectConfig U) - s') - (Y (siteReflectConfig U) - s) = -(s' - s) := by
          ring
        rw [heq, abs_neg] at hd
        calc
          |smoothRankKernel ε (Y (siteReflectConfig U) - s') -
              smoothRankKernel ε (Y (siteReflectConfig U) - s)| * |H U|
              ≤ (|s' - s| / ε) * 1 :=
                mul_le_mul hd (hH_abs U) (abs_nonneg _) (div_nonneg (abs_nonneg _) (le_of_lt hε))
          _ = |s' - s| / ε := mul_one _
      have hup :
          wilsonExpectation N L β
              (fun U =>
                smoothRankKernel ε (Y (siteReflectConfig U) - s') * H U -
                  smoothRankKernel ε (Y (siteReflectConfig U) - s) * H U) ≤
            |s' - s| / ε := by
        rw [← wExp_const_m60 (N := N) (L := L) β (|s' - s| / ε)]
        exact wExp_mono_m60 β (hc1.sub hc2) continuous_const fun U => (abs_le.mp (hpt_s U)).2
      have hlo :
          -(|s' - s| / ε) ≤
            wilsonExpectation N L β
              (fun U =>
                smoothRankKernel ε (Y (siteReflectConfig U) - s') * H U -
                  smoothRankKernel ε (Y (siteReflectConfig U) - s) * H U) := by
        rw [← wExp_const_m60 (N := N) (L := L) β (-(|s' - s| / ε))]
        exact wExp_mono_m60 β continuous_const (hc1.sub hc2) fun U => (abs_le.mp (hpt_s U)).1
      exact lt_of_le_of_lt (abs_le.mpr ⟨hlo, hup⟩) ((div_lt_iff₀ hε).mpr hs')
    rw [wExp_sub_m60 β
      (f := fun V₁ =>
        wilsonExpectation N L β
          (fun V₂ =>
            wilsonExpectation N L β
              (fun U =>
                smoothRankKernel ε (Y (siteReflectConfig U) - Y V₁) *
                  smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))))
      (g := fun V₁ => μ₁ V₁ * wilsonExpectation N L β μ₂)
      hE1_cont (hμ₁_cont.mul continuous_const)]
    have hcomm_mul :
        (fun V₁ => μ₁ V₁ * wilsonExpectation N L β μ₂) =
          fun V₁ => wilsonExpectation N L β μ₂ * μ₁ V₁ := by
      funext V₁; ring
    rw [hcomm_mul, wExp_const_mul_m60 β (wilsonExpectation N L β μ₂) μ₁]
    ring
  rw [hcov_rhs, hEμ₁_zero, zero_mul, sub_zero]

/-- **Weak-Correlation Approximate Positive Quadrant Dependence (`PQD`) Lower Bound for `(U)`**:
Unlike naive single-threshold pointwise concordance bounds (which suffer a `-3 (1 - q_conc)`
discordance penalty and turn negative whenever correlation is `< 1/2`), the Hoeffding–Lehmann
quadrant-dependence representation proves that whenever:
1. `thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂) ≥ -η_neg` everywhere (`η_neg ≥ 0`, with
   `η_neg = 0` under exact Positive Quadrant Dependence); and
2. On a continuous quantile-band cutoff `0 ≤ χ ≤ 1` of mass `p_band ≤ 𝔼_β[χ]`,
   `thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂) ≥ c_cov ≥ 0` whenever `χ V₁ > 0` and
   `χ V₂ > 0`,
we have
`3 · p_band² · (c_cov + η_neg) - 3 · η_neg ≤ osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y) τ`
(and hence `3 · p_band² · c_cov - 3 · η_neg ≤ osCorrelator ...`), giving a strictly positive lower
bound for **arbitrarily small** positive correlations `c_cov > 0`! -/
theorem osCorrelator_smoothedMarginalRankWitness_ge_of_approx_pqd
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε η_neg c_cov p_band : ℝ}
    (hε : 0 < ε) (hη_nn : 0 ≤ η_neg) (hc_nn : 0 ≤ c_cov) (hp_nn : 0 ≤ p_band)
    {Y χ : GaugeConfig N L → ℝ} (hY : Continuous Y) (hχ : Continuous χ)
    (hχ_01 : ∀ V, 0 ≤ χ V ∧ χ V ≤ 1)
    (hp_band : p_band ≤ wilsonExpectation N L β χ)
    (τ : ℕ)
    (hpqd_floor : ∀ V₁ V₂ : GaugeConfig N L,
      -η_neg ≤ thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂))
    (hband_cov : ∀ V₁ V₂ : GaugeConfig N L,
      0 < χ V₁ → 0 < χ V₂ →
        c_cov ≤ thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂)) :
    3 * p_band ^ 2 * (c_cov + η_neg) - 3 * η_neg ≤
      osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y) τ := by
  rw [osCorrelator_smoothedMarginalRankWitness_eq_hoeffding_covariance β hε hY τ]
  have hcov_pair_cont : Continuous (fun p : ℝ × ℝ =>
      thresholdReflectedShiftedCov N L β ε Y τ p.1 p.2) :=
    continuous_thresholdReflectedShiftedCov_pair β hε hY τ
  have hpt : ∀ V₁ V₂ : GaugeConfig N L,
      (c_cov + η_neg) * (χ V₁ * χ V₂) - η_neg ≤
        thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂) := by
    intro V₁ V₂
    by_cases h1 : 0 < χ V₁
    · by_cases h2 : 0 < χ V₂
      · have hprod_le : χ V₁ * χ V₂ ≤ 1 := by
          calc
            χ V₁ * χ V₂ ≤ 1 * 1 :=
              mul_le_mul (hχ_01 V₁).2 (hχ_01 V₂).2 (hχ_01 V₂).1 zero_le_one
            _ = 1 := one_mul 1
        have hband := hband_cov V₁ V₂ h1 h2
        nlinarith
      · have hz2 : χ V₂ = 0 := le_antisymm (not_lt.mp h2) (hχ_01 V₂).1
        rw [hz2, mul_zero, mul_zero, zero_sub]
        exact hpqd_floor V₁ V₂
    · have hz1 : χ V₁ = 0 := le_antisymm (not_lt.mp h1) (hχ_01 V₁).1
      rw [hz1, zero_mul, mul_zero, zero_sub]
      exact hpqd_floor V₁ V₂
  have hinner_ge : ∀ V₁ : GaugeConfig N L,
      (c_cov + η_neg) * χ V₁ * wilsonExpectation N L β χ - η_neg ≤
        wilsonExpectation N L β
          (fun V₂ => thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂)) := by
    intro V₁
    have hlow_cont : Continuous (fun V₂ : GaugeConfig N L =>
        (c_cov + η_neg) * (χ V₁ * χ V₂) - η_neg) :=
      (continuous_const.mul (continuous_const.mul hχ)).sub continuous_const
    have hhi_cont : Continuous (fun V₂ : GaugeConfig N L =>
        thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂)) :=
      hcov_pair_cont.comp (continuous_const.prodMk hY)
    have hmono := wExp_mono_m60 β hlow_cont hhi_cont (fun V₂ => hpt V₁ V₂)
    have hlhs :
        wilsonExpectation N L β (fun V₂ => (c_cov + η_neg) * (χ V₁ * χ V₂) - η_neg) =
          (c_cov + η_neg) * χ V₁ * wilsonExpectation N L β χ - η_neg := by
      have hrew : (fun V₂ => (c_cov + η_neg) * (χ V₁ * χ V₂) - η_neg) =
          fun V₂ => ((c_cov + η_neg) * χ V₁) * χ V₂ - η_neg := by
        funext V₂; ring
      rw [hrew, wExp_sub_m60 β
        (f := fun V₂ => ((c_cov + η_neg) * χ V₁) * χ V₂)
        (g := fun _ => η_neg)
        (continuous_const.mul hχ) continuous_const,
        wExp_const_mul_m60 β ((c_cov + η_neg) * χ V₁) χ,
        wExp_const_m60 β η_neg]
    linarith
  -- Outer `V₁` expectation monotonicity
  have houter_hi_cont : Continuous (fun V₁ : GaugeConfig N L =>
      wilsonExpectation N L β
        (fun V₂ => thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂))) := by
    -- Follows from identity `(1/3) * osCorrelator`? No, `V₁` varies! Prove `(2 / ε)`-Lipschitz in `Y V₁`:
    let φ_s : ℝ → ℝ := fun s =>
      wilsonExpectation N L β
        (fun V₂ => thresholdReflectedShiftedCov N L β ε Y τ s (Y V₂))
    have hrew_φ :
        (fun V₁ : GaugeConfig N L =>
          wilsonExpectation N L β
            (fun V₂ => thresholdReflectedShiftedCov N L β ε Y τ (Y V₁) (Y V₂))) =
        φ_s ∘ Y := rfl
    rw [hrew_φ]
    refine Continuous.comp ?_ hY
    rw [Metric.continuous_iff]
    intro s δ hδ
    refine ⟨δ * ε / 2, div_pos (mul_pos hδ hε) zero_lt_two, fun s' hs' => ?_⟩
    rw [Real.dist_eq] at hs' ⊢
    have hc1 : Continuous (fun V₂ : GaugeConfig N L =>
        thresholdReflectedShiftedCov N L β ε Y τ s' (Y V₂)) :=
      hcov_pair_cont.comp (continuous_const.prodMk hY)
    have hc2 : Continuous (fun V₂ : GaugeConfig N L =>
        thresholdReflectedShiftedCov N L β ε Y τ s (Y V₂)) :=
      hcov_pair_cont.comp (continuous_const.prodMk hY)
    dsimp only [φ_s]
    rw [← wExp_sub_m60 β hc1 hc2]
    have hpt_cov : ∀ V₂ : GaugeConfig N L,
        |thresholdReflectedShiftedCov N L β ε Y τ s' (Y V₂) -
          thresholdReflectedShiftedCov N L β ε Y τ s (Y V₂)| ≤ 2 * |s' - s| / ε := by
      intro V₂
      unfold thresholdReflectedShiftedCov
      have hA : Continuous (fun U : GaugeConfig N L => Y (siteReflectConfig U)) :=
        hY.comp continuous_siteReflectConfig
      have hB : Continuous (fun U : GaugeConfig N L => Y (timeShiftConfig (τ : ZMod (L 0)) U)) :=
        hY.comp (continuous_timeShiftConfig _)
      set E1' := wilsonExpectation N L β
        (fun U => smoothRankKernel ε (Y (siteReflectConfig U) - s') *
          smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))
      set E1 := wilsonExpectation N L β
        (fun U => smoothRankKernel ε (Y (siteReflectConfig U) - s) *
          smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))
      set M1' := wilsonExpectation N L β (fun U => smoothRankKernel ε (Y (siteReflectConfig U) - s'))
      set M1 := wilsonExpectation N L β (fun U => smoothRankKernel ε (Y (siteReflectConfig U) - s))
      set M2 := wilsonExpectation N L β
        (fun U => smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂))
      have hE1_diff : |E1' - E1| ≤ |s' - s| / ε := by
        have k1 : Continuous (fun U : GaugeConfig N L =>
            smoothRankKernel ε (Y (siteReflectConfig U) - s') *
              smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)) :=
          ((continuous_smoothRankKernel_pair ε).comp (hA.prodMk continuous_const)).mul
            ((continuous_smoothRankKernel_pair ε).comp (hB.prodMk continuous_const))
        have k2 : Continuous (fun U : GaugeConfig N L =>
            smoothRankKernel ε (Y (siteReflectConfig U) - s) *
              smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)) :=
          ((continuous_smoothRankKernel_pair ε).comp (hA.prodMk continuous_const)).mul
            ((continuous_smoothRankKernel_pair ε).comp (hB.prodMk continuous_const))
        dsimp only [E1', E1]
        rw [← wExp_sub_m60 β k1 k2]
        have hp : ∀ U,
            |smoothRankKernel ε (Y (siteReflectConfig U) - s') *
                smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂) -
              smoothRankKernel ε (Y (siteReflectConfig U) - s) *
                smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)| ≤
              |s' - s| / ε := by
          intro U
          rw [← sub_mul, abs_mul]
          have hd := abs_smoothRankKernel_sub_le
            (a := Y (siteReflectConfig U) - s') (b := Y (siteReflectConfig U) - s) hε
          have heq : (Y (siteReflectConfig U) - s') - (Y (siteReflectConfig U) - s) = -(s' - s) := by
            ring
          rw [heq, abs_neg] at hd
          have hb : |smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)| ≤ 1 :=
            abs_smoothRankKernel_le_one ε _
          calc
            |smoothRankKernel ε (Y (siteReflectConfig U) - s') -
                smoothRankKernel ε (Y (siteReflectConfig U) - s)| *
                |smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)|
                ≤ (|s' - s| / ε) * 1 :=
                  mul_le_mul hd hb (abs_nonneg _) (div_nonneg (abs_nonneg _) (le_of_lt hε))
            _ = |s' - s| / ε := mul_one _
        refine abs_le.mpr ⟨?_, ?_⟩
        · rw [← wExp_const_m60 (N := N) (L := L) β (-(|s' - s| / ε))]
          exact wExp_mono_m60 β continuous_const (k1.sub k2) fun U => (abs_le.mp (hp U)).1
        · rw [← wExp_const_m60 (N := N) (L := L) β (|s' - s| / ε)]
          exact wExp_mono_m60 β (k1.sub k2) continuous_const fun U => (abs_le.mp (hp U)).2
      have hM1_diff : |M1' - M1| ≤ |s' - s| / ε := by
        have k1 : Continuous (fun U : GaugeConfig N L =>
            smoothRankKernel ε (Y (siteReflectConfig U) - s')) :=
          (continuous_smoothRankKernel_pair ε).comp (hA.prodMk continuous_const)
        have k2 : Continuous (fun U : GaugeConfig N L =>
            smoothRankKernel ε (Y (siteReflectConfig U) - s)) :=
          (continuous_smoothRankKernel_pair ε).comp (hA.prodMk continuous_const)
        dsimp only [M1', M1]
        rw [← wExp_sub_m60 β k1 k2]
        have hp : ∀ U,
            |smoothRankKernel ε (Y (siteReflectConfig U) - s') -
              smoothRankKernel ε (Y (siteReflectConfig U) - s)| ≤ |s' - s| / ε := by
          intro U
          have hd := abs_smoothRankKernel_sub_le
            (a := Y (siteReflectConfig U) - s') (b := Y (siteReflectConfig U) - s) hε
          have heq : (Y (siteReflectConfig U) - s') - (Y (siteReflectConfig U) - s) = -(s' - s) := by
            ring
          rw [heq, abs_neg] at hd; exact hd
        refine abs_le.mpr ⟨?_, ?_⟩
        · rw [← wExp_const_m60 (N := N) (L := L) β (-(|s' - s| / ε))]
          exact wExp_mono_m60 β continuous_const (k1.sub k2) fun U => (abs_le.mp (hp U)).1
        · rw [← wExp_const_m60 (N := N) (L := L) β (|s' - s| / ε)]
          exact wExp_mono_m60 β (k1.sub k2) continuous_const fun U => (abs_le.mp (hp U)).2
      have hM2_abs : |M2| ≤ 1 := by
        have kB : Continuous (fun U : GaugeConfig N L =>
            smoothRankKernel ε (Y (timeShiftConfig (τ : ZMod (L 0)) U) - Y V₂)) :=
          (continuous_smoothRankKernel_pair ε).comp (hB.prodMk continuous_const)
        refine abs_le.mpr ⟨?_, ?_⟩
        · rw [← wExp_const_m60 (N := N) (L := L) β (-1)]
          exact wExp_mono_m60 β continuous_const kB fun U =>
            (abs_le.mp (abs_smoothRankKernel_le_one ε _)).1
        · rw [← wExp_const_m60 (N := N) (L := L) β 1]
          exact wExp_mono_m60 β kB continuous_const fun U =>
            (abs_le.mp (abs_smoothRankKernel_le_one ε _)).2
      have hsplit : (E1' - M1' * M2) - (E1 - M1 * M2) = (E1' - E1) - (M1' - M1) * M2 := by ring
      calc
        |(E1' - M1' * M2) - (E1 - M1 * M2)|
            = |(E1' - E1) - (M1' - M1) * M2| := by rw [hsplit]
        _ ≤ |E1' - E1| + |(M1' - M1) * M2| := abs_sub _ _
        _ = |E1' - E1| + |M1' - M1| * |M2| := by rw [abs_mul]
        _ ≤ |s' - s| / ε + (|s' - s| / ε) * 1 :=
              add_le_add hE1_diff (mul_le_mul_of_nonneg_left hM2_abs (abs_nonneg _)) |>.trans
                (by nlinarith [hM1_diff])
        _ = 2 * |s' - s| / ε := by ring
    have hup :
        wilsonExpectation N L β
            (fun V₂ =>
              thresholdReflectedShiftedCov N L β ε Y τ s' (Y V₂) -
                thresholdReflectedShiftedCov N L β ε Y τ s (Y V₂)) ≤
          2 * |s' - s| / ε := by
      rw [← wExp_const_m60 (N := N) (L := L) β (2 * |s' - s| / ε)]
      exact wExp_mono_m60 β (hc1.sub hc2) continuous_const fun V₂ => (abs_le.mp (hpt_cov V₂)).2
    have hlo :
        -(2 * |s' - s| / ε) ≤
          wilsonExpectation N L β
            (fun V₂ =>
              thresholdReflectedShiftedCov N L β ε Y τ s' (Y V₂) -
                thresholdReflectedShiftedCov N L β ε Y τ s (Y V₂)) := by
      rw [← wExp_const_m60 (N := N) (L := L) β (-(2 * |s' - s| / ε))]
      exact wExp_mono_m60 β continuous_const (hc1.sub hc2) fun V₂ => (abs_le.mp (hpt_cov V₂)).1
    have hlt : 2 * |s' - s| / ε < δ := by
      have h2 : 2 * |s' - s| < δ * ε := by linarith
      exact (div_lt_iff₀ hε).mpr h2
    exact lt_of_le_of_lt (abs_le.mpr ⟨hlo, hup⟩) hlt
  have houter_low_cont : Continuous (fun V₁ : GaugeConfig N L =>
      (c_cov + η_neg) * χ V₁ * wilsonExpectation N L β χ - η_neg) :=
    ((continuous_const.mul hχ).mul continuous_const).sub continuous_const
  have houter_mono := wExp_mono_m60 β houter_low_cont houter_hi_cont hinner_ge
  have houter_lhs :
      wilsonExpectation N L β
          (fun V₁ => (c_cov + η_neg) * χ V₁ * wilsonExpectation N L β χ - η_neg) =
        (c_cov + η_neg) * (wilsonExpectation N L β χ) ^ 2 - η_neg := by
    have hrew : (fun V₁ => (c_cov + η_neg) * χ V₁ * wilsonExpectation N L β χ - η_neg) =
        fun V₁ => ((c_cov + η_neg) * wilsonExpectation N L β χ) * χ V₁ - η_neg := by
      funext V₁; ring
    rw [hrew, wExp_sub_m60 β
      (f := fun V₁ => ((c_cov + η_neg) * wilsonExpectation N L β χ) * χ V₁)
      (g := fun _ => η_neg)
      (continuous_const.mul hχ) continuous_const,
      wExp_const_mul_m60 β ((c_cov + η_neg) * wilsonExpectation N L β χ) χ,
      wExp_const_m60 β η_neg]
    ring
  rw [houter_lhs] at houter_mono
  have hsq_ge : p_band ^ 2 ≤ (wilsonExpectation N L β χ) ^ 2 :=
    sq_le_sq' (by linarith) hp_band
  nlinarith

/-- **Grand Unified Continuum 4D `SU(N)` OS Hilbert-Space Mass-Gap Master Bridge via
3D-Boundary-Reduced Hybrid `(First-Order Linear Gap + Lyapunov Shell Healing)` for `(J)` and
Weak-Correlation Approximate Positive Quadrant Dependence (`PQD`) for `(U)`**:
Constructs a non-trivial continuum 4D `SU(N)` Osterwalder–Schrader Hilbert space with positive
mass gap `0 < (-Real.log q_J) / d_blk ≤ m_gap ≤ (-Real.log c_uv) / δ` from:
1. **`(J)` on `O(b³)` 3D block-boundary interfaces**: good-shell first-order linear Poincaré gap
   `g_z(U) ≥ 0` on 3D-boundary-reduced observables + bad-shell Doob–Lyapunov healing drift `φ_z > 0`
   reaching `57 / 1000 ≤ 4 α g_z(U) + 1 / 1000 + shellLyapunovDrift L' k' (βseq k) z (φ_z) U`;
2. **`(U)` via Hoeffding–Lehmann Approximate `PQD`**: global threshold-covariance floor `-η_neg`
   and quantile-band covariance `c_cov` on mass `p_band` with
   `c_uv ≤ 3 p_band² (c_cov + η_neg) - 3 η_neg`. -/
theorem exists_continuum_osQuotient_massGap_of_boundaryReducedHybrid_and_approxPQD
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk c_uv α : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk) (hc_pos : 0 < c_uv)
    {ι : Type*} [Fintype ι] (α₀ : ι)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_hybrid : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        let k' := canonicalBlockGridCount
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2) L'
        (∀ ν : Fin 4, 20 * k' ν ≤ L' ν) ∧
        ∃ (g : BlockGrid4D k' → GaugeConfig N L' → ℝ)
          (φ : BlockGrid4D k' → GaugeConfig N L' → ℝ),
          (∀ z, Continuous (g z)) ∧
          (∀ z U', 0 ≤ g z U') ∧
          (∀ z U₁ U₂,
            (∀ e : Link4D L', e ∉ activePatchLinks L' k' z → U₁ e = U₂ e) → g z U₁ = g z U₂) ∧
          (∀ (z : BlockGrid4D k') (f : GaugeConfig N L' → ℝ),
            Continuous f →
            (∀ (γ : Site4D L' → SUN N) (U' : GaugeConfig N L'), f (gaugeTransform γ U') = f U') →
            (∀ U₁ U₂ : GaugeConfig N L',
              (∀ e : Link4D L', e ∉ patchDiscardedInteriorLinks L' k' z → U₁ e = U₂ e) →
                f U₁ = f U₂) →
            ∀ U' : GaugeConfig N L',
              (g z U') ^ 2 *
                  regionGibbsProject (activePatchLinks L' k' z) (βseq k)
                    (fun W =>
                      (regionGibbsResidual (activePatchLinks L' k' z) (βseq k) f W) ^ 2) U' ≤
                (g z U') *
                  regionGibbsProject (activePatchLinks L' k' z) (βseq k)
                    (patchLinearDiffQuad L' k' (βseq k) z α f) U') ∧
          (∀ z, Continuous (φ z)) ∧
          (∀ z U', 0 < φ z U') ∧
          (∀ z U',
            ((57 : ℝ) / 1000) ≤
              4 * α * g z U' + ((1 : ℝ) / 1000) +
                shellLyapunovDrift L' k' (βseq k) z (φ z) U'))
    (B_int_seq : ∀ k, ι → Finset (Link4D (Lseq k)))
    (B_plaq_seq : ∀ k, ι → Finset (Plaquette4D (Lseq k)))
    (hB_plaq : ∀ k α, ∀ p ∈ B_plaq_seq k α, ∀ e ∈ boundaryFinset p,
      IsClosedPosHalfLink (2 * mseq k) e)
    (dtseq : ℕ → ι → ℝ)
    (Sseq : ℕ → ι → ℕ)
    (p₀_seq : ∀ k, ι → Plaquette4D (Lseq k))
    (hp₀ : ∀ k α, ∀ e ∈ boundaryFinset (p₀_seq k α),
      IsClosedPosHalfLink (2 * mseq k) e)
    (εseq : ℕ → ι → ℝ) (hε_pos : ∀ k α, 0 < εseq k α)
    (η_neg_seq c_cov_seq p_band_seq : ℕ → ℝ)
    (hη_nn : ∀ k, 0 ≤ η_neg_seq k)
    (hc_cov_nn : ∀ k, 0 ≤ c_cov_seq k)
    (hp_band_nn : ∀ k, 0 ≤ p_band_seq k)
    (χseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hχ_cont : ∀ k, Continuous (χseq k))
    (hχ_01 : ∀ k V, 0 ≤ χseq k V ∧ χseq k V ≤ 1)
    (hp_band_mass : ∀ᶠ k in atTop,
      p_band_seq k ≤ wilsonExpectation N (Lseq k) (βseq k) (χseq k))
    (hpqd_floor : ∀ᶠ k in atTop,
      let Yk := openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
        (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)
      ∀ V₁ V₂ : GaugeConfig N (Lseq k),
        -η_neg_seq k ≤
          thresholdReflectedShiftedCov N (Lseq k) (βseq k) (εseq k α₀) Yk (mseq k)
            (Yk V₁) (Yk V₂))
    (hband_cov : ∀ᶠ k in atTop,
      let Yk := openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
        (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)
      ∀ V₁ V₂ : GaugeConfig N (Lseq k),
        0 < χseq k V₁ → 0 < χseq k V₂ →
          c_cov_seq k ≤
            thresholdReflectedShiftedCov N (Lseq k) (βseq k) (εseq k α₀) Yk (mseq k)
              (Yk V₁) (Yk V₂))
    (hpqd_target : ∀ᶠ k in atTop,
      c_uv ≤ 3 * (p_band_seq k) ^ 2 * (c_cov_seq k + η_neg_seq k) - 3 * η_neg_seq k) :
    let q_J : ℝ := jointPatchShellTargetContraction
    let Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ := fun k α' =>
      smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α')
        (openBoxFlowPlaquetteDefect hN (B_int_seq k α') (B_plaq_seq k α')
          (dtseq k α') (Sseq k α') (p₀_seq k α'))
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => Fseq k α₀
      | some α' => Fseq k α'
    c_uv ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B),
        StrictMono φ ∧
        0 < (-Real.log q_J) / d_blk ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        c_uv ^ 2 ≤ Γ none none 0 ∧
        Γ none none 0 ≤ 1 ∧
        c_uv ≤ Γ none none 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        (∀ n : ℕ,
          osQuotientShift hΓ hbd n (osChannelClass hΓ none) ≠ 0 ∧
            c_uv ^ (2 * n + 2) ≤
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd n (osChannelClass hΓ none)) ∧
            c_uv ^ (n + 2) ≤ Γ none none n ∧
            Γ none none n ≤ Real.exp (-((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          (-Real.log q_J) / d_blk ≤ m_gap ∧
            m_gap ≤ (-Real.log c_uv) / δ ∧
            Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap)) ∧
        (∀ Ψ : OSQuotientSpace hΓ,
          0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
        (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
          ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
            Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ) *
              Real.exp (-((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            osQuotientNormSq hΓ Ψ *
              Real.exp (-2 * ((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) := by
  have hmacro_J : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasJointPatchShellCoercivity N L'
          (canonicalBlockGridCount
            (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2) L')
          (βseq k) ((57 : ℝ) / 1000) := by
    rcases hmacro_hybrid with ⟨D_phys, D_time, hDp, hDt, hev⟩
    refine ⟨D_phys, D_time, hDp, hDt, hev.mono fun k hk L' _ M' hM' htime hsp => ?_⟩
    rcases hk L' M' hM' htime hsp with
      ⟨hscale, g, φ, hg_cont, hg_nn, hg_compl, hg_gap, hφ_cont, hφ_pos, hprof⟩
    exact hasJointPatchShellCoercivity_of_boundaryReduced_hybrid_linearGap_and_lyapunov
      hscale (by norm_num) g hg_cont hg_nn hg_compl hg_gap φ hφ_cont hφ_pos hprof
  have hU_witness : ∀ᶠ k in atTop,
      c_uv ≤ osCorrelator N (Lseq k) (βseq k)
        (smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α₀)
          (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
            (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)))
        (mseq k) := by
    filter_upwards [hp_band_mass, hpqd_floor, hband_cov, hpqd_target] with
      k hmass hfloor hband htarget
    have hY_cont : Continuous (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
        (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)) :=
      (isMultiTimePosWindowObservable_openBoxFlowPlaquetteDefect hN
        (B_int_seq k α₀) (B_plaq_seq k α₀) (hB_plaq k α₀) (dtseq k α₀) (Sseq k α₀)
        (p₀_seq k α₀) (hp₀ k α₀)).continuous
    exact le_trans htarget
      (osCorrelator_smoothedMarginalRankWitness_ge_of_approx_pqd
        (βseq k) (hε_pos k α₀) (hη_nn k) (hc_cov_nn k) (hp_band_nn k)
        hY_cont (hχ_cont k) (hχ_01 k) hmass (mseq k) hfloor hband)
  exact exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank
    hN hΛ hδ hd hc_pos α₀ Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    hmacro_J B_int_seq B_plaq_seq hB_plaq dtseq Sseq p₀_seq hp₀ εseq hε_pos hU_witness

end TruthMines.YangMills4DMassGap
