module

public import TruthMines.Core.Geometry.Lorentzian.CoordinatePullback
public import TruthMines.Results.TwistedVacuumC1sCollapse.MeridionalPrecompensation

/-!
# Three-Tier Non-Vacuity, Universal `ν_eq := 0` Regression Refutation, and 4D Vacuum Pullback Witnesses

Formal verification of the non-vacuity and metric-binding foundations for
`Claim.twisted_vacuum_c1s_below_threshold_collapse`:

1. **Universal `ν_eq := 0` Metric-Binding Regression Refutation
   (`twistedSRGluedCollar_no_zero_drift_metric_eq`)**:
   For every differentiability order `N_bg ≥ 12` and outer SR geometry parameters
   `(γ_SR, C_hor, c_twist, c_drift)` (`0 < γ_SR ≤ 1/8`, `1 ≤ C_hor`, `0 < c_twist ≤ C_hor`,
   `0 < c_drift ≤ 16`), defines the explicit twist threshold
   `ε₀ := universalTwistThreshold C_hor c_twist c_drift γ_SR > 0` (`C_hor * ε₀ ≤ c_twist / 4`) and
   proves unconditionally that for **every** active twisted collar
   `bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift` (`bg.IsActivelyTwisted`,
   `bg.ε ≤ ε₀`), no collar `bg0 : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist 0` with
   `bg0.ν_eq = 0` can share the metric `bg0.metric = bg.metric` (with **no** smallness assumption
   required on `bg0.ε`).
2. **General 4D Coordinate Pullback Flatness (`chartRiemann4_eq_zero_of_pullback_const` &
   `chartRicci4_eq_zero_of_pullback_const`)**:
   Proves via `TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel_pullback` and symmetry of
   second partial derivatives (`Coordinate.partial_comm`) that every smooth local pullback of a
   constant invertible symmetric `4 × 4` matrix has identically vanishing `chartRiemann4` and all
   16 components of `chartRicci4 = 0`.
3. **Two-Chart `S²` Double-Null Flat 4D Minkowski Smooth Vacuum Infrastructure
   (`minkowskiDoubleNull_isTwoChartS2SmoothVacuumOn4`, `minkowskiTimeOrient4_isCalibrated`, &
   `minkowskiConstIncomingCone4`)**:
   Proves that `ds² = -4 du dv̂ + (v̂ - u)² roundS2Metric2` is a `C^∞` two-chart `S²` 4D pure-vacuum
   metric (`IsTwoChartS2SmoothVacuumOn4`, all 10 independent components `chartRicci4 = 0`) across
   every open domain `U_uv ⊆ {(u, v̂) : u < v̂}` (covering `bg_mink.domainUV = srGluedConicalDomainUV (-1/2) (1/8)`
   and both interior `{v̂ < 0}` and exterior `{v̂ > 0}` strip regions), equipped with a calibrated
   two-chart time orientation and exact constant-`v̂` incoming null hypersurfaces.
4. **Schwarzschild Interior Double-Null Trapped-Sphere Optical Negativity
   (`schwarzschildDoubleNullExpansions_neg`)**:
   Verifies strict negativity of both future-directed null expansions `θ_out < 0` and `θ_in < 0`
   across `0 < r < 2M` alongside Eddington–Finkelstein lapse invertibility.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Matrix
open scoped ContDiff Topology BigOperators

namespace TruthMines.Results.TwistedVacuumC1sCollapse

open TruthMines.Core.Geometry.Lorentzian

/-! ### 1. Universal `ν_eq := 0` Metric-Binding Regression Refutation -/

/-- Explicit outer-parameter twist threshold `ε₀(C_hor, c_twist, c_drift, γ_SR) > 0` ensuring
`C_hor * ε₀ ≤ c_twist / 4` and separating the `O(γ_SR² ε²)` metric-bound meridional radial shift at
`(u, v̂, X, Y) = (-1/2, 0, 1/2, 1/2)` (`r² = 1/2`) from the `O(ε^{5/2} + bg0.ε^{5/2})` error. -/
def universalTwistThreshold (C_hor c_twist c_drift γ_SR : ℝ) : ℝ :=
  min (c_twist / (4 * C_hor))
    (((c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3))) ^ 2)

/-- Basic positivity and upper bounds of `universalTwistThreshold`. -/
theorem universalTwistThreshold_pos_and_le
    {C_hor c_twist c_drift γ_SR : ℝ}
    (hγ : 0 < γ_SR) (hC : 1 ≤ C_hor) (hct_pos : 0 < c_twist) (hct_le : c_twist ≤ C_hor)
    (hcd_pos : 0 < c_drift) :
    let ε₀ := universalTwistThreshold C_hor c_twist c_drift γ_SR
    0 < ε₀ ∧ C_hor * ε₀ ≤ c_twist / 4 ∧ ε₀ ≤ 1 / 4 := by
  have hC_pos : 0 < C_hor := lt_of_lt_of_le zero_lt_one hC
  have hK_pos : 0 < 8 * C_hor / c_twist := div_pos (by linarith) hct_pos
  have hden_pos : 0 < 512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3) :=
    mul_pos (by linarith) (add_pos zero_lt_one (pow_pos hK_pos 3))
  have hfrac_pos :
      0 < (c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3)) :=
    div_pos (mul_pos hcd_pos (sq_pos_of_pos hγ)) hden_pos
  have h1_pos : 0 < c_twist / (4 * C_hor) := div_pos hct_pos (by linarith)
  have h2_pos :
      0 < ((c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3))) ^ 2 :=
    sq_pos_of_pos hfrac_pos
  have hmin_le1 :
      universalTwistThreshold C_hor c_twist c_drift γ_SR ≤ c_twist / (4 * C_hor) :=
    min_le_left (c_twist / (4 * C_hor))
      (((c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3))) ^ 2)
  have hCle : C_hor * universalTwistThreshold C_hor c_twist c_drift γ_SR ≤ c_twist / 4 := by
    have hm := mul_le_mul_of_nonneg_left hmin_le1 (le_of_lt hC_pos)
    have hsimp : C_hor * (c_twist / (4 * C_hor)) = c_twist / 4 := by
      field_simp [ne_of_gt hC_pos]
    linarith
  have hquarter : universalTwistThreshold C_hor c_twist c_drift γ_SR ≤ 1 / 4 := by
    have hdiv_le : c_twist / (4 * C_hor) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact le_trans hmin_le1 hdiv_le
  exact ⟨lt_min h1_pos h2_pos, hCle, hquarter⟩

/-- Along `H = {v̂ = 0}` where `I_ang = 0` and `I_u = 0`, equality of `srGluedMatrix4` over a
symmetric positive-definite `2 × 2` screen metric forces equality of both `g_ang` and `b_shift`. -/
theorem srGluedMatrix4_horizon_eq_g_ang_b_shift
    {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℝ} {b₁ b₂ : Fin 2 → ℝ}
    (hsym : γ₂.IsSymm) (hdet : 0 < γ₂ 0 0 * γ₂ 1 1 - (γ₂ 0 1) ^ 2)
    (heq : srGluedMatrix4 γ₁ b₁ (fun _ => 0) 0 = srGluedMatrix4 γ₂ b₂ (fun _ => 0) 0) :
    γ₁ = γ₂ ∧ b₁ = b₂ := by
  have h22 := congr_fun (congr_fun heq 2) 2
  have h23 := congr_fun (congr_fun heq 2) 3
  have h32 := congr_fun (congr_fun heq 3) 2
  have h33 := congr_fun (congr_fun heq 3) 3
  have hγ : γ₁ = γ₂ := by
    ext A B
    fin_cases A <;> fin_cases B
    · simpa [srGluedMatrix4] using h22
    · simpa [srGluedMatrix4] using h23
    · simpa [srGluedMatrix4] using h32
    · simpa [srGluedMatrix4] using h33
  rw [hγ] at heq
  have h10 : γ₂ 1 0 = γ₂ 0 1 := by
    have h := congr_fun (congr_fun hsym 0) 1
    simpa [Matrix.transpose_apply] using h
  have h02 : -(γ₂ 0 0 * b₁ 0 + γ₂ 0 1 * b₁ 1) = -(γ₂ 0 0 * b₂ 0 + γ₂ 0 1 * b₂ 1) := by
    simpa [srGluedMatrix4] using congr_fun (congr_fun heq 0) 2
  have h03 : -(γ₂ 1 0 * b₁ 0 + γ₂ 1 1 * b₁ 1) = -(γ₂ 1 0 * b₂ 0 + γ₂ 1 1 * b₂ 1) := by
    simpa [srGluedMatrix4] using congr_fun (congr_fun heq 0) 3
  rw [h10] at h03
  have hdet_ne : γ₂ 0 0 * γ₂ 1 1 - (γ₂ 0 1) ^ 2 ≠ 0 := ne_of_gt hdet
  have hb0_mul : (γ₂ 0 0 * γ₂ 1 1 - (γ₂ 0 1) ^ 2) * (b₁ 0 - b₂ 0) = 0 := by
    linear_combination (-γ₂ 1 1) * h02 + γ₂ 0 1 * h03
  have hb1_mul : (γ₂ 0 0 * γ₂ 1 1 - (γ₂ 0 1) ^ 2) * (b₁ 1 - b₂ 1) = 0 := by
    linear_combination γ₂ 0 1 * h02 + (-γ₂ 0 0) * h03
  have hb0 : b₁ 0 = b₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hb0_mul).resolve_left hdet_ne)
  have hb1 : b₁ 1 = b₂ 1 := sub_eq_zero.mp ((mul_eq_zero.mp hb1_mul).resolve_left hdet_ne)
  refine ⟨hγ, ?_⟩
  ext A
  fin_cases A <;> simp [hb0, hb1]

/-- Decomposition `x ^ (5 / 2) = x ^ 2 * √x` for `0 ≤ x` and bound `(K * x) ^ (5 / 2) ≤ K ^ 3 * x ^ 2 * √x`
for `1 ≤ K`. -/
theorem rpow_five_halves_bound {x y K : ℝ}
    (hx : 0 < x) (hy_nn : 0 ≤ y) (hy_le : y ≤ K * x) (hK : 1 ≤ K) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x ∧
    y ^ ((5 : ℝ) / 2) ≤ K ^ 3 * (x ^ 2 * Real.sqrt x) := by
  have hx_52 : x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
    have hsplit : ((5 : ℝ) / 2) = (2 : ℝ) + (1 : ℝ) / 2 := by norm_num
    rw [hsplit, Real.rpow_add hx, Real.rpow_two, ← Real.sqrt_eq_rpow]
  refine ⟨hx_52, ?_⟩
  have h1 : y ^ ((5 : ℝ) / 2) ≤ (K * x) ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow hy_nn hy_le (by norm_num)
  have h2 : (K * x) ^ ((5 : ℝ) / 2) = K ^ ((5 : ℝ) / 2) * x ^ ((5 : ℝ) / 2) :=
    Real.mul_rpow (by linarith) (le_of_lt hx)
  have hK_le : K ^ ((5 : ℝ) / 2) ≤ K ^ 3 := by
    have hr : K ^ ((5 : ℝ) / 2) ≤ K ^ ((3 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
    simpa [Real.rpow_natCast] using hr
  rw [h2, hx_52] at h1
  have hprod_pos : 0 ≤ x ^ 2 * Real.sqrt x :=
    mul_nonneg (sq_nonneg x) (Real.sqrt_nonneg x)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hK_le hprod_pos)

/-- Pure arithmetic contradiction step for `twistedSRGluedCollar_no_zero_drift_metric_eq`. -/
theorem universalTwistThreshold_contradiction
    {γ_SR C_hor c_twist c_drift ε ε0 ν_eq κ : ℝ}
    (hγ_pos : 0 < γ_SR) (hC : 1 ≤ C_hor)
    (hct_pos : 0 < c_twist) (hct_le : c_twist ≤ C_hor)
    (hcd_pos : 0 < c_drift)
    (hε_pos : 0 < ε) (hε0_nn : 0 ≤ ε0)
    (hε_le : ε ≤ universalTwistThreshold C_hor c_twist c_drift γ_SR)
    (hε0_le : ε0 ≤ (8 * C_hor / c_twist) * ε)
    (hν_lb : c_drift * γ_SR ^ 2 * κ ≤ ν_eq)
    (hκ_lb : (1 / 32 : ℝ) * ε ^ 2 ≤ κ)
    (hnu_tri : (3 / 16 : ℝ) * ν_eq ≤ C_hor * (ε ^ ((5 : ℝ) / 2) + ε0 ^ ((5 : ℝ) / 2))) :
    False := by
  have hC_pos : 0 < C_hor := lt_of_lt_of_le zero_lt_one hC
  have hK_nn : 0 ≤ 8 * C_hor / c_twist := div_nonneg (by linarith) (le_of_lt hct_pos)
  have hK_ge1 : 1 ≤ 8 * C_hor / c_twist := by
    rw [one_le_div hct_pos]
    linarith
  obtain ⟨h_eps52, h_eps0_52⟩ :=
    rpow_five_halves_bound hε_pos hε0_nn hε0_le hK_ge1
  have h1K_pos : 0 < 1 + (8 * C_hor / c_twist) ^ 3 :=
    add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hK_nn 3)
  have hsqrt_eps_le :
      Real.sqrt ε ≤
        (c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3)) := by
    have hmin2 :
        ε ≤ ((c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3))) ^ 2 :=
      le_trans hε_le (min_le_right (c_twist / (4 * C_hor))
        (((c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3))) ^ 2))
    have hpos_rhs :
        0 ≤ (c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3)) :=
      div_nonneg (mul_nonneg (le_of_lt hcd_pos) (sq_nonneg γ_SR))
        (mul_nonneg (by linarith) (le_of_lt h1K_pos))
    calc Real.sqrt ε
        ≤ Real.sqrt (((c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3))) ^ 2) :=
          Real.sqrt_le_sqrt hmin2
      _ = (c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3)) :=
          Real.sqrt_sq hpos_rhs
  have h_ub_total :
      C_hor * (ε ^ ((5 : ℝ) / 2) + ε0 ^ ((5 : ℝ) / 2)) ≤
        (1 / 512 : ℝ) * c_drift * γ_SR ^ 2 * ε ^ 2 := by
    rw [h_eps52]
    have hsum_le :
        ε ^ 2 * Real.sqrt ε + ε0 ^ ((5 : ℝ) / 2) ≤
          ε ^ 2 * Real.sqrt ε + (8 * C_hor / c_twist) ^ 3 * (ε ^ 2 * Real.sqrt ε) := by
      linarith [h_eps0_52]
    have hstep1 :
        C_hor * (ε ^ 2 * Real.sqrt ε + ε0 ^ ((5 : ℝ) / 2)) ≤
          C_hor * (1 + (8 * C_hor / c_twist) ^ 3) * ε ^ 2 * Real.sqrt ε := by
      calc C_hor * (ε ^ 2 * Real.sqrt ε + ε0 ^ ((5 : ℝ) / 2))
          ≤ C_hor * (ε ^ 2 * Real.sqrt ε + (8 * C_hor / c_twist) ^ 3 * (ε ^ 2 * Real.sqrt ε)) :=
            mul_le_mul_of_nonneg_left hsum_le (le_of_lt hC_pos)
        _ = C_hor * (1 + (8 * C_hor / c_twist) ^ 3) * ε ^ 2 * Real.sqrt ε := by ring
    have hcoeff_nn : 0 ≤ C_hor * (1 + (8 * C_hor / c_twist) ^ 3) * ε ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt hC_pos) (le_of_lt h1K_pos)) (sq_nonneg _)
    have hstep2 :
        C_hor * (1 + (8 * C_hor / c_twist) ^ 3) * ε ^ 2 * Real.sqrt ε ≤
          C_hor * (1 + (8 * C_hor / c_twist) ^ 3) * ε ^ 2 *
            ((c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3))) :=
      mul_le_mul_of_nonneg_left hsqrt_eps_le hcoeff_nn
    have hcancel :
        C_hor * (1 + (8 * C_hor / c_twist) ^ 3) * ε ^ 2 *
            ((c_drift * γ_SR ^ 2) / (512 * C_hor * (1 + (8 * C_hor / c_twist) ^ 3))) =
          (1 / 512 : ℝ) * c_drift * γ_SR ^ 2 * ε ^ 2 := by
      have h1K_ne : 1 + (8 * C_hor / c_twist) ^ 3 ≠ 0 := ne_of_gt h1K_pos
      field_simp [ne_of_gt hC_pos, h1K_ne]
    exact le_trans hstep1 (hstep2.trans_eq hcancel)
  have h_lb_total :
      (3 / 512 : ℝ) * c_drift * γ_SR ^ 2 * ε ^ 2 ≤ (3 / 16 : ℝ) * ν_eq := by
    have hcγ_nn : 0 ≤ c_drift * γ_SR ^ 2 := mul_nonneg (le_of_lt hcd_pos) (sq_nonneg γ_SR)
    have hm1 : c_drift * γ_SR ^ 2 * ((1 / 32 : ℝ) * ε ^ 2) ≤ c_drift * γ_SR ^ 2 * κ :=
      mul_le_mul_of_nonneg_left hκ_lb hcγ_nn
    linarith
  have hpos_strict : 0 < c_drift * γ_SR ^ 2 * ε ^ 2 :=
    mul_pos (mul_pos hcd_pos (sq_pos_of_pos hγ_pos)) (sq_pos_of_pos hε_pos)
  linarith

/-- **Universal `ν_eq := 0` Metric-Binding Regression Refutation**:
For **every** active twisted collar `bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift`
with `bg.ε ≤ universalTwistThreshold C_hor c_twist c_drift γ_SR`, no `bg0` with `bg0.ν_eq = 0`
can share `bg.metric` (even if `bg0.ε` is unrestricted a priori). -/
theorem twistedSRGluedCollar_no_zero_drift_metric_eq
    {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift)
    (hact : bg.IsActivelyTwisted)
    (hε_le : bg.ε ≤ universalTwistThreshold C_hor c_twist c_drift γ_SR) :
    ¬ ∃ bg0 : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist 0,
        bg0.ν_eq = 0 ∧ bg0.metric = bg.metric := by
  rintro ⟨bg0, hν0, hmet⟩
  obtain ⟨hct_pos, hcd_pos, hε_pos, _, _, _⟩ := hact
  have hγ_pos : 0 < γ_SR := bg.hγ_bounds.1
  have hγ_ub : γ_SR ≤ 1 / 8 := bg.hγ_bounds.2
  have hC : 1 ≤ C_hor := bg.hC_hor
  have hC_pos : 0 < C_hor := lt_of_lt_of_le zero_lt_one hC
  have hct_le : c_twist ≤ C_hor := bg.hc_twist.2
  obtain ⟨_, _, hε0_quarter⟩ :=
    universalTwistThreshold_pos_and_le hγ_pos hC hct_pos hct_le hcd_pos
  have hε_le1 : bg.ε ≤ 1 := by linarith
  -- Helper: for any (X, Y) in the stereographic disk, bg0.b_shift and bg.b_shift agree at (-1/2, 0, X, Y).
  have hb_eq_at : ∀ (X Y : ℝ), inStereoDisk2 X Y →
      bg0.b_shift false (coord4 (-1 / 2) 0 X Y) = bg.b_shift false (coord4 (-1 / 2) 0 X Y) := by
    intro X Y hdisk
    let x0 := coord4 (-1 / 2) 0 X Y
    have hu_bg : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 - bg.δ_u) 0 := by
      constructor <;> linarith [bg.hδ_u.1]
    have hu_bg0 : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 - bg0.δ_u) 0 := by
      constructor <;> linarith [bg0.hδ_u.1]
    have hx0_dom : x0 ∈ chartDomain4 (srGluedConicalDomainUV bg.c_axis bg.δ_u) := by
      refine ⟨Or.inl ⟨?_, ?_, by simp [x0, coord4]⟩, ?_⟩
      · simpa [x0, coord4] using hu_bg
      · have hca : bg.c_axis ≤ -1 / 4 := bg.hc_axis.2
        simp only [x0, coord4]
        change (0 : ℝ) > bg.c_axis * (-(-1 / 2 : ℝ))
        nlinarith
      · simpa [x0, coord4] using hdisk
    obtain ⟨hI_u, hI_a⟩ := bg.h_horizon_null false (-1 / 2) X Y hu_bg hdisk
    obtain ⟨hI0_u, hI0_a⟩ := bg0.h_horizon_null false (-1 / 2) X Y hu_bg0 hdisk
    have hIa_fn : bg.I_ang false x0 = (fun _ => 0) := by ext A; exact hI_a A
    have hI0a_fn : bg0.I_ang false x0 = (fun _ => 0) := by ext A; exact hI0_a A
    have hmat_eq :
        srGluedMatrix4 (bg0.g_ang false x0) (bg0.b_shift false x0) (fun _ => 0) 0 =
          srGluedMatrix4 (bg.g_ang false x0) (bg.b_shift false x0) (fun _ => 0) 0 := by
      have hm := congr_fun (congr_fun hmet false) x0
      dsimp [TwistedSRGluedCollar4.metric] at hm
      rw [hI0a_fn, hI0_u, hIa_fn, hI_u] at hm
      exact hm
    obtain ⟨hsym, _, hdet⟩ := bg.h_ang_symm_pos false x0 hx0_dom
    exact (srGluedMatrix4_horizon_eq_g_ang_b_shift hsym hdet hmat_eq).2
  -- Step 1: Bound bg0.ε ≤ (8 * C_hor / c_twist) * bg.ε at (X, Y) = (4/5, 2/5) (r² = 4/5 ∈ [2/3, 8/9], r² ≤ 1).
  have hdisk_tw : inStereoDisk2 (4 / 5) (2 / 5) := by unfold inStereoDisk2; norm_num
  have hunit_tw : inClosedUnitDisk2 (4 / 5) (2 / 5) := by unfold inClosedUnitDisk2; norm_num
  have hr_tw_mem : (4 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2 ∈ Set.Icc (2 / 3 : ℝ) (8 / 9 : ℝ) := by
    norm_num
  have hγ_le_tw : γ_SR ^ 2 ≤ (4 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2 := by nlinarith
  have hγ_ub_tw : (4 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2 ≤ 4 - γ_SR ^ 2 := by nlinarith
  have hu_ico : (-1 / 2 : ℝ) ∈ Set.Ico (-1 : ℝ) 0 := by norm_num
  have hv0_bg : |(0 : ℝ)| ≤ (|bg.c_axis| / 2) * (-(-1 / 2 : ℝ)) := by
    have : 0 ≤ |bg.c_axis| := abs_nonneg _
    nlinarith
  have hv0_bg0 : |(0 : ℝ)| ≤ (|bg0.c_axis| / 2) * (-(-1 / 2 : ℝ)) := by
    have : 0 ≤ |bg0.c_axis| := abs_nonneg _
    nlinarith
  have h0_sbg_bg : (|(0 : ℝ)| / (-(-1 / 2 : ℝ))) ^ bg.s_bg = 0 := by
    rw [abs_zero, zero_div, Real.zero_rpow (ne_of_gt bg.hs_bounds.1)]
  have h0_sbg_0 : (|(0 : ℝ)| / (-(-1 / 2 : ℝ))) ^ bg0.s_bg = 0 := by
    rw [abs_zero, zero_div, Real.zero_rpow (ne_of_gt bg0.hs_bounds.1)]
  let x_tw := coord4 (-1 / 2) 0 (4 / 5) (2 / 5)
  let x_rad := coord4 (-1 / 2) 0 (1 / 2) (1 / 2)
  have hdisk_rad : inStereoDisk2 (1 / 2) (1 / 2) := by unfold inStereoDisk2; norm_num
  have hr_rad_lb : 4 * γ_SR ^ 2 ≤ (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 := by nlinarith
  have hb_tw_eq : bg0.b_shift false x_tw = bg.b_shift false x_tw :=
    hb_eq_at (4 / 5) (2 / 5) hdisk_tw
  have hb_rad_eq : bg0.b_shift false x_rad = bg.b_shift false x_rad :=
    hb_eq_at (1 / 2) (1 / 2) hdisk_rad
  have hb_and_rad_bg :
      (∀ A : Fin 2, |(-(-1 / 2 : ℝ)) * bg.b_shift false x_tw A| ≤ 2 * C_hor * bg.ε) ∧
      |(-(-1 / 2 : ℝ)) * ((1 / 2 : ℝ) * bg.b_shift false x_rad 0 +
          (1 / 2 : ℝ) * bg.b_shift false x_rad 1) +
        (bg.ν_eq / 4) * (1 - ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) ^ 2)| ≤
        C_hor * bg.ε ^ ((5 : ℝ) / 2) := by
    obtain ⟨B_bg, _, _, hB_bound, _, _, _, _, _, hhor_bg⟩ := bg.h_kappa_self_similar_horizon
    have h_az_bound :
        ∀ A : Fin 2,
          |(-(-1 / 2 : ℝ)) * bg.b_shift false x_tw A -
              bg.ε * B_bg false ((4 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2) *
                stereoAzimuthVec2 false (4 / 5) (2 / 5) A| ≤
            C_hor * (bg.ε ^ 2 + (|(0 : ℝ)| / (-(-1 / 2 : ℝ))) ^ bg.s_bg) :=
      ((hhor_bg false (-1 / 2) 0 (4 / 5) (2 / 5) hu_ico hv0_bg hdisk_tw).1 hunit_tw).2.2.2.2.2.2.2
        hγ_le_tw
    have h_rad_bg :
        |(-(-1 / 2 : ℝ)) * ((1 / 2 : ℝ) * bg.b_shift false x_rad 0 +
            (1 / 2 : ℝ) * bg.b_shift false x_rad 1) +
          (bg.ν_eq / 4) * (1 - ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) ^ 2)| ≤
          C_hor * (bg.ε ^ ((5 : ℝ) / 2) + (|(0 : ℝ)| / (-(-1 / 2 : ℝ))) ^ bg.s_bg) :=
      (hhor_bg false (-1 / 2) 0 (1 / 2) (1 / 2) hu_ico hv0_bg hdisk_rad).2.2.1 hr_rad_lb
    clear hhor_bg
    rw [h0_sbg_bg, add_zero] at h_rad_bg
    have hB_le : |B_bg false ((4 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2)| ≤ C_hor :=
      hB_bound false _ hγ_le_tw hγ_ub_tw
    refine ⟨fun A => ?_, h_rad_bg⟩
    have hA := h_az_bound A
    rw [h0_sbg_bg, add_zero] at hA
    have hvec_le : |stereoAzimuthVec2 false (4 / 5) (2 / 5) A| ≤ 1 := by
      fin_cases A <;> simp [stereoAzimuthVec2] <;> norm_num
    have hprod_le :
        |bg.ε * B_bg false ((4 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2) *
            stereoAzimuthVec2 false (4 / 5) (2 / 5) A| ≤ C_hor * bg.ε := by
      rw [abs_mul, abs_mul, abs_of_pos hε_pos]
      have h1 : bg.ε * |B_bg false ((4 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2)| ≤ bg.ε * C_hor :=
        mul_le_mul_of_nonneg_left hB_le (le_of_lt hε_pos)
      have h2 :
          (bg.ε * |B_bg false ((4 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2)|) *
              |stereoAzimuthVec2 false (4 / 5) (2 / 5) A| ≤
            (bg.ε * C_hor) * 1 :=
        mul_le_mul h1 hvec_le (abs_nonneg _) (by nlinarith)
      linarith
    have hsub := abs_sub_abs_le_abs_sub
      ((-(-1 / 2 : ℝ)) * bg.b_shift false x_tw A)
      (bg.ε * B_bg false ((4 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2) *
        stereoAzimuthVec2 false (4 / 5) (2 / 5) A)
    have habs_add :
        |(-(-1 / 2 : ℝ)) * bg.b_shift false x_tw A| ≤ C_hor * bg.ε + C_hor * bg.ε ^ 2 := by
      linarith
    have hε2_le : bg.ε ^ 2 ≤ bg.ε := by nlinarith [hε_pos, hε_le1]
    have hCε2_le : C_hor * bg.ε ^ 2 ≤ C_hor * bg.ε :=
      mul_le_mul_of_nonneg_left hε2_le (le_of_lt hC_pos)
    linarith
  have hb_and_rad_0 :
      (c_twist / 2) * bg0.ε ≤
        Real.sqrt (((-(-1 / 2 : ℝ)) * bg.b_shift false x_tw 0) ^ 2 +
          ((-(-1 / 2 : ℝ)) * bg.b_shift false x_tw 1) ^ 2) ∧
      |(-(-1 / 2 : ℝ)) * ((1 / 2 : ℝ) * bg.b_shift false x_rad 0 +
          (1 / 2 : ℝ) * bg.b_shift false x_rad 1) +
        (0 / 4) * (1 - ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) ^ 2)| ≤
        C_hor * bg0.ε ^ ((5 : ℝ) / 2) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hhor_0⟩ := bg0.h_kappa_self_similar_horizon
    have h_tw_lb0 :
        (c_twist / 2) * bg0.ε ≤
          Real.sqrt (((-(-1 / 2 : ℝ)) * bg0.b_shift false x_tw 0) ^ 2 +
            ((-(-1 / 2 : ℝ)) * bg0.b_shift false x_tw 1) ^ 2) :=
      (hhor_0 false (-1 / 2) 0 (4 / 5) (2 / 5) hu_ico hv0_bg0 hdisk_tw).2.1 hr_tw_mem
    have h_rad_0 :
        |(-(-1 / 2 : ℝ)) * ((1 / 2 : ℝ) * bg0.b_shift false x_rad 0 +
            (1 / 2 : ℝ) * bg0.b_shift false x_rad 1) +
          (bg0.ν_eq / 4) * (1 - ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) ^ 2)| ≤
          C_hor * (bg0.ε ^ ((5 : ℝ) / 2) + (|(0 : ℝ)| / (-(-1 / 2 : ℝ))) ^ bg0.s_bg) :=
      (hhor_0 false (-1 / 2) 0 (1 / 2) (1 / 2) hu_ico hv0_bg0 hdisk_rad).2.2.1 hr_rad_lb
    clear hhor_0
    rw [hb_tw_eq] at h_tw_lb0
    rw [hb_rad_eq, hν0, h0_sbg_0, add_zero] at h_rad_0
    exact ⟨h_tw_lb0, h_rad_0⟩
  obtain ⟨hb_comp_ub, h_rad_bg⟩ := hb_and_rad_bg
  obtain ⟨h_tw_lb0, h_rad_0⟩ := hb_and_rad_0
  have hsqrt_ub :
      Real.sqrt (((-(-1 / 2 : ℝ)) * bg.b_shift false x_tw 0) ^ 2 +
          ((-(-1 / 2 : ℝ)) * bg.b_shift false x_tw 1) ^ 2) ≤ 4 * C_hor * bg.ε := by
    have h0 := abs_le.mp (hb_comp_ub 0)
    have h1 := abs_le.mp (hb_comp_ub 1)
    have hsq0 : ((-(-1 / 2 : ℝ)) * bg.b_shift false x_tw 0) ^ 2 ≤ (2 * C_hor * bg.ε) ^ 2 :=
      sq_le_sq' h0.1 h0.2
    have hsq1 : ((-(-1 / 2 : ℝ)) * bg.b_shift false x_tw 1) ^ 2 ≤ (2 * C_hor * bg.ε) ^ 2 :=
      sq_le_sq' h1.1 h1.2
    rw [← Real.sqrt_sq (show 0 ≤ 4 * C_hor * bg.ε by nlinarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hbg0_eps_le : bg0.ε ≤ (8 * C_hor / c_twist) * bg.ε := by
    have hcomb : (c_twist / 2) * bg0.ε ≤ 4 * C_hor * bg.ε := le_trans h_tw_lb0 hsqrt_ub
    have hmul : bg0.ε * c_twist ≤ 8 * C_hor * bg.ε := by linarith
    calc bg0.ε = (bg0.ε * c_twist) / c_twist := by field_simp [ne_of_gt hct_pos]
      _ ≤ (8 * C_hor * bg.ε) / c_twist := div_le_div_of_nonneg_right hmul (le_of_lt hct_pos)
      _ = (8 * C_hor / c_twist) * bg.ε := by ring
  -- Step 2: Compare the meridional radial-shift law at (X, Y) = (1/2, 1/2) (r² = 1/2 ≥ 4 * γ_SR²).
  have hnu_tri :
      (3 / 16 : ℝ) * bg.ν_eq ≤
        C_hor * (bg.ε ^ ((5 : ℝ) / 2) + bg0.ε ^ ((5 : ℝ) / 2)) := by
    have h1' := abs_le.mp h_rad_bg
    have h2' := abs_le.mp h_rad_0
    linarith
  exact universalTwistThreshold_contradiction
    hγ_pos hC hct_pos hct_le hcd_pos hε_pos bg0.hε_nn hε_le hbg0_eps_le
    bg.hν_bounds.1 bg.hκ_bounds.2.2.1 hnu_tri

/-! ### 2. General 4D Coordinate Pullback Flatness (`chartRiemann4 = 0` & `chartRicci4 = 0`) -/

/-- Canonical coordinate projections `π4 i : Vec4 →L[ℝ] ℝ`. -/
def projVec4 (i : Fin 4) : Vec4 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-- Basis expansion `u = ∑ i, projVec4 i u • basisVec4 i` in `Vec4`. -/
theorem vec4_eq_sum_basisVec4 (u : Vec4) :
    u = ∑ i : Fin 4, projVec4 i u • basisVec4 i := by
  ext j
  fin_cases j <;> simp [projVec4, basisVec4, Fin.sum_univ_four]

/-- Directional derivative of a finite sum over `Fin 4`. -/
theorem partialAlong_vec4_sum {f : Fin 4 → Vec4 → ℝ} {x : Vec4}
    (hf : ∀ r : Fin 4, DifferentiableAt ℝ (f r) x) (μ : Fin 4) :
    Coordinate.partialAlong basisVec4 μ (fun z => ∑ r : Fin 4, f r z) x =
      ∑ r : Fin 4, Coordinate.partialAlong basisVec4 μ (f r) x := by
  simp only [Fin.sum_univ_four]
  rw [partialAlong_vec4_add (((hf 0).fun_add (hf 1)).fun_add (hf 2)) (hf 3),
    partialAlong_vec4_add ((hf 0).fun_add (hf 1)) (hf 2),
    partialAlong_vec4_add (hf 0) (hf 1)]

/-- Every smooth local pullback `g z = (J z)ᵀ * G₀ * (J z)` of a constant symmetric invertible
`4 × 4` matrix `G₀` on an open domain `U ⊆ Vec4` with `(g z).det ≠ 0` has identically zero 4D
Riemann curvature (`chartRiemann4 g x a b i j = 0`). -/
theorem chartRiemann4_eq_zero_of_pullback_const
    {U : Set Vec4} (hU : IsOpen U)
    {G₀ : Matrix (Fin 4) (Fin 4) ℝ} (hG_sym : G₀.IsSymm) (hG_det : G₀.det ≠ 0)
    {F : Vec4 → Vec4} (hF : ContDiffOn ℝ ∞ F U)
    {g : Sym2Field4}
    (hpb : ∀ z ∈ U,
      g z = (Coordinate.jacobian basisVec4 projVec4 F z).transpose * G₀ *
        Coordinate.jacobian basisVec4 projVec4 F z)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (a b i j : Fin 4) :
    chartRiemann4 g x a b i j = 0 := by
  let J := Coordinate.jacobian basisVec4 projVec4 F
  let G_const : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun _ => G₀
  have hJ_smooth : ∀ k m : Fin 4, ContDiffOn ℝ ∞ (fun z => J z k m) U := fun k m =>
    (((projVec4 k).contDiff.comp_contDiffOn hF).fderiv_of_isOpen hU (by simp)).clm_apply
      contDiffOn_const
  have hg_smooth : ∀ p q : Fin 4, ContDiffOn ℝ ∞ (fun z => g z p q) U := by
    intro p q
    have hsum :
        ContDiffOn ℝ ∞
          (fun z => ∑ k : Fin 4, ∑ l : Fin 4, G₀ k l * J z k p * J z l q) U :=
      ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
        (contDiffOn_const.mul (hJ_smooth k p)).mul (hJ_smooth l q)
    refine hsum.congr fun z hz => ?_
    rw [hpb z hz, Coordinate.pullback_entry]
  have hΓ_smooth : ∀ r p q : Fin 4,
      ContDiffOn ℝ ∞ (fun z => chartChristoffel4 g z r p q) U :=
    Coordinate.smooth_christoffel basisVec4 hU hg_smooth hdet
  have hΓ_G_zero : ∀ y : Vec4, ∀ k p q : Fin 4,
      Coordinate.christoffel (Coordinate.partialAlong basisVec4) G_const y k p q = 0 := by
    intro y k p q
    unfold Coordinate.christoffel Coordinate.partialAlong
    simp [G_const]
  have hpb_Γ : ∀ z ∈ U, ∀ k p q : Fin 4,
      Coordinate.partialAlong basisVec4 p (fun w => J w k q) z =
        ∑ r : Fin 4, J z k r * chartChristoffel4 g z r p q := by
    intro z hz k p q
    have hcp := Coordinate.christoffel_pullback basisVec4 projVec4 vec4_eq_sum_basisVec4
      hU isOpen_univ hF (mapsTo_univ F U)
      (G := G_const) (fun _ _ => contDiffOn_const) (fun _ _ => hG_sym)
      (g := g) hpb hz (hdet z hz) hG_det k p q
    dsimp [J, chartChristoffel4] at hcp ⊢
    simp [hΓ_G_zero] at hcp
    exact hcp
  have hJ_det : (J x).det ≠ 0 := by
    have hgd := hdet x hx
    rw [hpb x hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hgd
    exact right_ne_zero_of_mul hgd
  -- Prove ((J x).mulVec (fun s => chartRiemann4 g x s b i j)) = 0 and cancel J x:
  suffices hvec : (J x).mulVec (fun s => chartRiemann4 g x s b i j) = 0 by
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (J x)).mpr (isUnit_iff_ne_zero.mpr hJ_det))
    have h0 : (J x).mulVec (fun s => chartRiemann4 g x s b i j) = (J x).mulVec 0 := by
      simpa using hvec
    exact congr_fun (hinj h0) a
  ext k
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
  have hcomm :
      Coordinate.partialAlong basisVec4 i
        (Coordinate.partialAlong basisVec4 j (fun w => J w k b)) x =
      Coordinate.partialAlong basisVec4 j
        (Coordinate.partialAlong basisVec4 i (fun w => J w k b)) x :=
    Coordinate.partial_comm basisVec4 hU (hJ_smooth k b) hx i j
  have hev_j :
      (fun z => Coordinate.partialAlong basisVec4 j (fun w => J w k b) z) =ᶠ[𝓝 x]
        (fun z => ∑ r : Fin 4, J z k r * chartChristoffel4 g z r j b) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hpb_Γ z hz k j b
  have hev_i :
      (fun z => Coordinate.partialAlong basisVec4 i (fun w => J w k b) z) =ᶠ[𝓝 x]
        (fun z => ∑ r : Fin 4, J z k r * chartChristoffel4 g z r i b) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hpb_Γ z hz k i b
  have hJ_diff : ∀ r : Fin 4, DifferentiableAt ℝ (fun z => J z k r) x := fun r =>
    ((hJ_smooth k r).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hΓ_diff : ∀ r p : Fin 4,
      DifferentiableAt ℝ (fun z => chartChristoffel4 g z r p b) x := fun r p =>
    ((hΓ_smooth r p b).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdi :
      Coordinate.partialAlong basisVec4 i
        (Coordinate.partialAlong basisVec4 j (fun w => J w k b)) x =
      ∑ r : Fin 4, (J x k r *
          Coordinate.partialAlong basisVec4 i (fun z => chartChristoffel4 g z r j b) x +
        chartChristoffel4 g x r j b * (∑ s : Fin 4, J x k s * chartChristoffel4 g x s i r)) := by
    change (fderiv ℝ (fun z => Coordinate.partialAlong basisVec4 j (fun w => J w k b) z) x)
      (basisVec4 i) = _
    rw [hev_j.fderiv_eq]
    change Coordinate.partialAlong basisVec4 i
      (fun z => ∑ r : Fin 4, J z k r * chartChristoffel4 g z r j b) x = _
    rw [partialAlong_vec4_sum (fun r => (hJ_diff r).fun_mul (hΓ_diff r j))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [partialAlong_vec4_mul (hJ_diff r) (hΓ_diff r j), hpb_Γ x hx k i r]
  have hdj :
      Coordinate.partialAlong basisVec4 j
        (Coordinate.partialAlong basisVec4 i (fun w => J w k b)) x =
      ∑ r : Fin 4, (J x k r *
          Coordinate.partialAlong basisVec4 j (fun z => chartChristoffel4 g z r i b) x +
        chartChristoffel4 g x r i b * (∑ s : Fin 4, J x k s * chartChristoffel4 g x s j r)) := by
    change (fderiv ℝ (fun z => Coordinate.partialAlong basisVec4 i (fun w => J w k b) z) x)
      (basisVec4 j) = _
    rw [hev_i.fderiv_eq]
    change Coordinate.partialAlong basisVec4 j
      (fun z => ∑ r : Fin 4, J z k r * chartChristoffel4 g z r i b) x = _
    rw [partialAlong_vec4_sum (fun r => (hJ_diff r).fun_mul (hΓ_diff r i))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [partialAlong_vec4_mul (hJ_diff r) (hΓ_diff r i), hpb_Γ x hx k j r]
  rw [hdi, hdj] at hcomm
  unfold chartRiemann4 Coordinate.riemann
  simp only [Fin.sum_univ_four] at hcomm ⊢
  linarith

/-- Immediate corollary: every smooth local pullback of a constant symmetric invertible `4 × 4`
matrix has all 16 components of `chartRicci4 g x i j = 0`. -/
theorem chartRicci4_eq_zero_of_pullback_const
    {U : Set Vec4} (hU : IsOpen U)
    {G₀ : Matrix (Fin 4) (Fin 4) ℝ} (hG_sym : G₀.IsSymm) (hG_det : G₀.det ≠ 0)
    {F : Vec4 → Vec4} (hF : ContDiffOn ℝ ∞ F U)
    {g : Sym2Field4}
    (hpb : ∀ z ∈ U,
      g z = (Coordinate.jacobian basisVec4 projVec4 F z).transpose * G₀ *
        Coordinate.jacobian basisVec4 projVec4 F z)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (i j : Fin 4) :
    chartRicci4 g x i j = 0 := by
  unfold chartRicci4 Coordinate.ricci
  refine Finset.sum_eq_zero fun a _ => ?_
  exact chartRiemann4_eq_zero_of_pullback_const hU hG_sym hG_det hF hpb hdet hx a i a j

/-! ### 3. Two-Chart `S²` Double-Null Flat 4D Minkowski Smooth Vacuum & Optical Infrastructure -/

/-- Openness of `chartDomain4 U_uv` whenever `U_uv ⊆ ℝ × ℝ` is open. -/
theorem isOpen_chartDomain4 {U_uv : Set (ℝ × ℝ)} (hU : IsOpen U_uv) :
    IsOpen (chartDomain4 U_uv) := by
  have h1 : IsOpen {x : Vec4 | (x 0, x 1) ∈ U_uv} :=
    hU.preimage (((projVec4 0).continuous).prodMk (projVec4 1).continuous)
  have h2 : IsOpen {x : Vec4 | inStereoDisk2 (x 2) (x 3)} :=
    isOpen_lt (((projVec4 2).continuous.pow 2).add ((projVec4 3).continuous.pow 2))
      continuous_const
  exact h1.inter h2

/-- Constant `4 × 4` Cartesian Minkowski matrix `diag(-1, 1, 1, 1)`. -/
def minkowskiCartMatrix4 : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match i, j with
    | 0, 0 => -1
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 3 => 1
    | _, _ => 0

theorem minkowskiCartMatrix4_isSymm : minkowskiCartMatrix4.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiCartMatrix4, Matrix.transpose_apply]

theorem minkowskiCartMatrix4_mul_self :
    minkowskiCartMatrix4 * minkowskiCartMatrix4 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [minkowskiCartMatrix4]

theorem minkowskiCartMatrix4_det_ne_zero : minkowskiCartMatrix4.det ≠ 0 := by
  intro h0
  have hm := congrArg Matrix.det minkowskiCartMatrix4_mul_self
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hm
  norm_num at hm

/-- Smooth diffeomorphism `(u, v̂, X, Y) ↦ (t, x, y, z)` from North (`b = false`) or South
(`b = true`) stereographic double-null coordinates into Cartesian 4D Minkowski space
(`t = v̂ + u`, `r = v̂ - u`). -/
def minkowskiStereoToCart4 (b : Bool) (x : Vec4) : Vec4 :=
  let r_rad := x 1 - x 0
  let r2 := x 2 * x 2 + x 3 * x 3
  let denom := (1 + r2)⁻¹
  let sgn : ℝ := if b then -1 else 1
  coord4
    (x 1 + x 0)
    (r_rad * (2 * x 2 * denom))
    (r_rad * (sgn * 2 * x 3 * denom))
    (r_rad * (sgn * (1 - r2) * denom))

theorem coord4_eq_sum_basisVec4 (u vhat X Y : ℝ) :
    coord4 u vhat X Y =
      u • basisVec4 0 + vhat • basisVec4 1 + X • basisVec4 2 + Y • basisVec4 3 := by
  ext j
  fin_cases j <;> simp [coord4, basisVec4]

theorem minkowskiStereoToCart4_contDiff (b : Bool) :
    ContDiff ℝ ∞ (minkowskiStereoToCart4 b) := by
  have hc0 : ContDiff ℝ ∞ (fun z : Vec4 => z 0) := (projVec4 0).contDiff
  have hc1 : ContDiff ℝ ∞ (fun z : Vec4 => z 1) := (projVec4 1).contDiff
  have hc2 : ContDiff ℝ ∞ (fun z : Vec4 => z 2) := (projVec4 2).contDiff
  have hc3 : ContDiff ℝ ∞ (fun z : Vec4 => z 3) := (projVec4 3).contDiff
  have hden : ContDiff ℝ ∞ (fun z : Vec4 => (1 + (z 2 * z 2 + z 3 * z 3))⁻¹) :=
    (contDiff_const.add ((hc2.mul hc2).add (hc3.mul hc3))).inv (fun z => by
      nlinarith [mul_self_nonneg (z 2), mul_self_nonneg (z 3)])
  have hf0 : ContDiff ℝ ∞ (fun z : Vec4 => z 1 + z 0) := hc1.add hc0
  have hf1 : ContDiff ℝ ∞
      (fun z : Vec4 => (z 1 - z 0) * (2 * z 2 * (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) :=
    (hc1.sub hc0).mul ((contDiff_const.mul hc2).mul hden)
  have hf2 : ContDiff ℝ ∞
      (fun z : Vec4 =>
        (z 1 - z 0) * ((if b then (-1 : ℝ) else 1) * 2 * z 3 * (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) :=
    (hc1.sub hc0).mul (((contDiff_const.mul contDiff_const).mul hc3).mul hden)
  have hf3 : ContDiff ℝ ∞
      (fun z : Vec4 =>
        (z 1 - z 0) * ((if b then (-1 : ℝ) else 1) * (1 - (z 2 * z 2 + z 3 * z 3)) *
          (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) :=
    (hc1.sub hc0).mul
      ((contDiff_const.mul (contDiff_const.sub ((hc2.mul hc2).add (hc3.mul hc3)))).mul hden)
  have hsum : ContDiff ℝ ∞ (fun z : Vec4 =>
      (z 1 + z 0) • basisVec4 0 +
      ((z 1 - z 0) * (2 * z 2 * (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) • basisVec4 1 +
      ((z 1 - z 0) * ((if b then (-1 : ℝ) else 1) * 2 * z 3 *
        (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) • basisVec4 2 +
      ((z 1 - z 0) * ((if b then (-1 : ℝ) else 1) * (1 - (z 2 * z 2 + z 3 * z 3)) *
        (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) • basisVec4 3) :=
    (((hf0.smul contDiff_const).add (hf1.smul contDiff_const)).add
      (hf2.smul contDiff_const)).add (hf3.smul contDiff_const)
  have heq : minkowskiStereoToCart4 b = (fun z : Vec4 =>
      (z 1 + z 0) • basisVec4 0 +
      ((z 1 - z 0) * (2 * z 2 * (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) • basisVec4 1 +
      ((z 1 - z 0) * ((if b then (-1 : ℝ) else 1) * 2 * z 3 *
        (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) • basisVec4 2 +
      ((z 1 - z 0) * ((if b then (-1 : ℝ) else 1) * (1 - (z 2 * z 2 + z 3 * z 3)) *
        (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) • basisVec4 3) := by
    ext z j
    rw [minkowskiStereoToCart4, coord4_eq_sum_basisVec4]
  rwa [heq]

/-- Two-chart `S²` double-null flat 4D Minkowski metric
`ds² = -4 du dv̂ + (v̂ - u)² roundS2Metric2 X Y`. -/
def minkowskiDoubleNullMetric4 : TwoChartSym2Field4 :=
  fun _ x =>
    srGluedMatrix4
      (fun A B => (x 1 - x 0) ^ 2 * roundS2Metric2 (x 2) (x 3) A B)
      (fun _ => 0) (fun _ => 0) 0

/-- Explicit `4 × 4` inverse matrix of `minkowskiDoubleNullMetric4 b x` whenever `x 1 - x 0 ≠ 0`. -/
def minkowskiDoubleNullInv4 (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c := (x 1 - x 0) ^ 2 * (4 / (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2)
  fun i j =>
    match i, j with
    | 0, 1 => -1 / 2
    | 1, 0 => -1 / 2
    | 2, 2 => c⁻¹
    | 3, 3 => c⁻¹
    | _, _ => 0

theorem minkowskiDoubleNull_mul_inv (b : Bool) (x : Vec4) (hr : x 1 - x 0 ≠ 0) :
    minkowskiDoubleNullMetric4 b x * minkowskiDoubleNullInv4 x = 1 := by
  have h1p : 1 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
  · simp [minkowskiDoubleNullMetric4, minkowskiDoubleNullInv4, srGluedMatrix4, roundS2Metric2]
    try field_simp [hr, h1p]

theorem minkowskiDoubleNull_det_ne_zero (b : Bool) (x : Vec4) (hr : x 1 - x 0 ≠ 0) :
    (minkowskiDoubleNullMetric4 b x).det ≠ 0 := by
  intro h0
  have hm := congrArg Matrix.det (minkowskiDoubleNull_mul_inv b x hr)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hm
  norm_num at hm

/-- Explicit `4 × 4` Jacobian matrix of `minkowskiStereoToCart4 b` at `x`. -/
def minkowskiJacobian4 (b : Bool) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := x 1 - x 0
  let X := x 2
  let Y := x 3
  let D := 1 + X ^ 2 + Y ^ 2
  let s : ℝ := if b then -1 else 1
  fun k μ =>
    match k, μ with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 0
    | 0, 3 => 0
    | 1, 0 => -(2 * X / D)
    | 1, 1 => 2 * X / D
    | 1, 2 => R * (2 * (1 - X ^ 2 + Y ^ 2) / D ^ 2)
    | 1, 3 => R * (-4 * X * Y / D ^ 2)
    | 2, 0 => -(s * 2 * Y / D)
    | 2, 1 => s * 2 * Y / D
    | 2, 2 => R * (-s * 4 * X * Y / D ^ 2)
    | 2, 3 => R * (s * 2 * (1 + X ^ 2 - Y ^ 2) / D ^ 2)
    | 3, 0 => -(s * (1 - X ^ 2 - Y ^ 2) / D)
    | 3, 1 => s * (1 - X ^ 2 - Y ^ 2) / D
    | 3, 2 => R * (-s * 4 * X / D ^ 2)
    | 3, 3 => R * (-s * 4 * Y / D ^ 2)

theorem partialAlong_vec4_sub {f g : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 4) :
    Coordinate.partialAlong basisVec4 μ (fun z => f z - g z) x =
      Coordinate.partialAlong basisVec4 μ f x - Coordinate.partialAlong basisVec4 μ g x := by
  have hfn : (fun z => f z - g z) = (fun z => f z + (-g z)) := by ext z; ring
  rw [hfn, partialAlong_vec4_add hf hg.fun_neg, partialAlong_vec4_neg hg]
  ring

theorem partialAlong_vec4_const (c : ℝ) (μ : Fin 4) (x : Vec4) :
    Coordinate.partialAlong basisVec4 μ (fun _ => c) x = 0 := by
  unfold Coordinate.partialAlong
  simp

/-- Exact evaluation `Coordinate.jacobian basisVec4 projVec4 (minkowskiStereoToCart4 b) x = minkowskiJacobian4 b x`. -/
theorem minkowskiJacobian4_eq (b : Bool) (x : Vec4) :
    Coordinate.jacobian basisVec4 projVec4 (minkowskiStereoToCart4 b) x =
      minkowskiJacobian4 b x := by
  have hd0 := differentiableAt_vec4_coord 0 x
  have hd1 := differentiableAt_vec4_coord 1 x
  have hd2 := differentiableAt_vec4_coord 2 x
  have hd3 := differentiableAt_vec4_coord 3 x
  have hdR : DifferentiableAt ℝ (fun z : Vec4 => z 1 - z 0) x := hd1.fun_sub hd0
  have hdr2 : DifferentiableAt ℝ (fun z : Vec4 => z 2 * z 2 + z 3 * z 3) x :=
    (hd2.fun_mul hd2).fun_add (hd3.fun_mul hd3)
  have hdD : DifferentiableAt ℝ (fun z : Vec4 => 1 + (z 2 * z 2 + z 3 * z 3)) x :=
    (differentiableAt_const (1 : ℝ)).fun_add hdr2
  have hD_ne : 1 + (x 2 * x 2 + x 3 * x 3) ≠ 0 := by
    nlinarith [mul_self_nonneg (x 2), mul_self_nonneg (x 3)]
  have hdDinv : DifferentiableAt ℝ (fun z : Vec4 => (1 + (z 2 * z 2 + z 3 * z 3))⁻¹) x :=
    hdD.inv hD_ne
  have hpR : ∀ μ : Fin 4,
      Coordinate.partialAlong basisVec4 μ (fun z : Vec4 => z 1 - z 0) x =
        (if (1 : Fin 4) = μ then 1 else 0) - (if (0 : Fin 4) = μ then 1 else 0) := by
    intro μ
    rw [partialAlong_vec4_sub hd1 hd0, partialAlong_vec4_coord, partialAlong_vec4_coord]
  have hpD : ∀ μ : Fin 4,
      Coordinate.partialAlong basisVec4 μ (fun z : Vec4 => 1 + (z 2 * z 2 + z 3 * z 3)) x =
        2 * x 2 * (if (2 : Fin 4) = μ then 1 else 0) +
        2 * x 3 * (if (3 : Fin 4) = μ then 1 else 0) := by
    intro μ
    rw [partialAlong_vec4_add (differentiableAt_const 1) hdr2,
      partialAlong_vec4_const,
      partialAlong_vec4_add (hd2.fun_mul hd2) (hd3.fun_mul hd3),
      partialAlong_vec4_mul hd2 hd2, partialAlong_vec4_mul hd3 hd3,
      partialAlong_vec4_coord, partialAlong_vec4_coord]
    ring
  ext k μ
  unfold Coordinate.jacobian
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · have hfn : (fun z : Vec4 => projVec4 0 (minkowskiStereoToCart4 b z)) =
        (fun z : Vec4 => z 1 + z 0) := by
      ext z; simp [projVec4, minkowskiStereoToCart4, coord4]
    rw [hfn, partialAlong_vec4_add hd1 hd0, partialAlong_vec4_coord, partialAlong_vec4_coord]
    rcases hμ with rfl | rfl | rfl | rfl <;> simp [minkowskiJacobian4]
  · have hfn : (fun z : Vec4 => projVec4 1 (minkowskiStereoToCart4 b z)) =
        (fun z : Vec4 => (z 1 - z 0) * ((2 * z 2) * (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) := by
      ext z; simp [projVec4, minkowskiStereoToCart4, coord4, mul_assoc]
    have hd2c : DifferentiableAt ℝ (fun z : Vec4 => 2 * z 2) x :=
      (differentiableAt_const (2 : ℝ)).fun_mul hd2
    rw [hfn, partialAlong_vec4_mul hdR (hd2c.fun_mul hdDinv),
      partialAlong_vec4_mul hd2c hdDinv,
      partialAlong_vec4_mul (differentiableAt_const 2) hd2,
      partialAlong_vec4_const, partialAlong_vec4_inv hdD hD_ne,
      hpR, hpD, partialAlong_vec4_coord]
    have hD_ne' : 1 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    rcases hμ with rfl | rfl | rfl | rfl <;>
    · dsimp only [minkowskiJacobian4]
      norm_num
      field_simp [hD_ne, hD_ne']
      first | (left; ring) | ring
  · let s : ℝ := if b then -1 else 1
    have hfn : (fun z : Vec4 => projVec4 2 (minkowskiStereoToCart4 b z)) =
        (fun z : Vec4 => (z 1 - z 0) * (((2 * s) * z 3) * (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) := by
      ext z; simp [projVec4, minkowskiStereoToCart4, coord4, s]
    have hd3c : DifferentiableAt ℝ (fun z : Vec4 => (2 * s) * z 3) x :=
      (differentiableAt_const (2 * s)).fun_mul hd3
    rw [hfn, partialAlong_vec4_mul hdR (hd3c.fun_mul hdDinv),
      partialAlong_vec4_mul hd3c hdDinv,
      partialAlong_vec4_mul (differentiableAt_const (2 * s)) hd3,
      partialAlong_vec4_const, partialAlong_vec4_inv hdD hD_ne,
      hpR, hpD, partialAlong_vec4_coord]
    have hD_ne' : 1 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    rcases hμ with rfl | rfl | rfl | rfl <;>
    · cases b <;>
      · dsimp only [minkowskiJacobian4, s]
        norm_num
        field_simp [hD_ne, hD_ne']
        first | (left; ring) | ring
  · let s : ℝ := if b then -1 else 1
    have hfn : (fun z : Vec4 => projVec4 3 (minkowskiStereoToCart4 b z)) =
        (fun z : Vec4 =>
          (z 1 - z 0) * ((s * (1 - (z 2 * z 2 + z 3 * z 3))) *
            (1 + (z 2 * z 2 + z 3 * z 3))⁻¹)) := by
      ext z; simp [projVec4, minkowskiStereoToCart4, coord4, s, mul_assoc]
    have hd1mr : DifferentiableAt ℝ (fun z : Vec4 => 1 - (z 2 * z 2 + z 3 * z 3)) x :=
      (differentiableAt_const (1 : ℝ)).fun_sub hdr2
    have hdsc : DifferentiableAt ℝ (fun z : Vec4 => s * (1 - (z 2 * z 2 + z 3 * z 3))) x :=
      (differentiableAt_const s).fun_mul hd1mr
    rw [hfn, partialAlong_vec4_mul hdR (hdsc.fun_mul hdDinv),
      partialAlong_vec4_mul hdsc hdDinv,
      partialAlong_vec4_mul (differentiableAt_const s) hd1mr,
      partialAlong_vec4_const,
      partialAlong_vec4_sub (differentiableAt_const 1) hdr2,
      partialAlong_vec4_const,
      partialAlong_vec4_add (hd2.fun_mul hd2) (hd3.fun_mul hd3),
      partialAlong_vec4_mul hd2 hd2, partialAlong_vec4_mul hd3 hd3,
      partialAlong_vec4_inv hdD hD_ne,
      hpR, hpD, partialAlong_vec4_coord, partialAlong_vec4_coord]
    have hD_ne' : 1 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    rcases hμ with rfl | rfl | rfl | rfl <;>
    · cases b <;>
      · dsimp only [minkowskiJacobian4, s]
        norm_num
        field_simp [hD_ne, hD_ne']
        first | (left; ring) | ring

/-- Exact matrix pullback identity:
`(J_mink b x)ᵀ * minkowskiCartMatrix4 * (J_mink b x) = minkowskiDoubleNullMetric4 b x`
for every chart `b : Bool` and every `x : Vec4`. -/
theorem minkowskiDoubleNull_pullback_eq (b : Bool) (x : Vec4) :
    (Coordinate.jacobian basisVec4 projVec4 (minkowskiStereoToCart4 b) x).transpose *
      minkowskiCartMatrix4 *
      Coordinate.jacobian basisVec4 projVec4 (minkowskiStereoToCart4 b) x =
    minkowskiDoubleNullMetric4 b x := by
  rw [minkowskiJacobian4_eq]
  have hD_ne : 1 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
  · cases b <;>
    · simp [minkowskiJacobian4, minkowskiCartMatrix4, minkowskiDoubleNullMetric4,
        srGluedMatrix4, roundS2Metric2]
      try field_simp [hD_ne]
      try ring

/-- Complete verification that `minkowskiDoubleNullMetric4` is a `C^∞` two-chart `S²` 4D pure-vacuum
Lorentzian metric (`IsTwoChartS2SmoothVacuumOn4`, all 10 independent components `chartRicci4 = 0`
and all `chartRiemann4 = 0`) on every open domain `U_uv ⊆ {(u, v̂) : u < v̂}`. -/
theorem minkowskiDoubleNull_isTwoChartS2SmoothVacuumOn4
    {U_uv : Set (ℝ × ℝ)} (hOpen : IsOpen U_uv)
    (h_rad_pos : ∀ p ∈ U_uv, p.1 < p.2) :
    IsTwoChartS2SmoothVacuumOn4 U_uv minkowskiDoubleNullMetric4 ∧
    (∀ (b : Bool), ∀ x ∈ chartDomain4 U_uv, ∀ a b_i i j : Fin 4,
      chartRiemann4 (minkowskiDoubleNullMetric4 b) x a b_i i j = 0) := by
  have hOpenChart : IsOpen (chartDomain4 U_uv) := isOpen_chartDomain4 hOpen
  have hdet_ne : ∀ (b : Bool), ∀ z ∈ chartDomain4 U_uv,
      (minkowskiDoubleNullMetric4 b z).det ≠ 0 := by
    intro b z hz
    have hlt : z 0 < z 1 := h_rad_pos (z 0, z 1) hz.1
    exact minkowskiDoubleNull_det_ne_zero b z (by linarith)
  have hriem : ∀ (b : Bool), ∀ x ∈ chartDomain4 U_uv, ∀ a b_i i j : Fin 4,
      chartRiemann4 (minkowskiDoubleNullMetric4 b) x a b_i i j = 0 := by
    intro b x hx a b_i i j
    exact chartRiemann4_eq_zero_of_pullback_const hOpenChart
      minkowskiCartMatrix4_isSymm minkowskiCartMatrix4_det_ne_zero
      (minkowskiStereoToCart4_contDiff b).contDiffOn
      (fun z _ => (minkowskiDoubleNull_pullback_eq b z).symm)
      (hdet_ne b) hx a b_i i j
  have hric : ∀ (b : Bool), ∀ x ∈ chartDomain4 U_uv, ∀ i j : Fin 4,
      chartRicci4 (minkowskiDoubleNullMetric4 b) x i j = 0 := by
    intro b x hx i j
    unfold chartRicci4 Coordinate.ricci
    exact Finset.sum_eq_zero fun a _ => hriem b x hx a i a j
  have htwo : IsTwoChartS2MetricOn4 U_uv minkowskiDoubleNullMetric4 := by
    refine ⟨fun b x hx => ?_, fun x hx_uv hann => ?_⟩
    · have hlt : x 0 < x 1 := h_rad_pos (x 0, x 1) hx.1
      have hcf_pos : 0 < 4 / (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2 :=
        div_pos (by norm_num) (sq_pos_of_pos (by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]))
      let γ_x : Matrix (Fin 2) (Fin 2) ℝ :=
        fun A B => (x 1 - x 0) ^ 2 * roundS2Metric2 (x 2) (x 3) A B
      have hsym : γ_x.IsSymm := by
        ext A B; fin_cases A <;> fin_cases B <;> simp [γ_x, roundS2Metric2, Matrix.transpose_apply]
      have h00 : 0 < γ_x 0 0 := by
        dsimp [γ_x, roundS2Metric2]
        exact mul_pos (sq_pos_of_pos (by linarith)) hcf_pos
      have hdet : 0 < γ_x 0 0 * γ_x 1 1 - (γ_x 0 1) ^ 2 := by
        have h01 : γ_x 0 1 = 0 := by simp [γ_x, roundS2Metric2]
        have h11 : γ_x 1 1 = γ_x 0 0 := by simp [γ_x, roundS2Metric2]
        rw [h01, h11]
        nlinarith [h00]
      exact srGluedMatrix4_isLorentzian γ_x (fun _ => 0) (fun _ => 0) 0 hsym h00 hdet
    · have hr : x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by unfold inStereoAnnulus2 at hann; linarith
      rw [stereoJacobian4_eq_block x hr]
      have hD_ne : 1 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
      have hDp_ne :
          1 + (x 2 / (x 2 ^ 2 + x 3 ^ 2)) ^ 2 + (-x 3 / (x 2 ^ 2 + x 3 ^ 2)) ^ 2 ≠ 0 := by
        have hpos : 0 < (x 2 / (x 2 ^ 2 + x 3 ^ 2)) ^ 2 + (-x 3 / (x 2 ^ 2 + x 3 ^ 2)) ^ 2 := by
          have hc : (x 2 / (x 2 ^ 2 + x 3 ^ 2)) ^ 2 + (-x 3 / (x 2 ^ 2 + x 3 ^ 2)) ^ 2 =
              1 / (x 2 ^ 2 + x 3 ^ 2) := by field_simp [hr]
          rw [hc]
          unfold inStereoAnnulus2 at hann
          exact div_pos zero_lt_one (by linarith)
        linarith
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      · simp [minkowskiDoubleNullMetric4, srGluedMatrix4, roundS2Metric2,
          stereoJacobianBlock4, stereoJacobian2, stereoTransition4, stereoInv2, coord4]
        try field_simp [hr, hD_ne, hDp_ne]
        try ring
  have hsmooth : ∀ (b : Bool) (μ ν : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => minkowskiDoubleNullMetric4 b x μ ν)
        (chartDomain4 U_uv) := by
    intro b μ ν
    have hc0 : ContDiff ℝ ∞ (fun z : Vec4 => z 0) := (projVec4 0).contDiff
    have hc1 : ContDiff ℝ ∞ (fun z : Vec4 => z 1) := (projVec4 1).contDiff
    have hc2 : ContDiff ℝ ∞ (fun z : Vec4 => z 2) := (projVec4 2).contDiff
    have hc3 : ContDiff ℝ ∞ (fun z : Vec4 => z 3) := (projVec4 3).contDiff
    have hcf : ContDiff ℝ ∞
        (fun z : Vec4 => (z 1 - z 0) ^ 2 * (4 / (1 + z 2 ^ 2 + z 3 ^ 2) ^ 2)) := by
      have hden : ContDiff ℝ ∞ (fun z : Vec4 => ((1 + z 2 ^ 2 + z 3 ^ 2) ^ 2)⁻¹) :=
        (((contDiff_const.add (hc2.pow 2)).add (hc3.pow 2)).pow 2).inv (fun z => by
          have : 0 < 1 + z 2 ^ 2 + z 3 ^ 2 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
          exact ne_of_gt (sq_pos_of_pos this))
      simpa [div_eq_mul_inv] using ((hc1.sub hc0).pow 2).mul (contDiff_const.mul hden)
    fin_cases μ <;> fin_cases ν <;>
      simp only [minkowskiDoubleNullMetric4, srGluedMatrix4, roundS2Metric2,
        Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero]
    all_goals
      first
      | exact contDiffOn_const
      | exact hcf.contDiffOn
  exact ⟨⟨hOpen, htwo, hsmooth, hric⟩, hriem⟩

/-- Canonical global time-orientation vector field `T_mink = ∂_u + ∂_{v̂} = (1, 1, 0, 0)` on
`minkowskiDoubleNullMetric4`. -/
def minkowskiTimeOrient4 : Bool → Vec4 → Fin 4 → ℝ :=
  fun _ _ μ =>
    match μ with
    | 0 => 1
    | 1 => 1
    | _ => 0

theorem minkowskiTimeOrient4_isCalibrated (U_uv : Set (ℝ × ℝ)) :
    IsCalibratedTimeOrientationOn4 U_uv minkowskiDoubleNullMetric4 minkowskiTimeOrient4 := by
  refine ⟨fun _ μ => ?_, fun x _ hann => ?_, fun b x _ => ?_⟩
  · fin_cases μ <;> exact continuousOn_const
  · have hr : x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by unfold inStereoAnnulus2 at hann; linarith
    rw [stereoJacobian4_eq_block x hr]
    ext α
    fin_cases α <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stereoJacobianBlock4, minkowskiTimeOrient4]
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      minkowskiDoubleNullMetric4, srGluedMatrix4, minkowskiTimeOrient4]

/-- Exact constant-`v₀` incoming null hypersurface `{v̂ = v₀}` over `[u_min, u_max)` in
`minkowskiDoubleNullMetric4`. -/
def minkowskiConstIncomingCone4
    {U_uv : Set (ℝ × ℝ)} (u_min u_max v₀ : ℝ) (hu_lt : u_min < u_max)
    (h_in : ∀ u ∈ Set.Ico u_min u_max, (u, v₀) ∈ U_uv)
    (h_rad : ∀ u ∈ Set.Ico u_min u_max, u < v₀) :
    IncomingNullHypersurface4 U_uv minkowskiDoubleNullMetric4 where
  u_min := u_min
  u_max := u_max
  hu_lt := hu_lt
  V_in := fun _ _ => v₀
  hV_indep_v := fun _ _ _ _ _ _ => rfl
  hV_c2 := fun _ => contDiffOn_const
  hV_glue := fun _ _ _ _ _ => rfl
  hV_in_domain := fun _ u _ _ hu _ => h_in u hu
  hV_eikonal_null := by
    intro b u X Y hu _
    have hne : v₀ - u ≠ 0 := by
      have := h_rad u hu
      linarith
    let x0 := coord4 u v₀ X Y
    have hx0_ne : x0 1 - x0 0 ≠ 0 := by simpa [x0, coord4] using hne
    have hdet : (minkowskiDoubleNullMetric4 b x0).det ≠ 0 :=
      minkowskiDoubleNull_det_ne_zero b x0 hx0_ne
    have hmul := minkowskiDoubleNull_mul_inv b x0 hx0_ne
    have hinv_eq : (minkowskiDoubleNullMetric4 b x0)⁻¹ = minkowskiDoubleNullInv4 x0 := by
      have hleft := congrArg ((minkowskiDoubleNullMetric4 b x0)⁻¹ * ·) hmul
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mul, Matrix.mul_one] at hleft
      exact hleft.symm
    have hdPhi :
        (fun μ : Fin 4 =>
          (if μ = 1 then (1 : ℝ) else 0) -
            Coordinate.partialAlong basisVec4 μ (fun _ => v₀) x0) =
        (fun μ : Fin 4 => if μ = 1 then (1 : ℝ) else 0) := by
      ext μ
      rw [partialAlong_vec4_const, sub_zero]
    change dotProduct
      (fun μ : Fin 4 =>
        (if μ = 1 then (1 : ℝ) else 0) -
          Coordinate.partialAlong basisVec4 μ (fun _ => v₀) x0)
      (((minkowskiDoubleNullMetric4 b x0)⁻¹).mulVec
        (fun μ : Fin 4 =>
          (if μ = 1 then (1 : ℝ) else 0) -
            Coordinate.partialAlong basisVec4 μ (fun _ => v₀) x0)) = 0
    rw [hdPhi, hinv_eq]
    simp [dotProduct, Matrix.mulVec, minkowskiDoubleNullInv4]

/-! ### 4. Schwarzschild Interior Double-Null Trapped-Sphere Optical Negativity -/

/-- Exact strict negativity of both future-directed null expansions `θ_out = (2 / r)(1 - 2M / r) < 0`
and `θ_in = -2 / r < 0` on every constant-`(u, v)` Schwarzschild sphere inside the black-hole
trapped region `0 < r < 2M`, together with strict negativity of the double-null Eddington lapse
factor `1 - 2M / r < 0`. -/
theorem schwarzschildDoubleNullExpansions_neg
    {M r : ℝ} (hM : 0 < M) (hr_pos : 0 < r) (hr_trap : r < 2 * M) :
    let f := 1 - 2 * M / r
    let θ_out := (2 / r) * f
    let θ_in := -(2 / r)
    f < 0 ∧ θ_out < 0 ∧ θ_in < 0 ∧ θ_out * θ_in = (4 / r ^ 2) * (2 * M / r - 1) ∧
    0 < θ_out * θ_in := by
  have hM_gt : 1 < 2 * M / r := (one_lt_div hr_pos).mpr hr_trap
  have hf_neg : 1 - 2 * M / r < 0 := by linarith
  have h2r_pos : 0 < 2 / r := div_pos (by norm_num) hr_pos
  have hθ_out_neg : (2 / r) * (1 - 2 * M / r) < 0 := mul_neg_of_pos_of_neg h2r_pos hf_neg
  have hθ_in_neg : -(2 / r) < 0 := neg_neg_of_pos h2r_pos
  have hprod :
      ((2 / r) * (1 - 2 * M / r)) * (-(2 / r)) = (4 / r ^ 2) * (2 * M / r - 1) := by
    field_simp [ne_of_gt hr_pos]
    ring
  refine ⟨hf_neg, hθ_out_neg, hθ_in_neg, hprod, ?_⟩
  have _ := hM
  exact mul_pos_of_neg_of_neg hθ_out_neg hθ_in_neg

end TruthMines.Results.TwistedVacuumC1sCollapse
