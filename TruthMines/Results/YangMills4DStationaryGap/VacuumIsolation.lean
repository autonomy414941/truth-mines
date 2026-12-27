/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.LaplaceSmoothingGap
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quantitative Small-Curvature Stationary Vacuum Isolation on `ℤ⁴` (Clause 2)

Combines the `r = 4 / 5` separable 4D Laplace-box smoothing engine (`LaplaceSmoothingGap.lean`)
with the compact-box 4D `L³` Gagliardo–Nirenberg inequality (`gagliardo_nirenberg_L3_4d_compact`
in `Sobolev4D.lean`) and the `ℤ⁴` quaternionic Weitzenböck bound (`tsum_siteD_le` in
`FundamentalWeitzenbock.lean`) to prove:
- **Clause 2** (`small_curvature_vacuum_isolation_twelve_pi_sq_div_eleven`):
  Every stationary `SU(2)` link configuration on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ 1 / 180000`
  and `wilsonDefectActionZ4 U ≤ 12 * π² / 11` is globally pure gauge.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators

/-! ### 1. Global Bounds and 4D Product Cutoff `cutoff4D` -/

theorem cutoff1D_bounds {R : ℝ} (hR : 0 < R) (t : ℝ) :
    0 ≤ cutoff1D R t ∧ cutoff1D R t ≤ 1 := by
  have hc := continuous_cutoffSlope1D R
  by_cases h1 : t < -(2 * R)
  · have hzero : cutoff1D R t = 0 := by
      unfold cutoff1D
      have hcongr : (∫ u in (-2 * R)..t, cutoffSlope1D R u) = ∫ _u in (-2 * R)..t, (0 : ℝ) := by
        refine integral_congr fun u hu => ?_
        rw [uIcc_of_ge (by linarith)] at hu
        unfold cutoffSlope1D
        rw [tent1D_eq_zero_of_le (by linarith)
              (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]),
            tent1D_eq_zero_of_le (by linarith)
              (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])]
        ring
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero]; exact ⟨le_rfl, zero_le_one⟩
  · rw [not_lt] at h1
    by_cases h2 : t ≤ 2 * R
    · exact cutoff1D_bounds_on hR ⟨h1, h2⟩
    · rw [not_le] at h2
      have hzero : cutoff1D R t = 0 := by
        unfold cutoff1D
        rw [← intervalIntegral.integral_add_adjacent_intervals
              (hc.intervalIntegrable (-2 * R) (2 * R))
              (hc.intervalIntegrable (2 * R) t)]
        have hbase : (∫ u in (-2 * R)..(2 * R), cutoffSlope1D R u) = cutoff1D R (2 * R) := rfl
        rw [hbase, cutoff1D_pos_two R, zero_add]
        have hcongr : (∫ u in (2 * R)..t, cutoffSlope1D R u) = ∫ _u in (2 * R)..t, (0 : ℝ) := by
          refine integral_congr fun u hu => ?_
          rw [uIcc_of_le (by linarith)] at hu
          unfold cutoffSlope1D
          rw [tent1D_eq_zero_of_le (by linarith)
                (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]),
              tent1D_eq_zero_of_le (by linarith)
                (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1])]
          ring
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hzero]; exact ⟨le_rfl, zero_le_one⟩

/-- 4D smooth product cutoff `cutoff4D R z := ∏_{k=0}^3 cutoff1D R (z_k)`, equal to `1` on
`[-R, R]⁴` and vanishing identically on `∂[-2R, 2R]⁴`. -/
noncomputable def cutoff4D (R : ℝ) (z : Pt4) : ℝ :=
  ∏ k : Fin 4, cutoff1D R (z k)

/-- Axis-`k` partial derivative of `cutoff4D R`. -/
noncomputable def cutoff4DDeriv (R : ℝ) (k : Fin 4) (z : Pt4) : ℝ :=
  cutoffSlope1D R (z k) * ∏ j ∈ Finset.univ.erase k, cutoff1D R (z j)

theorem continuous_cutoff4D (R : ℝ) : Continuous (cutoff4D R) :=
  continuous_finsetProd Finset.univ fun k _ =>
    (continuous_cutoff1D R).comp (continuous_apply k)

theorem continuous_cutoff4DDeriv (R : ℝ) (k : Fin 4) : Continuous (cutoff4DDeriv R k) :=
  ((continuous_cutoffSlope1D R).comp (continuous_apply k)).mul
    (continuous_finsetProd (Finset.univ.erase k) fun j _ =>
      (continuous_cutoff1D R).comp (continuous_apply j))

theorem cutoff4D_bounds {R : ℝ} (hR : 0 < R) (z : Pt4) :
    0 ≤ cutoff4D R z ∧ cutoff4D R z ≤ 1 := by
  unfold cutoff4D
  exact ⟨Finset.prod_nonneg fun k _ => (cutoff1D_bounds hR (z k)).1,
    Finset.prod_le_one₀ (fun k _ => (cutoff1D_bounds hR (z k)).1)
      (fun k _ => (cutoff1D_bounds hR (z k)).2)⟩

theorem cutoff4D_eq_one_on {R : ℝ} (hR : 0 < R) {z : Pt4}
    (hz : ∀ k : Fin 4, z k ∈ Icc (-R) R) : cutoff4D R z = 1 := by
  unfold cutoff4D
  have h1 : ∀ k : Fin 4, cutoff1D R (z k) = 1 := fun k => cutoff1D_eq_one_on hR (hz k)
  simp [h1]

theorem cutoff4D_bdry_zero (R : ℝ) (k : Fin 4) (y₀ y₁ y₂ : ℝ) :
    cutoff4D R (insCoord4 k (-(2 * R)) y₀ y₁ y₂) = 0 ∧
      cutoff4D R (insCoord4 k (2 * R) y₀ y₁ y₂) = 0 := by
  constructor
  · unfold cutoff4D
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), insCoord4_self,
        cutoff1D_neg_two R, zero_mul]
  · unfold cutoff4D
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), insCoord4_self,
        cutoff1D_pos_two R, zero_mul]

theorem hasDerivAt_cutoff4D_axis (R : ℝ) (k : Fin 4) (y₀ y₁ y₂ t : ℝ) :
    HasDerivAt (fun s : ℝ => cutoff4D R (insCoord4 k s y₀ y₁ y₂))
      (cutoff4DDeriv R k (insCoord4 k t y₀ y₁ y₂)) t := by
  have hindep : ∀ s : ℝ,
      (∏ j ∈ Finset.univ.erase k, cutoff1D R (insCoord4 k s y₀ y₁ y₂ j)) =
        ∏ j ∈ Finset.univ.erase k, cutoff1D R (insCoord4 k t y₀ y₁ y₂ j) := fun s => by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    fin_cases k <;> fin_cases j <;> first | contradiction | rfl
  have hfun : (fun s : ℝ => cutoff4D R (insCoord4 k s y₀ y₁ y₂)) =
      fun s : ℝ => cutoff1D R s *
        ∏ j ∈ Finset.univ.erase k, cutoff1D R (insCoord4 k t y₀ y₁ y₂ j) := by
    funext s
    unfold cutoff4D
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), insCoord4_self, hindep s]
  rw [hfun]
  simpa only [cutoff4DDeriv, insCoord4_self] using
    (hasDerivAt_cutoff1D R t).mul_const
      (∏ j ∈ Finset.univ.erase k, cutoff1D R (insCoord4 k t y₀ y₁ y₂ j))

theorem sum_cutoff4DDeriv_sq_le {R : ℝ} (hR : 0 < R) (z : Pt4) :
    (∑ k : Fin 4, cutoff4DDeriv R k z ^ 2) ≤ 16 / R ^ 2 := by
  have hk : ∀ k : Fin 4, cutoff4DDeriv R k z ^ 2 ≤ 4 / R ^ 2 := fun k => by
    have hprod : |∏ j ∈ Finset.univ.erase k, cutoff1D R (z j)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (cutoff1D_bounds hR (z j)).1)]
      exact Finset.prod_le_one₀ (fun j _ => (cutoff1D_bounds hR (z j)).1)
        (fun j _ => (cutoff1D_bounds hR (z j)).2)
    have habs : |cutoff4DDeriv R k z| ≤ 2 / R := by
      unfold cutoff4DDeriv
      rw [abs_mul]
      exact le_trans (mul_le_of_le_one_right (abs_nonneg _) hprod) (abs_cutoffSlope1D_le hR (z k))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    refine le_trans hsq (le_of_eq ?_); ring
  calc (∑ k : Fin 4, cutoff4DDeriv R k z ^ 2)
      ≤ ∑ _k : Fin 4, (4 / R ^ 2) := Finset.sum_le_sum fun k _ => hk k
    _ = 16 / R ^ 2 := by simp; ring

theorem boxInt4_mono_radius {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hle : A₁ ≤ A₂)
    {F : Pt4 → ℝ} (hF_cont : Continuous F) (hF_nn : ∀ z, 0 ≤ F z) :
    boxInt4 A₁ F ≤ boxInt4 A₂ F := by
  have hint_sub : ∀ {g : ℝ → ℝ}, Continuous g → (∀ u, 0 ≤ g u) →
      (∫ u in (-A₁)..A₁, g u) ≤ ∫ u in (-A₂)..A₂, g u := by
    intro g hg_c hg_nn
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_c.intervalIntegrable (-A₂) (-A₁)) (hg_c.intervalIntegrable (-A₁) A₂),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg_c.intervalIntegrable (-A₁) A₁) (hg_c.intervalIntegrable A₁ A₂)]
    have h1 : 0 ≤ ∫ u in (-A₂)..(-A₁), g u :=
      integral_nonneg (by linarith) fun u _ => hg_nn u
    have h2 : 0 ≤ ∫ u in A₁..A₂, g u :=
      integral_nonneg hle fun u _ => hg_nn u
    linarith only [h1, h2]
  unfold boxInt4
  have hF4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F (vec4 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
    hF_cont.comp continuous_vec4
  have h3_nn : ∀ x₀ x₁ x₂, 0 ≤ ∫ x₃ in (-A₂)..A₂, F (vec4 x₀ x₁ x₂ x₃) := fun _ _ _ =>
    integral_nonneg (by linarith) fun _ _ => hF_nn _
  have h2_nn : ∀ x₀ x₁, 0 ≤ ∫ x₂ in (-A₂)..A₂, ∫ x₃ in (-A₂)..A₂, F (vec4 x₀ x₁ x₂ x₃) :=
    fun _ _ => integral_nonneg (by linarith) fun x₂ _ => h3_nn _ _ x₂
  have h1_nn : ∀ x₀, 0 ≤ ∫ x₁ in (-A₂)..A₂, ∫ x₂ in (-A₂)..A₂, ∫ x₃ in (-A₂)..A₂,
      F (vec4 x₀ x₁ x₂ x₃) :=
    fun _ => integral_nonneg (by linarith) fun x₁ _ => h2_nn _ x₁
  refine le_trans (integral_mono_on (by linarith)
    ((continuous_int_last1 (A := A₁) (continuous_int_last2 (A := A₁) (continuous_int_last (A := A₁) hF4))).intervalIntegrable _ _)
    ((continuous_int_last1 (A := A₂) (continuous_int_last2 (A := A₂) (continuous_int_last (A := A₂) hF4))).intervalIntegrable _ _)
    fun x₀ _ => le_trans (integral_mono_on (by linarith)
      (((continuous_int_last2 (A := A₁) (continuous_int_last (A := A₁) hF4)).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (((continuous_int_last2 (A := A₂) (continuous_int_last (A := A₂) hF4)).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      fun x₁ _ => le_trans (integral_mono_on (by linarith)
        (((continuous_int_last (A := A₁) hF4).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        (((continuous_int_last (A := A₂) hF4).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        fun x₂ _ => hint_sub (continuous_sliceP x₀ x₁ x₂ hF_cont) (fun _ => hF_nn _))
        (hint_sub ((continuous_int_last (A := A₂) hF4).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))) (h3_nn x₀ x₁)))
      (hint_sub ((continuous_int_last2 (A := A₂) (continuous_int_last (A := A₂) hF4)).comp
        (continuous_const.prodMk continuous_id)) (h2_nn x₀)))
    (hint_sub (continuous_int_last1 (A := A₂) (continuous_int_last2 (A := A₂)
      (continuous_int_last (A := A₂) hF4))) h1_nn)

/-! ### 2. Master `r = 4 / 5` `L³` Contraction Inequality and Clause 2 -/

/-- **Master `r = 4 / 5` Infinite-Volume `L³` Contraction Inequality**:
Coupling `gagliardo_nirenberg_L3_4d_compact` with `eventually_boxInt4_regRMSDeriv_four_fifths_le`,
`tsum_cube_le_rms_cube_add_var`, `boxInt4_laplaceBox4D_var_le`, `tsum_weighted_siteH_diff_sq_le`
(`K = 1`), and `tsum_siteD_le` yields a self-bounding contraction on `∑'_{x ∈ ℤ⁴} siteH U x ^ 3`. -/
theorem tsum_siteH_cube_four_fifths_contraction {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_lt : δ < 1)
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) :
    let M := Real.sqrt (2 * δ)
    let a_M := Real.sqrt ((2 + M) / 3) + δ / (1 - δ)
    let C_grad := (127 / 1000 : ℝ) / (1 - δ) ^ 2 + (899 / 1000 : ℝ) * a_M ^ 2
    let L := 8 / Real.sqrt 6 + 2 * Real.sqrt 6 * M
    (∑' x : SiteZ4, siteH U x ^ 3) ≤
      ((((6561 * Real.sqrt 6) / (65536 * Real.pi)) *
          Real.sqrt (2 * wilsonDefectActionZ4 U) * C_grad +
        (3 / 2 : ℝ) * (Real.sqrt 6 * M) * (77 / 24 : ℝ)) * L) *
        (∑' x : SiteZ4, siteH U x ^ 3) := by
  intro M a_M C_grad L
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hr : (0 : ℝ) < 4 / 5 := by norm_num
  let C_GN : ℝ := (6561 * Real.sqrt 6) / (65536 * Real.pi)
  have hC_GN_pos : 0 < C_GN := by dsimp only [C_GN]; positivity
  let S : ℝ := wilsonDefectActionZ4 U
  have hS_nn : 0 ≤ S := tsum_nonneg fun p => plaquetteDefectZ4_nonneg (by decide) U p
  let ID : ℝ := ∑' x : SiteZ4, siteD U x
  have hID_nn : 0 ≤ ID := tsum_nonneg fun x => siteD_nonneg U x
  -- Step 1: For fixed `R₁ > 0` and `ε > 0`, bound `boxInt4 R₁ (fun z => (regRMS U (4/5) ε z - ε)^3)`:
  have hstep_R1_eps : ∀ {R₁ ε : ℝ}, 0 < R₁ → 0 < ε →
      boxInt4 R₁ (fun z => (regRMS U (4 / 5) ε z - ε) ^ 3) ≤
        C_GN * Real.sqrt (2 * S) * (C_grad * ID) := by
    intro R₁ ε hR₁ hε
    -- First fix `γ > 0`, pass `R → ∞`:
    have hstep_gamma : ∀ {γ : ℝ}, 0 < γ →
        boxInt4 R₁ (fun z => (regRMS U (4 / 5) ε z - ε) ^ 3) ≤
          C_GN * Real.sqrt (2 * S) * ((1 + γ) * (C_grad * ID)) := by
      intro γ hγ
      -- Show `≤ C_GN * √(2 S) * ((1 + γ) * (C_grad * ID + η)) + ...` via `R → ∞`:
      refine le_of_forall_pos_le_add fun η₀ hη₀ => ?_
      let η : ℝ := η₀ / (2 * (C_GN * (Real.sqrt (2 * S) + 1) * (1 + γ)))
      have hη : 0 < η := div_pos hη₀ (by positivity)
      have hev_grad := eventually_boxInt4_regRMSDeriv_four_fifths_le hstat hδ hδ_lt hε hη
      rw [Filter.eventually_atTop] at hev_grad
      obtain ⟨A₀, hA₀⟩ := hev_grad
      -- Pick `R` large enough that `2 * R ≥ A₀`, `R ≥ R₁`, and `(1 + 1 / γ) * (32 * S / R^2) * C_GN * √(2 S) ≤ η₀ / 2`:
      have hlim_R : Tendsto
          (fun R : ℝ => C_GN * Real.sqrt (2 * S) * ((1 + 1 / γ) * (32 * S / R ^ 2)))
          atTop (𝓝 0) := by
        have hinv : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
        have hrew : (fun R : ℝ => C_GN * Real.sqrt (2 * S) * ((1 + 1 / γ) * (32 * S / R ^ 2))) =
            fun R : ℝ => (C_GN * Real.sqrt (2 * S) * ((1 + 1 / γ) * (32 * S))) * (R ^ 2)⁻¹ := by
          funext R; ring
        rw [hrew]
        simpa using hinv.const_mul (C_GN * Real.sqrt (2 * S) * ((1 + 1 / γ) * (32 * S)))
      rw [Metric.tendsto_atTop] at hlim_R
      obtain ⟨R₂, hR₂⟩ := hlim_R (η₀ / 2) (half_pos hη₀)
      let R : ℝ := max (max R₁ (A₀ / 2 + 1)) (max R₂ 1)
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₂ 1) (le_max_right _ _))
      have hR_ge_R1 : R₁ ≤ R := le_trans (le_max_left R₁ _) (le_max_left _ _)
      have h2R_ge_A0 : A₀ ≤ 2 * R := by
        have h1 : A₀ / 2 + 1 ≤ R := le_trans (le_max_right R₁ _) (le_max_left _ _)
        linarith
      have hR_ge_R2 : R₂ ≤ R := le_trans (le_max_left R₂ 1) (le_max_right _ _)
      -- Apply `gagliardo_nirenberg_L3_4d_compact` on `[-2R, 2R]⁴` to `w(z) := cutoff4D R z * (regRMS z - ε)`:
      let w (z : Pt4) : ℝ := cutoff4D R z * (regRMS U (4 / 5) ε z - ε)
      let dw (k : Fin 4) (z : Pt4) : ℝ :=
        cutoff4DDeriv R k z * (regRMS U (4 / 5) ε z - ε) +
          cutoff4D R z * regRMSDeriv U (4 / 5) ε k z
      have hw_cont : Continuous w :=
        (continuous_cutoff4D R).mul ((continuous_regRMS hstat.1 hr ε).sub continuous_const)
      have hw_nn : ∀ z : Pt4, 0 ≤ w z := fun z =>
        mul_nonneg (cutoff4D_bounds hR_pos z).1
          (sub_nonneg.mpr (regRMS_ge hr (le_of_lt hε) z))
      have hw_bdry : ∀ (k : Fin 4) (y₀ y₁ y₂ : ℝ),
          w (insCoord4 k (-(2 * R)) y₀ y₁ y₂) = 0 ∧ w (insCoord4 k (2 * R) y₀ y₁ y₂) = 0 :=
        fun k y₀ y₁ y₂ => by
          obtain ⟨h1, h2⟩ := cutoff4D_bdry_zero R k y₀ y₁ y₂
          exact ⟨by dsimp only [w]; rw [h1, zero_mul], by dsimp only [w]; rw [h2, zero_mul]⟩
      have hdw_cont : ∀ k : Fin 4, Continuous (dw k) := fun k =>
        ((continuous_cutoff4DDeriv R k).mul ((continuous_regRMS hstat.1 hr ε).sub continuous_const)).add
          ((continuous_cutoff4D R).mul (continuous_regRMSDeriv hstat hδ hδ_lt hr hε k))
      have hdw_deriv : ∀ (k : Fin 4) (y₀ y₁ y₂ t : ℝ),
          HasDerivAt (fun s => w (insCoord4 k s y₀ y₁ y₂))
            (dw k (insCoord4 k t y₀ y₁ y₂)) t := fun k y₀ y₁ y₂ t => by
        dsimp only [w, dw]
        exact (hasDerivAt_cutoff4D_axis R k y₀ y₁ y₂ t).mul
          ((hasDerivAt_regRMS_axis hstat hδ hδ_lt hr hε k y₀ y₁ y₂ t).sub_const ε)
      have hGN := gagliardo_nirenberg_L3_4d_compact (A := 2 * R) (by positivity)
        hw_cont hw_nn hw_bdry hdw_cont hdw_deriv
      -- Lower bound LHS of `hGN` by `boxInt4 R₁ ((regRMS - ε)^3)`:
      have hlhs_le : boxInt4 R₁ (fun z => (regRMS U (4 / 5) ε z - ε) ^ 3) ≤
          boxInt4 (2 * R) (fun z => w z ^ 3) := by
        have h1 : boxInt4 R₁ (fun z => (regRMS U (4 / 5) ε z - ε) ^ 3) ≤
            boxInt4 R₁ (fun z => w z ^ 3) := by
          refine boxInt4_mono_on (le_of_lt hR₁)
            (((continuous_regRMS hstat.1 hr ε).sub continuous_const).pow 3) (hw_cont.pow 3)
            fun x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃ => ?_
          have hcut : cutoff4D R (vec4 x₀ x₁ x₂ x₃) = 1 :=
            cutoff4D_eq_one_on hR_pos fun k => by
              fin_cases k
              · exact ⟨by change -R ≤ vec4 x₀ x₁ x₂ x₃ 0; rw [vec4_0]; linarith [hx₀.1],
                       by change vec4 x₀ x₁ x₂ x₃ 0 ≤ R; rw [vec4_0]; linarith [hx₀.2]⟩
              · exact ⟨by change -R ≤ vec4 x₀ x₁ x₂ x₃ 1; rw [vec4_1]; linarith [hx₁.1],
                       by change vec4 x₀ x₁ x₂ x₃ 1 ≤ R; rw [vec4_1]; linarith [hx₁.2]⟩
              · exact ⟨by change -R ≤ vec4 x₀ x₁ x₂ x₃ 2; rw [vec4_2]; linarith [hx₂.1],
                       by change vec4 x₀ x₁ x₂ x₃ 2 ≤ R; rw [vec4_2]; linarith [hx₂.2]⟩
              · exact ⟨by change -R ≤ vec4 x₀ x₁ x₂ x₃ 3; rw [vec4_3]; linarith [hx₃.1],
                       by change vec4 x₀ x₁ x₂ x₃ 3 ≤ R; rw [vec4_3]; linarith [hx₃.2]⟩
          dsimp only [w]; rw [hcut, one_mul]
        exact le_trans h1 (boxInt4_mono_radius (le_of_lt hR₁) (by linarith)
          (hw_cont.pow 3) fun z => pow_nonneg (hw_nn z) 3)
      -- Upper bound `boxInt4 (2 * R) (w^2) ≤ 2 * S`:
      have hw2_le : boxInt4 (2 * R) (fun z => w z ^ 2) ≤ 2 * S := by
        refine le_trans (boxInt4_mono (by positivity) (hw_cont.pow 2)
          (continuous_smoothedU2 hstat.1 hr) fun z => ?_)
          (boxInt4_smoothedU2_le hstat.1 hr (by positivity))
        dsimp only [w]
        rw [mul_pow]
        have hc2 : cutoff4D R z ^ 2 ≤ 1 := by
          have hb := cutoff4D_bounds hR_pos z
          nlinarith
        have ha2 : (regRMS U (4 / 5) ε z - ε) ^ 2 ≤ smoothedU2 U (4 / 5) z := by
          have h1 := pow_le_pow_left₀ (sub_nonneg.mpr (regRMS_ge (U := U) hr (le_of_lt hε) z))
            (regRMS_sub_le_sqrt (U := U) hr (le_of_lt hε) z) 2
          rwa [Real.sq_sqrt (smoothedU2_nonneg hr z)] at h1
        exact le_trans (mul_le_of_le_one_left (sq_nonneg _) hc2) ha2
      -- Upper bound `boxInt4 (2 * R) (∑ k, dw k ^ 2)` via Young `(p + q)^2 ≤ (1 + 1/γ) p^2 + (1 + γ) q^2`:
      have hgrad_le : boxInt4 (2 * R) (fun z => ∑ k : Fin 4, dw k z ^ 2) ≤
          (1 + 1 / γ) * (32 * S / R ^ 2) +
            (1 + γ) * boxInt4 (2 * R) (fun z => ∑ k : Fin 4, regRMSDeriv U (4 / 5) ε k z ^ 2) := by
        have hpt : ∀ z : Pt4,
            (∑ k : Fin 4, dw k z ^ 2) ≤
              ((1 + 1 / γ) * (16 / R ^ 2)) * smoothedU2 U (4 / 5) z +
                (1 + γ) * ∑ k : Fin 4, regRMSDeriv U (4 / 5) ε k z ^ 2 := fun z => by
          have hyoung : ∀ k : Fin 4,
              dw k z ^ 2 ≤
                (1 + 1 / γ) * (cutoff4DDeriv R k z ^ 2 * (regRMS U (4 / 5) ε z - ε) ^ 2) +
                  (1 + γ) * regRMSDeriv U (4 / 5) ε k z ^ 2 := fun k => by
            dsimp only [dw]
            let p := cutoff4DDeriv R k z * (regRMS U (4 / 5) ε z - ε)
            let q := cutoff4D R z * regRMSDeriv U (4 / 5) ε k z
            have hy : (p + q) ^ 2 ≤ (1 + 1 / γ) * p ^ 2 + (1 + γ) * q ^ 2 := by
              have hdiff : ((1 + 1 / γ) * p ^ 2 + (1 + γ) * q ^ 2) - (p + q) ^ 2 =
                  (1 / γ) * (p - γ * q) ^ 2 := by
                field_simp [ne_of_gt hγ]; ring
              have hnn : 0 ≤ (1 / γ) * (p - γ * q) ^ 2 := by positivity
              linarith only [hdiff, hnn]
            have hq_le : q ^ 2 ≤ regRMSDeriv U (4 / 5) ε k z ^ 2 := by
              dsimp only [q]; rw [mul_pow]
              have hb := cutoff4D_bounds hR_pos z
              exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
            have hp_eq : p ^ 2 = cutoff4DDeriv R k z ^ 2 * (regRMS U (4 / 5) ε z - ε) ^ 2 := by
              dsimp only [p]; ring
            rw [hp_eq] at hy
            exact le_trans hy (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_le (by positivity)))
          refine le_trans (Finset.sum_le_sum fun k _ => hyoung k) ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
          refine add_le_add ?_ le_rfl
          have ha2 : (regRMS U (4 / 5) ε z - ε) ^ 2 ≤ smoothedU2 U (4 / 5) z := by
            have h1 := pow_le_pow_left₀ (sub_nonneg.mpr (regRMS_ge (U := U) hr (le_of_lt hε) z))
              (regRMS_sub_le_sqrt (U := U) hr (le_of_lt hε) z) 2
            rwa [Real.sq_sqrt (smoothedU2_nonneg hr z)] at h1
          have hcut := sum_cutoff4DDeriv_sq_le hR_pos z
          have hm := mul_le_mul hcut ha2 (sq_nonneg _) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 + 1 / γ)
          linarith only [hm2]
        have hc_u : Continuous (fun z : Pt4 =>
            ((1 + 1 / γ) * (16 / R ^ 2)) * smoothedU2 U (4 / 5) z) :=
          continuous_const.mul (continuous_smoothedU2 hstat.1 hr)
        have hc_g : Continuous (fun z : Pt4 =>
            (1 + γ) * ∑ k : Fin 4, regRMSDeriv U (4 / 5) ε k z ^ 2) :=
          continuous_const.mul (continuous_finsetSum Finset.univ fun k _ =>
            (continuous_regRMSDeriv hstat hδ hδ_lt hr hε k).pow 2)
        have hc_ug : Continuous (fun z : Pt4 =>
            ((1 + 1 / γ) * (16 / R ^ 2)) * smoothedU2 U (4 / 5) z +
              (1 + γ) * ∑ k : Fin 4, regRMSDeriv U (4 / 5) ε k z ^ 2) := hc_u.add hc_g
        refine le_trans (boxInt4_mono (by positivity)
          (continuous_finsetSum Finset.univ fun k _ => (hdw_cont k).pow 2) hc_ug hpt) ?_
        rw [boxInt4_add hc_u hc_g, boxInt4_const_mul, boxInt4_const_mul]
        have hu_le := mul_le_mul_of_nonneg_left
          (boxInt4_smoothedU2_le hstat.1 hr (A := 2 * R) (by positivity))
          (by positivity : 0 ≤ (1 + 1 / γ) * (16 / R ^ 2))
        have hrew : ((1 + 1 / γ) * (16 / R ^ 2)) * (2 * S) = (1 + 1 / γ) * (32 * S / R ^ 2) := by ring
        rw [hrew] at hu_le
        exact add_le_add hu_le le_rfl
      have hgrad_A0 := hA₀ (2 * R) h2R_ge_A0
      have hR_tail := hR₂ R hR_ge_R2
      rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (by positivity)] at hR_tail
      have hcomb1 : C_GN * Real.sqrt (boxInt4 (2 * R) (fun z => w z ^ 2)) *
          boxInt4 (2 * R) (fun z => ∑ k : Fin 4, dw k z ^ 2) ≤
          C_GN * Real.sqrt (2 * S) *
            ((1 + 1 / γ) * (32 * S / R ^ 2) + (1 + γ) * (C_grad * ID + η)) := by
        have hm1 : C_GN * Real.sqrt (boxInt4 (2 * R) (fun z => w z ^ 2)) ≤
            C_GN * Real.sqrt (2 * S) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw2_le) (le_of_lt hC_GN_pos)
        have hm2 : boxInt4 (2 * R) (fun z => ∑ k : Fin 4, dw k z ^ 2) ≤
            (1 + 1 / γ) * (32 * S / R ^ 2) + (1 + γ) * (C_grad * ID + η) :=
          le_trans hgrad_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad_A0 (by positivity)))
        exact mul_le_mul hm1 hm2
          (boxInt4_nonneg (by positivity) fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity)
      have hη_bound : C_GN * Real.sqrt (2 * S) * ((1 + γ) * η) ≤ η₀ / 2 := by
        have hle : Real.sqrt (2 * S) ≤ Real.sqrt (2 * S) + 1 := by linarith
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (le_of_lt hC_GN_pos))
          (by positivity : 0 ≤ (1 + γ) * η)
        have heq : C_GN * (Real.sqrt (2 * S) + 1) * ((1 + γ) * η) = η₀ / 2 := by
          dsimp only [η]
          have hden : C_GN * (Real.sqrt (2 * S) + 1) * (1 + γ) ≠ 0 := ne_of_gt (by positivity)
          field_simp [hden]
        linarith only [hm, heq]
      dsimp only [C_GN] at hlhs_le hcomb1 hR_tail hη_bound ⊢
      linarith only [hlhs_le, hGN, hcomb1, hR_tail, hη_bound]
    -- Now send `γ → 0⁺`:
    refine le_of_forall_pos_le_add fun η₁ hη₁ => ?_
    let γ : ℝ := η₁ / (C_GN * Real.sqrt (2 * S) * (C_grad * ID) + 1)
    have hγ : 0 < γ := div_pos hη₁ (by positivity)
    have h1 := hstep_gamma hγ
    have h2 : C_GN * Real.sqrt (2 * S) * (γ * (C_grad * ID)) ≤ η₁ := by
      have hC_grad_nn : 0 ≤ C_grad := by
        have h1m : 0 < 1 - δ := sub_pos.mpr hδ_lt
        dsimp only [C_grad, a_M]; positivity
      have hnum_nn : 0 ≤ C_GN * Real.sqrt (2 * S) * (C_grad * ID) := by positivity
      have hden_pos : 0 < C_GN * Real.sqrt (2 * S) * (C_grad * ID) + 1 := by positivity
      calc C_GN * Real.sqrt (2 * S) * (γ * (C_grad * ID))
          = (C_GN * Real.sqrt (2 * S) * (C_grad * ID)) * γ := by ring
        _ ≤ (C_GN * Real.sqrt (2 * S) * (C_grad * ID) + 1) * γ :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hγ)
        _ = η₁ := by dsimp only [γ]; exact mul_div_cancel₀ _ (ne_of_gt hden_pos)
    linarith only [h1, h2]
  -- Step 2: Pass `ε → 0⁺` at fixed `R₁ > 0` to get `boxInt4 R₁ (fun z => √(U2 z)^3) ≤ C_GN * √(2 S) * (C_grad * ID)`:
  have hstep_R1 : ∀ {R₁ : ℝ}, 0 < R₁ →
      boxInt4 R₁ (fun z => Real.sqrt (smoothedU2 U (4 / 5) z) ^ 3) ≤
        C_GN * Real.sqrt (2 * S) * (C_grad * ID) := by
    intro R₁ hR₁
    refine le_of_forall_pos_le_add fun η₂ hη₂ => ?_
    let Q : ℝ := Real.sqrt (12 * δ)
    have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
    let ε : ℝ := η₂ / ((2 * R₁) ^ 4 * (3 * Q ^ 2) + 1)
    have hε : 0 < ε := div_pos hη₂ (by positivity)
    have hpt_eps : ∀ z : Pt4,
        Real.sqrt (smoothedU2 U (4 / 5) z) ^ 3 - (regRMS U (4 / 5) ε z - ε) ^ 3 ≤
          (3 * Q ^ 2) * ε := fun z => by
      let b : ℝ := Real.sqrt (smoothedU2 U (4 / 5) z)
      let a : ℝ := regRMS U (4 / 5) ε z - ε
      have ha_nn : 0 ≤ a := sub_nonneg.mpr (regRMS_ge hr (le_of_lt hε) z)
      have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
      have hab : a ≤ b := regRMS_sub_le_sqrt hr (le_of_lt hε) z
      have hb_le_Q : b ≤ Q := Real.sqrt_le_sqrt (smoothedU2_le_twelve_mul_defect U hr hδ z)
      have ha_le_Q : a ≤ Q := le_trans hab hb_le_Q
      have hba_le : b - a ≤ ε := by
        have hge : b ≤ regRMS U (4 / 5) ε z :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        dsimp only [a]; linarith only [hge]
      have hid : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
      have hquad : b ^ 2 + b * a + a ^ 2 ≤ 3 * Q ^ 2 := by
        have h1 : b ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hb_nn hb_le_Q 2
        have h2 : b * a ≤ Q ^ 2 := by
          rw [sq]; exact mul_le_mul hb_le_Q ha_le_Q ha_nn hQ_nn
        have h3 : a ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ ha_nn ha_le_Q 2
        linarith only [h1, h2, h3]
      rw [hid]
      calc (b - a) * (b ^ 2 + b * a + a ^ 2)
          ≤ ε * (3 * Q ^ 2) := mul_le_mul hba_le hquad (by positivity) (le_of_lt hε)
        _ = (3 * Q ^ 2) * ε := by ring
    have hdiff_int :
        boxInt4 R₁ (fun z => Real.sqrt (smoothedU2 U (4 / 5) z) ^ 3) -
          boxInt4 R₁ (fun z => (regRMS U (4 / 5) ε z - ε) ^ 3) ≤ η₂ := by
      have hc_lhs : Continuous (fun z : Pt4 => Real.sqrt (smoothedU2 U (4 / 5) z) ^ 3) :=
        (Real.continuous_sqrt.comp (continuous_smoothedU2 hstat.1 hr)).pow 3
      have hc_rhs : Continuous (fun z : Pt4 => (regRMS U (4 / 5) ε z - ε) ^ 3) :=
        ((continuous_regRMS hstat.1 hr ε).sub continuous_const).pow 3
      have hc_diff : Continuous (fun z : Pt4 =>
          Real.sqrt (smoothedU2 U (4 / 5) z) ^ 3 - (regRMS U (4 / 5) ε z - ε) ^ 3) :=
        hc_lhs.sub hc_rhs
      rw [← boxInt4_sub hc_lhs hc_rhs]
      have h1 := boxInt4_mono (le_of_lt hR₁) hc_diff continuous_const hpt_eps
      rw [boxInt4_const] at h1
      have h2 : (2 * R₁) ^ 4 * ((3 * Q ^ 2) * ε) ≤ η₂ := by
        have hden : 0 < (2 * R₁) ^ 4 * (3 * Q ^ 2) + 1 := by positivity
        calc (2 * R₁) ^ 4 * ((3 * Q ^ 2) * ε)
            = ((2 * R₁) ^ 4 * (3 * Q ^ 2)) * ε := by ring
          _ ≤ ((2 * R₁) ^ 4 * (3 * Q ^ 2) + 1) * ε :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε)
          _ = η₂ := by dsimp only [ε]; exact mul_div_cancel₀ _ (ne_of_gt hden)
      linarith only [h1, h2]
    have hmain := hstep_R1_eps hR₁ hε
    linarith only [hdiff_int, hmain]
  -- Step 3: Combine with `tsum_cube_le_rms_cube_add_var` and `boxInt4_laplaceBox4D_var_le` on `[-R₁, R₁]⁴`, then pass `R₁ → ∞`:
  have hH_le : ∀ x : SiteZ4, siteH U x ≤ Real.sqrt 6 * M := fun x => by
    have h1 : siteH U x = Real.sqrt (siteH2 U x) := rfl
    have h2 : Real.sqrt 6 * M = Real.sqrt (12 * δ) := by
      dsimp only [M]
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      congr 1; ring
    rw [h1, h2]
    exact Real.sqrt_le_sqrt (siteH2_le_twelve_mul_defect U hδ x)
  have hdiff_le_ID : (∑' x : SiteZ4, ∑ i : Fin 4, (siteH U (shiftSiteZ4 x i) - siteH U x) ^ 2) ≤ ID := by
    have h := (tsum_weighted_siteH_diff_sq_le U (fun _ => 1) (fun _ => zero_le_one) le_rfl
      (fun _ _ => by simp) (by simpa only [one_mul] using summable_siteD hstat hδ)).2
    simpa only [one_mul] using h
  have hbox_cube_le : ∀ {R₁ : ℝ}, 0 < R₁ →
      (∑' x : SiteZ4, boxInt4 R₁ (laplaceBox4D (4 / 5) x) * siteH U x ^ 3) ≤
        (C_GN * Real.sqrt (2 * S) * C_grad +
          (3 / 2 : ℝ) * (Real.sqrt 6 * M) * (77 / 24 : ℝ)) * ID := by
    intro R₁ hR₁
    have hcont_cube : Continuous (fun z : Pt4 => ∑' x : SiteZ4, laplaceBox4D (4 / 5) x z * siteH U x ^ 3) :=
      continuous_tsum
        (fun x => (continuous_laplaceBox4D (4 / 5) x).mul continuous_const)
        (summable_siteH_cube hstat.1 hδ)
        fun x z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z),
              abs_of_nonneg (pow_nonneg (siteH_nonneg U x) 3)]
          exact mul_le_of_le_one_left (pow_nonneg (siteH_nonneg U x) 3) (laplaceBox4D_le_one hr x z)
    have htsum_eq : (∑' x : SiteZ4, boxInt4 R₁ (laplaceBox4D (4 / 5) x) * siteH U x ^ 3) =
        boxInt4 R₁ (fun z => ∑' x : SiteZ4, laplaceBox4D (4 / 5) x z * siteH U x ^ 3) := by
      rw [boxInt4_tsum (f := fun x z => laplaceBox4D (4 / 5) x z * siteH U x ^ 3) (le_of_lt hR₁)
        (fun x => (continuous_laplaceBox4D (4 / 5) x).mul continuous_const)
        (summable_siteH_cube hstat.1 hδ)
        fun x z => by
          rw [abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr x z),
              abs_of_nonneg (pow_nonneg (siteH_nonneg U x) 3)]
          exact mul_le_of_le_one_left (pow_nonneg (siteH_nonneg U x) 3) (laplaceBox4D_le_one hr x z)]
      refine tsum_congr fun x => ?_
      have hr1 : (fun z => laplaceBox4D (4 / 5) x z * siteH U x ^ 3) =
          fun z => siteH U x ^ 3 * laplaceBox4D (4 / 5) x z := by funext z; ring
      rw [hr1, boxInt4_const_mul]; ring
    rw [htsum_eq]
    -- Pointwise mean-cube bound:
    let V4 (z : Pt4) : ℝ :=
      ∑' x : SiteZ4, laplaceBox4D (4 / 5) x z *
        (siteH U x - ∑' y : SiteZ4, laplaceBox4D (4 / 5) y z * siteH U y) ^ 2
    have hcont_V4 : Continuous V4 := by
      -- Note `V4 z = smoothedU2 U (4 / 5) z - (∑' y, W_{4/5}(y, z) siteH U y)^2`:
      have hcont_mu : Continuous (fun z : Pt4 => ∑' y : SiteZ4, laplaceBox4D (4 / 5) y z * siteH U y) := by
        rw [continuous_iff_continuousAt]
        intro z₀
        -- Split via `siteEquivInt4` or `continuousOn_tsum` on `z ∈ ball z₀ 1` using `W_r(y, z) ≤ e^{4 r} W_r(y, z₀)`:
        let U_ball : Set Pt4 := { z : Pt4 | ∀ k : Fin 4, |z k - z₀ k| < 1 }
        have hopen : IsOpen U_ball := by
          have heq : U_ball = ⋂ k : Fin 4, (fun z : Pt4 => z k) ⁻¹' Metric.ball (z₀ k) 1 := by
            ext z; simp [U_ball, Real.dist_eq]
          rw [heq]
          exact isOpen_iInter_of_finite fun k => Metric.isOpen_ball.preimage (continuous_apply k)
        have hmem : z₀ ∈ U_ball := fun k => by simp
        have hcontOn : ContinuousOn
            (fun z : Pt4 => ∑' y : SiteZ4, laplaceBox4D (4 / 5) y z * siteH U y) U_ball := by
          refine continuousOn_tsum
            (fun y => ((continuous_laplaceBox4D (4 / 5) y).mul continuous_const).continuousOn)
            ((summable_laplaceBox4D hr z₀).mul_left (Real.exp (4 * (4 / 5)) * (Real.sqrt 6 * M)))
            fun y z hz => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laplaceBox4D_nonneg hr y z),
              abs_of_nonneg (siteH_nonneg U y)]
          have hw_le : laplaceBox4D (4 / 5) y z ≤ Real.exp (4 * (4 / 5)) * laplaceBox4D (4 / 5) y z₀ := by
            unfold laplaceBox4D
            have hexp4 : Real.exp (4 * (4 / 5)) = ∏ _k : Fin 4, Real.exp (4 / 5) := by
              rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]; norm_num
            rw [hexp4, ← Finset.prod_mul_distrib]
            refine Finset.prod_le_prod₀ (fun k _ => le_of_lt (laplaceBox1D_pos hr _)) fun k _ => ?_
            have hk := laplaceBox1D_shift_le hr (z₀ k - (y k : ℝ)) (z k - z₀ k) (le_of_lt (hz k))
            simpa only [show z₀ k - (y k : ℝ) + (z k - z₀ k) = z k - (y k : ℝ) by ring] using hk
          calc laplaceBox4D (4 / 5) y z * siteH U y
              ≤ (Real.exp (4 * (4 / 5)) * laplaceBox4D (4 / 5) y z₀) * (Real.sqrt 6 * M) :=
                mul_le_mul hw_le (hH_le y) (siteH_nonneg U y)
                  (mul_nonneg (Real.exp_nonneg _) (laplaceBox4D_nonneg hr y z₀))
            _ = (Real.exp (4 * (4 / 5)) * (Real.sqrt 6 * M)) * laplaceBox4D (4 / 5) y z₀ := by ring
        exact hcontOn.continuousAt (hopen.mem_nhds hmem)
      have hV4_id : V4 = fun z : Pt4 =>
          smoothedU2 U (4 / 5) z - (∑' y : SiteZ4, laplaceBox4D (4 / 5) y z * siteH U y) ^ 2 := by
        funext z
        let W (x : SiteZ4) : ℝ := laplaceBox4D (4 / 5) x z
        have hW_nn : ∀ x, 0 ≤ W x := fun x => laplaceBox4D_nonneg hr x z
        have hW1 : HasSum W 1 := hasSum_laplaceBox4D hr z
        let c : ℝ := ∑' y : SiteZ4, W y * siteH U y
        have hs1 := summable_prob_mul_of_abs_le hW_nn hW1.summable
          (Real.sqrt 6 * M)
          (fun x => by rw [abs_of_nonneg (siteH_nonneg U x)]; exact hH_le x)
        have hs2 : Summable (fun x => W x * siteH U x ^ 2) := by
          simpa only [siteH_sq] using summable_smoothedU2_term hstat.1 hr z
        have hfun : (fun x : SiteZ4 => W x * (siteH U x - c) ^ 2) =
            fun x : SiteZ4 => (W x * siteH U x ^ 2 - 2 * c * (W x * siteH U x)) + c ^ 2 * W x := by
          funext x; ring
        dsimp only [V4, smoothedU2]
        change (∑' x : SiteZ4, W x * (siteH U x - c) ^ 2) =
          (∑' x : SiteZ4, W x * siteH2 U x) - c ^ 2
        rw [hfun,
            Summable.tsum_add (hs2.sub (hs1.mul_left (2 * c))) (hW1.summable.mul_left (c ^ 2)),
            Summable.tsum_sub hs2 (hs1.mul_left (2 * c)),
            tsum_mul_left, tsum_mul_left, hW1.tsum_eq]
        simp_rw [siteH_sq]; ring
      rw [hV4_id]
      exact (continuous_smoothedU2 hstat.1 hr).sub (hcont_mu.pow 2)
    have hpt_cube : ∀ z : Pt4,
        (∑' x : SiteZ4, laplaceBox4D (4 / 5) x z * siteH U x ^ 3) ≤
          Real.sqrt (smoothedU2 U (4 / 5) z) ^ 3 +
            ((3 / 2 : ℝ) * (Real.sqrt 6 * M)) * V4 z := fun z => by
      have h := tsum_cube_le_rms_cube_add_var
        (fun x => laplaceBox4D_nonneg hr x z) (hasSum_laplaceBox4D hr z)
        (siteH_nonneg U) hH_le
      dsimp only at h
      have hu2 : (∑' x : SiteZ4, laplaceBox4D (4 / 5) x z * siteH U x ^ 2) = smoothedU2 U (4 / 5) z := by
        unfold smoothedU2; simp_rw [siteH_sq]
      rw [hu2] at h
      exact h
    have hc_rms3 : Continuous (fun z : Pt4 => Real.sqrt (smoothedU2 U (4 / 5) z) ^ 3) :=
      (Real.continuous_sqrt.comp (continuous_smoothedU2 hstat.1 hr)).pow 3
    have hc_cV4 : Continuous (fun z : Pt4 => ((3 / 2 : ℝ) * (Real.sqrt 6 * M)) * V4 z) :=
      continuous_const.mul hcont_V4
    have hc_sum_cube : Continuous (fun z : Pt4 =>
        Real.sqrt (smoothedU2 U (4 / 5) z) ^ 3 + ((3 / 2 : ℝ) * (Real.sqrt 6 * M)) * V4 z) :=
      hc_rms3.add hc_cV4
    refine le_trans (boxInt4_mono (le_of_lt hR₁) hcont_cube hc_sum_cube hpt_cube) ?_
    rw [boxInt4_add hc_rms3 hc_cV4, boxInt4_const_mul]
    have hvar_box := boxInt4_laplaceBox4D_var_le hr (H := Real.sqrt 6 * M) (A := R₁)
      (by positivity) (le_of_lt hR₁)
      (fun x => by rw [abs_of_nonneg (siteH_nonneg U x)]; exact hH_le x)
      (by simpa only [siteH_sq] using summable_siteH2 hstat.1)
    have h77 : (2 : ℝ) / (4 / 5 : ℝ) ^ 2 + 1 / 12 = 77 / 24 := by norm_num
    rw [h77] at hvar_box
    have hvar_ID : boxInt4 R₁ V4 ≤ (77 / 24 : ℝ) * ID :=
      le_trans hvar_box (mul_le_mul_of_nonneg_left hdiff_le_ID (by norm_num))
    have hm1 := hstep_R1 hR₁
    have hm2 := mul_le_mul_of_nonneg_left hvar_ID (by positivity : 0 ≤ (3 / 2 : ℝ) * (Real.sqrt 6 * M))
    linarith only [hm1, hm2]
  -- Pass `R₁ → ∞` on every finite subset `F : Finset SiteZ4`:
  have hcube_ID : (∑' x : SiteZ4, siteH U x ^ 3) ≤
      (C_GN * Real.sqrt (2 * S) * C_grad +
        (3 / 2 : ℝ) * (Real.sqrt 6 * M) * (77 / 24 : ℝ)) * ID := by
    refine (summable_siteH_cube hstat.1 hδ).tsum_le_of_sum_le fun F => ?_
    have hlim_F : Tendsto
        (fun R₁ : ℝ => ∑ x ∈ F, boxInt4 R₁ (laplaceBox4D (4 / 5) x) * siteH U x ^ 3) atTop
        (𝓝 (∑ x ∈ F, 1 * siteH U x ^ 3)) :=
      tendsto_finsetSum F fun x _ => (tendsto_boxInt4_laplaceBox4D hr x).mul_const (siteH U x ^ 3)
    simp only [one_mul] at hlim_F
    refine le_of_tendsto hlim_F ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R₁ hR₁
    have hs_R1 : Summable (fun x : SiteZ4 => boxInt4 R₁ (laplaceBox4D (4 / 5) x) * siteH U x ^ 3) :=
      Summable.of_nonneg_of_le
        (fun x => mul_nonneg (boxInt4_nonneg (le_of_lt hR₁) fun z => laplaceBox4D_nonneg hr x z)
          (pow_nonneg (siteH_nonneg U x) 3))
        (fun x => mul_le_of_le_one_left (pow_nonneg (siteH_nonneg U x) 3)
          (boxInt4_laplaceBox4D_le_one hr (le_of_lt hR₁) x))
        (summable_siteH_cube hstat.1 hδ)
    exact le_trans (Summable.sum_le_tsum F
      (fun x _ => mul_nonneg (boxInt4_nonneg (le_of_lt hR₁) fun z => laplaceBox4D_nonneg hr x z)
        (pow_nonneg (siteH_nonneg U x) 3)) hs_R1)
      (hbox_cube_le hR₁)
  -- Finally apply `tsum_siteD_le`: `ID ≤ L * ∑' x, siteH U x ^ 3`:
  have hID_le : ID ≤ L * ∑' x : SiteZ4, siteH U x ^ 3 := tsum_siteD_le hstat hδ
  have hC_tot_nn : 0 ≤ C_GN * Real.sqrt (2 * S) * C_grad +
      (3 / 2 : ℝ) * (Real.sqrt 6 * M) * (77 / 24 : ℝ) := by
    have h1m : 0 < 1 - δ := sub_pos.mpr hδ_lt
    dsimp only [C_grad, a_M, M]; positivity
  refine le_trans hcube_ID ?_
  have hm := mul_le_mul_of_nonneg_left hID_le hC_tot_nn
  dsimp only [C_GN, S] at hm ⊢
  linarith only [hm]

/-- If `(∑' x : SiteZ4, siteH U x ^ 3) ≤ c * (∑' x : SiteZ4, siteH U x ^ 3)` with `c < 1`, then
`IsPureGaugeZ4 U`. -/
theorem isPureGaugeZ4_of_siteH_cube_contraction {U : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U) {δ c : ℝ}
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) (hc : c < 1)
    (hle : (∑' x : SiteZ4, siteH U x ^ 3) ≤ c * ∑' x : SiteZ4, siteH U x ^ 3) :
    IsPureGaugeZ4 U := by
  have hnn : 0 ≤ ∑' x : SiteZ4, siteH U x ^ 3 :=
    tsum_nonneg fun x => pow_nonneg (siteH_nonneg U x) 3
  have hcube0 : (∑' x : SiteZ4, siteH U x ^ 3) = 0 := by nlinarith
  have hx0 : ∀ x : SiteZ4, siteH2 U x = 0 := fun x => by
    have hsingle := Summable.le_tsum (summable_siteH_cube hfin hδ) x
      (fun y _ => pow_nonneg (siteH_nonneg U y) 3)
    rw [hcube0] at hsingle
    have hh0 : siteH U x = 0 := by
      have hnn_x := siteH_nonneg U x
      have hp_nn := pow_nonneg hnn_x 3
      have hp0 : siteH U x ^ 3 = 0 := le_antisymm hsingle hp_nn
      by_contra hne
      have hpos : 0 < siteH U x := lt_of_le_of_ne hnn_x (Ne.symm hne)
      linarith [pow_pos hpos 3]
    rw [← siteH_sq, hh0, zero_pow two_ne_zero]
  have hS0 : wilsonDefectActionZ4 U = 0 := by
    have h2S := tsum_siteH2_eq_two_wilsonDefectActionZ4 hfin
    simp_rw [hx0, tsum_zero] at h2S
    linarith only [h2S]
  rw [isPureGaugeZ4_iff_plaquetteDefectZ4_eq_zero (by decide)]
  intro p
  have hp_le := Summable.le_tsum hfin p fun q _ => plaquetteDefectZ4_nonneg (by decide) U q
  have hp_nn := plaquetteDefectZ4_nonneg (by decide) U p
  change plaquetteDefectZ4 U p ≤ wilsonDefectActionZ4 U at hp_le
  linarith only [hp_le, hp_nn, hS0]

/-- **Clause 2 of `Claim.smallCurvatureStationaryActionGapSU2`**:
Every stationary `SU(2)` link configuration on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ 1 / 180000`
and `wilsonDefectActionZ4 U ≤ 12 * π² / 11` is globally pure gauge. -/
theorem small_curvature_vacuum_isolation_twelve_pi_sq_div_eleven
    (U : LinkField (SUN 2)) (hstat : IsStationaryWilsonZ4 U)
    (hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ 1 / 180000)
    (hS : wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11) :
    IsPureGaugeZ4 U := by
  have hcontr := tsum_siteH_cube_four_fifths_contraction hstat
    (δ := 1 / 180000) (by norm_num) (by norm_num) hδ
  dsimp only at hcontr
  refine isPureGaugeZ4_of_siteH_cube_contraction hstat.1 hδ ?_ hcontr
  -- Evaluate `M = √(2 / 180000) = 1 / 300`:
  have hM : Real.sqrt (2 * (1 / 180000 : ℝ)) = 1 / 300 := by
    rw [show (2 : ℝ) * (1 / 180000) = (1 / 300 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  rw [hM]
  -- Cancel `√6` and `π`:
  have hrt6_ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hrt6_sq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have h2S_le : Real.sqrt (2 * wilsonDefectActionZ4 U) ≤ Real.pi * (14771 / 10000 : ℝ) := by
    have h1 : 2 * wilsonDefectActionZ4 U ≤ (Real.pi * (14771 / 10000 : ℝ)) ^ 2 := by
      have h24 : (24 / 11 : ℝ) ≤ (14771 / 10000 : ℝ) ^ 2 := by norm_num
      have hm := mul_le_mul_of_nonneg_left h24 (sq_nonneg Real.pi)
      linarith only [hS, hm]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have haM_le : Real.sqrt ((2 + (1 / 300 : ℝ)) / 3) + (1 / 180000 : ℝ) / (1 - 1 / 180000) ≤
      (24516 / 30000 : ℝ) + (1 / 179999 : ℝ) := by
    have hs : Real.sqrt ((2 + (1 / 300 : ℝ)) / 3) ≤ 24516 / 30000 := by
      have h1 : (2 + (1 / 300 : ℝ)) / 3 ≤ (24516 / 30000 : ℝ) ^ 2 := by norm_num
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have hd : (1 / 180000 : ℝ) / (1 - 1 / 180000) = 1 / 179999 := by norm_num
    linarith only [hs, hd]
  let a_ub : ℝ := (24516 / 30000 : ℝ) + (1 / 179999 : ℝ)
  let C_ub : ℝ := (127 / 1000 : ℝ) / (1 - (1 / 180000 : ℝ)) ^ 2 + (899 / 1000 : ℝ) * a_ub ^ 2
  have hC_le : (127 / 1000 : ℝ) / (1 - (1 / 180000 : ℝ)) ^ 2 +
      (899 / 1000 : ℝ) * (Real.sqrt ((2 + (1 / 300 : ℝ)) / 3) +
        (1 / 180000 : ℝ) / (1 - 1 / 180000)) ^ 2 ≤ C_ub := by
    dsimp only [C_ub]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact pow_le_pow_left₀ (by positivity) haM_le 2
  have hL_eq : 8 / Real.sqrt 6 + 2 * Real.sqrt 6 * (1 / 300 : ℝ) =
      (8 + 12 * (1 / 300 : ℝ)) / Real.sqrt 6 := by
    field_simp [hrt6_ne]
    nlinarith [hrt6_sq]
  rw [hL_eq]
  have hfirst_le :
      ((6561 * Real.sqrt 6) / (65536 * Real.pi)) *
        Real.sqrt (2 * wilsonDefectActionZ4 U) *
        ((127 / 1000 : ℝ) / (1 - (1 / 180000 : ℝ)) ^ 2 +
          (899 / 1000 : ℝ) * (Real.sqrt ((2 + (1 / 300 : ℝ)) / 3) +
            (1 / 180000 : ℝ) / (1 - 1 / 180000)) ^ 2) ≤
      ((6561 * Real.sqrt 6) / 65536) * (14771 / 10000 : ℝ) * C_ub := by
    have hm := mul_le_mul
      (mul_le_mul_of_nonneg_left h2S_le (by positivity : 0 ≤ (6561 * Real.sqrt 6) / (65536 * Real.pi)))
      hC_le (by positivity) (by positivity)
    refine le_trans hm (le_of_eq ?_)
    field_simp [hpi_ne]
  have hprod_le :
      ((((6561 * Real.sqrt 6) / (65536 * Real.pi)) *
          Real.sqrt (2 * wilsonDefectActionZ4 U) *
          ((127 / 1000 : ℝ) / (1 - (1 / 180000 : ℝ)) ^ 2 +
            (899 / 1000 : ℝ) * (Real.sqrt ((2 + (1 / 300 : ℝ)) / 3) +
              (1 / 180000 : ℝ) / (1 - 1 / 180000)) ^ 2) +
        (3 / 2 : ℝ) * (Real.sqrt 6 * (1 / 300 : ℝ)) * (77 / 24 : ℝ)) *
        ((8 + 12 * (1 / 300 : ℝ)) / Real.sqrt 6)) ≤
      ((6561 / 65536 : ℝ) * (8 + 12 * (1 / 300 : ℝ)) * (14771 / 10000 : ℝ) * C_ub +
        (77 / 16 : ℝ) * (8 + 12 * (1 / 300 : ℝ)) * (1 / 300 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right
      (add_le_add hfirst_le (le_refl ((3 / 2 : ℝ) * (Real.sqrt 6 * (1 / 300 : ℝ)) * (77 / 24 : ℝ))))
      (by positivity : 0 ≤ (8 + 12 * (1 / 300 : ℝ)) / Real.sqrt 6)
    refine le_trans hm (le_of_eq ?_)
    field_simp [hrt6_ne]
    nlinarith [hrt6_sq]
  refine lt_of_le_of_lt hprod_le ?_
  dsimp only [C_ub, a_ub]
  norm_num

end TruthMines.Results.YangMills4DStationaryGap
