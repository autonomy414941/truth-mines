module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.BoxRiemannGrid
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.PeriodicWeakCouplingPressure

/-!
# Integrability and controlled clipping of the Wilson dispersion
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open Filter MeasureTheory Set intervalIntegral
open scoped BigOperators ENNReal

/-- The open-box continuum dispersion sampled by the path frequencies. -/
noncomputable def wilsonBoxDispersion (x : Fin 4 → ℝ) : ℝ :=
  4 * ∑ i : Fin 4, Real.sin (Real.pi * x i / 2) ^ 2

theorem continuous_wilsonBoxDispersion : Continuous wilsonBoxDispersion := by
  unfold wilsonBoxDispersion
  fun_prop

theorem wilsonBoxDispersion_le (x : Fin 4 → ℝ) : wilsonBoxDispersion x ≤ 16 := by
  have hS : (∑ i : Fin 4, Real.sin (Real.pi * x i / 2) ^ 2) ≤ ∑ _i : Fin 4, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [Real.sin_sq_add_cos_sq (Real.pi * x i / 2), sq_nonneg (Real.cos (Real.pi * x i / 2))]
  norm_num at hS
  calc
    _ ≤ (4 : ℝ) * 4 := mul_le_mul_of_nonneg_left hS (by norm_num)
    _ = _ := by norm_num

theorem wilsonBoxDispersion_coord_lower {x : Fin 4 → ℝ} (hx : x ∈ Set.Icc 0 1) (i : Fin 4) :
    4 * x i ^ 2 ≤ wilsonBoxDispersion x := by
  have h := Real.le_sin_mul (hx.1 i) (hx.2 i)
  have hs : x i ≤ Real.sin (Real.pi * x i / 2) := by convert h using 2; ring
  unfold wilsonBoxDispersion
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (pow_le_pow_left₀ (hx.1 i) hs 2).trans
    (Finset.single_le_sum (f := fun j => Real.sin (Real.pi * x j / 2) ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i))

theorem monotoneOn_wilsonBoxDispersion : MonotoneOn wilsonBoxDispersion (Set.Icc 0 1) := by
  intro x hx y hy hxy
  unfold wilsonBoxDispersion
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  have hθ₁ : 0 ≤ Real.pi * x i / 2 := div_nonneg (mul_nonneg Real.pi_pos.le (hx.1 i)) (by norm_num)
  have hθ₂ : Real.pi * y i / 2 ≤ Real.pi / 2 := by
    have h : Real.pi * y i ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left (hy.2 i) Real.pi_pos.le
    rw [mul_one] at h
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hθ : Real.pi * x i / 2 ≤ Real.pi * y i / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hxy i) Real.pi_pos.le) (by norm_num)
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hθ₁]) hθ₂ hθ
  have hs₀ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₁ (by linarith [Real.pi_pos, hθ, hθ₂])
  exact pow_le_pow_left₀ hs₀ hs 2

/-- The clipping floor makes the dispersion log continuous on the cube. -/
noncomputable def wilsonBoxClippedLog (n : ℕ) (x : Fin 4 → ℝ) : ℝ :=
  Real.log (max (1 / (n : ℝ) ^ 2) (wilsonBoxDispersion x))

theorem continuous_wilsonBoxClippedLog {n : ℕ} (hn : 0 < n) : Continuous (wilsonBoxClippedLog n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold wilsonBoxClippedLog
  exact (continuous_const.max continuous_wilsonBoxDispersion).log fun x =>
    ((by positivity : 0 < 1 / (n : ℝ) ^ 2).trans_le (le_max_left _ _)).ne'

theorem monotoneOn_wilsonBoxClippedLog {n : ℕ} (hn : 0 < n) :
    MonotoneOn (wilsonBoxClippedLog n) (Set.Icc 0 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro x hx y hy hxy
  unfold wilsonBoxClippedLog
  exact Real.log_le_log ((by positivity : 0 < 1 / (n : ℝ) ^ 2).trans_le (le_max_left _ _))
    (max_le_max le_rfl (monotoneOn_wilsonBoxDispersion hx hy hxy))

theorem wilsonBoxClippedLog_bounds {n : ℕ} (hn : 0 < n) (x : Fin 4 → ℝ) :
    -2 * Real.log n ≤ wilsonBoxClippedLog n x ∧ wilsonBoxClippedLog n x ≤ Real.log 16 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hP : 0 < 1 / (n : ℝ) ^ 2 := by positivity
  have h₁ : Real.log (1 / (n : ℝ) ^ 2) = -2 * Real.log n := by
    rw [one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
    ring
  have h₂ : 1 / (n : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hn')
  unfold wilsonBoxClippedLog
  rw [← h₁]
  exact ⟨Real.log_le_log hP (le_max_left _ _),
    Real.log_le_log (hP.trans_le (le_max_left _ _))
      (max_le (h₂.trans (by norm_num)) (wilsonBoxDispersion_le x))⟩

/-- Under restricted cube volume every coordinate is uniform on the unit
interval. This also supplies the correct null-boundary assertions for the log. -/
theorem boxUnitCube_eval (i : Fin 4) :
    MeasurePreserving (fun x : Fin 4 → ℝ => x i)
      ((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc 0 1))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) := by
  rw [restrict_boxUnitCube_Ioc, volume_pi]
  have hp : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  rw [Measure.restrict_pi_pi (fun _ : Fin 4 => (volume : Measure ℝ)) (fun _ => Set.Ioc (0 : ℝ) 1)]
  exact measurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Ioc 0 1)) i

private theorem integrableOn_boxUnitCube_coord_log (i : Fin 4) :
    IntegrableOn (fun x : Fin 4 → ℝ => Real.log (x i)) (Set.Icc 0 1) :=
  (boxUnitCube_eval i).integrable_comp_of_integrable
    ((intervalIntegrable_log' (a := 0) (b := 1)).1)

private theorem wilsonBoxDispersion_log_lower {x : Fin 4 → ℝ}
    (hx : x ∈ Set.Icc 0 1) {i : Fin 4} (hi : 0 < x i) :
    0 < wilsonBoxDispersion x ∧ 2 * Real.log (x i) ≤ Real.log (wilsonBoxDispersion x) := by
  have h := wilsonBoxDispersion_coord_lower hx i
  have hq : (x i) ^ 2 ≤ wilsonBoxDispersion x := by nlinarith only [h, sq_nonneg (x i)]
  have hp := pow_pos hi 2
  refine ⟨hp.trans_le hq, ?_⟩
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hp hq

theorem integrableOn_wilsonBoxDispersion_log :
    IntegrableOn (fun x : Fin 4 → ℝ => Real.log (wilsonBoxDispersion x)) (Set.Icc 0 1) := by
  let μ := (volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc_pi]⟩
  have hLog : Integrable (fun x : Fin 4 → ℝ => Real.log (x 0)) μ :=
    integrableOn_boxUnitCube_coord_log 0
  have hDom : Integrable (fun x : Fin 4 → ℝ => Real.log 16 - 2 * Real.log (x 0)) μ :=
    (integrable_const _).sub (hLog.const_mul _)
  change Integrable _ μ
  refine hDom.mono' (Real.measurable_log.comp continuous_wilsonBoxDispersion.measurable).aestronglyMeasurable ?_
  have hA : ∀ᵐ x : Fin 4 → ℝ ∂μ, x 0 ∈ Set.Ioc (0 : ℝ) 1 :=
    (boxUnitCube_eval 0).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin 4 → ℝ))) measurableSet_Icc, hA] with x hx h0
  obtain ⟨hp, hl⟩ := wilsonBoxDispersion_log_lower hx h0.1
  have hu := Real.log_le_log hp (wilsonBoxDispersion_le x)
  have hz := Real.log_nonpos h0.1.le h0.2
  have hC : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hl, hC], by linarith only [hu, hz]⟩

/-- Clipping at n^(-2) costs only an explicitly integrated
one-dimensional logarithmic strip, uniformly over the grids. -/
theorem wilsonBoxDispersion_clipping {n : ℕ} (hn : 0 < n) :
    let J := ∫ x in Set.Icc (0 : Fin 4 → ℝ) 1, wilsonBoxClippedLog n x
    0 ≤ J - maxwellDispersionIntegral4D ∧
      J - maxwellDispersionIntegral4D ≤ 2 * (1 + Real.log n) / (n : ℝ) := by
  intro J
  let ρ : ℝ := (n : ℝ)⁻¹
  let μ := (volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc 0 1)
  let ν := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let χ : ℝ → ℝ := (Set.Ioc 0 ρ).indicator (fun t => -2 * Real.log t)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ₀ : 0 < ρ := inv_pos.mpr (zero_lt_one.trans_le hn')
  have hρ₁ : ρ ≤ 1 := by
    rw [show ρ = (1 : ℝ) / (n : ℝ) from (one_div _).symm]
    exact (div_le_one (zero_lt_one.trans_le hn')).mpr hn'
  have hχ : Integrable χ ν :=
    (((intervalIntegrable_log' (a := 0) (b := 1)).1).const_mul (-2)).indicator measurableSet_Ioc
  have hi : Integrable (fun x => wilsonBoxClippedLog n x) μ :=
    (continuous_wilsonBoxClippedLog hn).continuousOn.integrableOn_compact isCompact_Icc
  have hj : Integrable (fun x => Real.log (wilsonBoxDispersion x)) μ :=
    integrableOn_wilsonBoxDispersion_log
  have hdiff : Integrable (fun x => wilsonBoxClippedLog n x - Real.log (wilsonBoxDispersion x)) μ := hi.sub hj
  have hA : ∀ᵐ x : Fin 4 → ℝ ∂μ, x 0 ∈ Set.Ioc (0 : ℝ) 1 :=
    (boxUnitCube_eval 0).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioc)
  have hpoint : ∀ᵐ x ∂μ, 0 ≤ wilsonBoxClippedLog n x - Real.log (wilsonBoxDispersion x) ∧
      wilsonBoxClippedLog n x - Real.log (wilsonBoxDispersion x) ≤ χ (x 0) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin 4 → ℝ))) measurableSet_Icc, hA] with x hx h0
    obtain ⟨hp, hl⟩ := wilsonBoxDispersion_log_lower hx h0.1
    have hz := Real.log_nonpos h0.1.le h0.2
    have hfloor : 1 / (n : ℝ) ^ 2 = ρ ^ 2 := by simp [ρ, one_div, inv_pow]
    by_cases h : ρ ^ 2 ≤ wilsonBoxDispersion x
    · rw [wilsonBoxClippedLog, hfloor, max_eq_right h, sub_self]
      refine ⟨le_rfl, ?_⟩
      by_cases ht : x 0 ∈ Set.Ioc 0 ρ
      · dsimp only [χ]
        rw [Set.indicator_of_mem ht]
        linarith only [hz]
      · simp [χ, ht]
    · have ht : x 0 ∈ Set.Ioc 0 ρ := by
        refine ⟨h0.1, le_of_not_gt fun hgt => h ?_⟩
        have hsq := pow_le_pow_left₀ hρ₀.le hgt.le 2
        have hlower := wilsonBoxDispersion_coord_lower hx 0
        nlinarith only [hsq, hlower, sq_nonneg (x 0)]
      have hd := Real.log_le_log hp (le_of_lt (lt_of_not_ge h))
      have hρlog : Real.log (ρ ^ 2) ≤ 0 := Real.log_nonpos (pow_nonneg hρ₀.le _) (pow_le_one₀ hρ₀.le hρ₁)
      rw [wilsonBoxClippedLog, hfloor, max_eq_left (le_of_lt (lt_of_not_ge h))]
      dsimp only [χ]
      rw [Set.indicator_of_mem ht]
      exact ⟨by linarith only [hd], by linarith only [hl, hρlog]⟩
  have hIntegral :
      (∫ x, χ (x 0) ∂μ) = ∫ t, χ t ∂ν := by
    have hp := boxUnitCube_eval 0
    have hMeas : AEStronglyMeasurable χ (Measure.map (fun x : Fin 4 → ℝ => x 0) μ) := by
      rw [hp.map_eq]
      exact hχ.aestronglyMeasurable
    calc
      _ = ∫ t, χ t ∂(Measure.map (fun x : Fin 4 → ℝ => x 0) μ) :=
        (integral_map hp.measurable.aemeasurable hMeas).symm
      _ = _ := by rw [hp.map_eq]
  have hχIntegral : (∫ t, χ t ∂ν) = 2 * (1 + Real.log n) / (n : ℝ) := by
    dsimp only [χ, ν]
    rw [MeasureTheory.integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hρ₁), MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le hρ₀.le, integral_log_from_zero]
    rw [show Real.log ρ = -Real.log n by simp [ρ, Real.log_inv]]
    change -2 * ((n : ℝ)⁻¹ * -Real.log n - (n : ℝ)⁻¹) = _
    rw [div_eq_mul_inv]
    ring
  have hmain : J - maxwellDispersionIntegral4D =
      ∫ x, wilsonBoxClippedLog n x - Real.log (wilsonBoxDispersion x) ∂μ :=
    (integral_sub hi hj).symm
  rw [hmain]
  refine ⟨integral_nonneg_of_ae (hpoint.mono fun _ hx => hx.1), ?_⟩
  have hcli := (boxUnitCube_eval 0).integrable_comp_of_integrable hχ
  exact (integral_mono_ae hdiff hcli (hpoint.mono fun _ hx => hx.2)).trans
    (hIntegral.trans hχIntegral).le

end TruthMines.YangMills4DPlaquetteCorrelationLength
