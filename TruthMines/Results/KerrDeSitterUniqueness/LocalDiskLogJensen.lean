/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLogKernel

/-! # Jensen bound for an actual small-mass logarithmic potential

This is the elementary Jensen mechanism of Brezis--Merle (1991, Theorem 1),
applied to positive logarithmic potentials. The outer integration measure
can be area measure or arclength on a line. -/

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem diskLog_le_majorant_mul_two {D : ℝ} (hD : 0 < D) {x : Plane}
    (hx : x∈ball 0 D) :
    diskLog D x ≤ 2 * logKernelMajorant D x := by
  have h := Real.add_one_le_exp ((1/2:ℝ) * diskLog D x)
  have h' := exp_diskLog_le_majorant hD (p:=1/2) (by norm_num) le_rfl hx
  linarith

/-- Jensen at one point, for the genuine (unnormalized) source measure. -/
theorem exp_logPotential_le_average (ν : Measure Plane) [IsFiniteMeasure ν] [NeZero ν]
    {D s : ℝ} (hD : 0 < D) (hs : 0 ≤ s)
    (hsmall : s * ν.real univ ≤ surfaceMass / 2) (x : Plane)
    (hx : ∀ᵐ y ∂ν, y-x ∈ ball 0 D)
    (hi : Integrable (fun y => logKernelMajorant D (y-x)) ν) :
    Real.exp (s / surfaceMass * (∫ y, diskLog D (y-x) ∂ν)) ≤
      (ν.real univ)⁻¹ * ∫ y, logKernelMajorant D (y-x) ∂ν := by
  let M := ν.real univ
  let p := s*M/surfaceMass
  have hM : 0 < M := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (NeZero.ne ν))
    (measure_ne_top ν univ)
  have hp : 0 ≤ p := div_nonneg (mul_nonneg hs hM.le) surfaceMass_pos.le
  have hp' : p ≤ 1/2 := by
    apply (div_le_iff₀ surfaceMass_pos).2
    dsimp [p,M]
    linarith
  have hm : Measurable (fun y => diskLog D (y-x)) :=
    Real.measurable_log.comp (measurable_const.div (continuous_norm.comp
      (continuous_id.sub continuous_const)).measurable)
  have hl : Integrable (fun y => diskLog D (y-x)) ν := by
    apply (hi.const_mul 2).mono' hm.aestronglyMeasurable
    filter_upwards [hx] with y hy
    simpa [Real.norm_eq_abs,abs_of_nonneg (diskLog_nonneg hD hy)] using diskLog_le_majorant_mul_two hD hy
  have he : Integrable (fun y => Real.exp (p*diskLog D (y-x))) ν := by
    apply hi.mono' (Real.continuous_exp.measurable.comp (measurable_const.mul hm)).aestronglyMeasurable
    filter_upwards [hx] with y hy
    simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using exp_diskLog_le_majorant hD hp hp' hy
  have hj := convexOn_exp.map_average_le (μ:=ν)
    (f:=fun y => p*diskLog D (y-x)) Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) (hl.const_mul p) he
  rw [average_eq, average_eq, integral_const_mul, smul_eq_mul, smul_eq_mul] at hj
  have hcoef : (ν.real univ)⁻¹ * (p * ∫ y, diskLog D (y-x) ∂ν) =
      s/surfaceMass*(∫ y, diskLog D (y-x) ∂ν) := by
    dsimp [p,M] at *
    field_simp [hM.ne',surfaceMass_pos.ne']
  rw [hcoef] at hj
  refine hj.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM.le))
  apply integral_mono_ae he hi
  filter_upwards [hx] with y hy
  exact exp_diskLog_le_majorant hD hp hp' hy

/-- The integrated small-mass potential estimate. The outer variable has
any finite measure with a measurable spatial evaluation map. The uniform
kernel integral bound is supplied by the plane and line estimates. -/
theorem exponential_integral_of_log_bound {α : Type*} [MeasurableSpace α]
    (μtarget : Measure α) [IsFiniteMeasure μtarget] (ν : Measure Plane) [IsFiniteMeasure ν]
    {D s A C : ℝ} (hD : 0 < D) (hs : 0 ≤ s) (_hC : 0 ≤ C)
    (hsmall : s * ν.real univ ≤ surfaceMass / 2)
    (z : α → Plane) (hz : Measurable z) (Q : α → ℝ) (hQ : Measurable Q)
    (hμtargetmass : μtarget.real univ ≤ C)
    (hpoint : ∀ᵐ t ∂μtarget, (∀ᵐ y ∂ν, y-z t ∈ ball 0 D) ∧
      Q t ≤ A+(∫ y, diskLog D (y-z t) ∂ν)/surfaceMass)
    (hsource : ∀ᵐ y ∂ν, Integrable (fun t => logKernelMajorant D (y-z t)) μtarget ∧
      (∫ t, logKernelMajorant D (y-z t) ∂μtarget) ≤ C) :
    Integrable (fun t => Real.exp (s*Q t)) μtarget ∧
      (∫ t, Real.exp (s*Q t) ∂μtarget) ≤ Real.exp (s*A)*C := by
  by_cases hν : ν=0
  · subst ν
    have hle : ∀ᵐ t ∂μtarget, Real.exp (s*Q t) ≤ Real.exp (s*A) := by
      filter_upwards [hpoint] with t ht
      have hq : Q t ≤ A := by simpa using ht.2
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq hs)
    have hi : Integrable (fun t => Real.exp (s*Q t)) μtarget := by
      apply (integrable_const (Real.exp (s*A))).mono'
        (Real.continuous_exp.measurable.comp (measurable_const.mul hQ)).aestronglyMeasurable
      filter_upwards [hle] with t ht
      simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using ht
    refine ⟨hi,?_⟩
    calc
      _ ≤ ∫ t, Real.exp (s*A) ∂μtarget := integral_mono_ae hi (integrable_const _) hle
      _ = Real.exp (s*A)*μtarget.real univ := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hμtargetmass (Real.exp_pos _).le
  let : NeZero ν := ⟨hν⟩
  let F (p : Plane × α) := logKernelMajorant D (p.1-z p.2)
  have hF : Measurable F := (logKernelMajorant_measurable D).comp
    (measurable_fst.sub (hz.comp measurable_snd))
  have hi : Integrable F (ν.prod μtarget) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨hsource.mono fun y hy => hy.1,?_⟩
    apply (integrable_const C).mono' hF.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [hsource] with y hy
    have he : (∫ t, ‖F (y,t)‖ ∂μtarget) = ∫ t, logKernelMajorant D (y-z t) ∂μtarget := by
      apply integral_congr_ae
      filter_upwards with t
      change ‖logKernelMajorant D (y-z t)‖ = _
      rw [Real.norm_eq_abs,abs_of_nonneg (logKernelMajorant_nonneg hD.le _)]
    rw [he,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun t => logKernelMajorant_nonneg hD.le _)]
    exact hy.2
  let B (t : α) := Real.exp (s*A) * (ν.real univ)⁻¹ * ∫ y, F (y,t) ∂ν
  have hB : Integrable B μtarget := hi.integral_prod_right.const_mul _
  have hM : 0 < ν.real univ := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hν) (measure_ne_top ν univ)
  have hle : ∀ᵐ t ∂μtarget, Real.exp (s*Q t) ≤ B t := by
    filter_upwards [hpoint,hi.prod_left_ae] with t ht hti
    have hj := exp_logPotential_le_average ν hD hs hsmall (z t) ht.1 hti
    calc
      _ ≤ Real.exp (s*(A+(∫ y, diskLog D (y-z t) ∂ν)/surfaceMass)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hs)
      _ = Real.exp (s*A)*Real.exp (s/surfaceMass*(∫ y, diskLog D (y-z t) ∂ν)) := by
        rw [mul_add, Real.exp_add]
        rw [show s*((∫ y, diskLog D (y-z t) ∂ν)/surfaceMass) =
          s/surfaceMass*(∫ y, diskLog D (y-z t) ∂ν) by ring]
      _ ≤ _ := by
        dsimp [B,F]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le
  have hQint : Integrable (fun t => Real.exp (s*Q t)) μtarget := by
    apply hB.mono' (Real.continuous_exp.measurable.comp (measurable_const.mul hQ)).aestronglyMeasurable
    filter_upwards [hle] with t ht
    simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using ht
  refine ⟨hQint,?_⟩
  calc
    _ ≤ ∫ t, B t ∂μtarget := integral_mono_ae hQint hB hle
    _ = Real.exp (s*A)*(ν.real univ)⁻¹ * ∫ y, ∫ t, F (y,t) ∂μtarget ∂ν := by
      unfold B
      rw [integral_const_mul, ← integral_integral_swap hi]
    _ ≤ Real.exp (s*A)*(ν.real univ)⁻¹ * ∫ y, C ∂ν := by
      apply mul_le_mul_of_nonneg_left
      · exact integral_mono_ae hi.integral_prod_left (integrable_const C) (hsource.mono fun y hy => hy.2)
      · positivity
    _ = Real.exp (s*A)*C := by
      simp only [integral_const,smul_eq_mul]
      field_simp [hM.ne']

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
