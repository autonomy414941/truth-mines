/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLogKernel
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Local signed Poisson sup bound from an L1 mass and an Lp source

The native planar Green estimate and the integrability of every finite
power of the disk logarithm give a sup bound for p > 1, with a constant
independent of the center and the smooth function. The logarithmic
potential is the actual one from the circular Green identity; no sign
of the function or its Laplacian is required. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- All positive finite powers of the logarithm are dominated by
the integrable inverse-distance singularity in dimension two. -/
theorem diskLog_power_le_inverse {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    {y : Plane} (hy : y ∈ ball 0 R) :
    diskLog R y ^ q ≤ q^q * (R * ‖y‖⁻¹) := by
  by_cases hzero : y = 0
  · simp [diskLog, hzero, Real.zero_rpow hq.ne']
  · let a := R / ‖y‖
    have ha : 0 < a := div_pos hR (norm_pos_iff.mpr hzero)
    have hl : 0 ≤ Real.log a := diskLog_nonneg hR hy
    have hb := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha (1/q))
    rw [Real.log_rpow ha] at hb
    have hc := mul_le_mul_of_nonneg_left hb hq.le
    have hd : Real.log a ≤ q * a^(1/q:ℝ) := by
      rw [← mul_assoc, one_div, mul_inv_cancel₀ hq.ne', one_mul] at hc
      simpa only [one_div] using hc.trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)) hq.le)
    have he := Real.rpow_le_rpow hl hd hq.le
    rw [Real.mul_rpow hq.le (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul ha.le, one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one] at he
    simpa only [diskLog, a, div_eq_mul_inv] using he

private theorem diskLog_measurable (R : ℝ) : Measurable (diskLog R) :=
  Real.measurable_log.comp (measurable_const.div continuous_norm.measurable)

/-- The genuine Green logarithm has finite moments of every finite
positive order, uniformly under translation of its disk. -/
theorem diskLog_power_integrableOn {R q : ℝ} (hR : 0 < R) (hq : 0 < q) :
    IntegrableOn (fun y : Plane => diskLog R y ^ q) (ball 0 R) := by
  have hI : IntegrableOn (fun y : Plane => q^q * (R * ‖y‖⁻¹)) (ball 0 R) := by
    unfold IntegrableOn
    simpa only [Real.rpow_neg_one] using
      ((integrableOn_norm_rpow hR (p:=1) (by norm_num)).const_mul R).const_mul (q^q)
  apply hI.mono' ((diskLog_measurable R).pow_const q).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (diskLog_nonneg hR hy) _)]
  exact diskLog_power_le_inverse hR hq hy

/-- An explicit bound sufficient for all conjugate source exponents. -/
theorem diskLog_power_integral_le {R q : ℝ} (hR : 0 < R) (hq : 0 < q) :
    (∫ y in ball (0:Plane) R, diskLog R y ^ q) ≤ q^q * (surfaceMass * R^2) := by
  have hI : IntegrableOn (fun y : Plane => q^q * (R * ‖y‖⁻¹)) (ball 0 R) := by
    unfold IntegrableOn
    simpa only [Real.rpow_neg_one] using
      ((integrableOn_norm_rpow hR (p:=1) (by norm_num)).const_mul R).const_mul (q^q)
  calc
    _ ≤ ∫ y in ball (0:Plane) R, q^q * (R * ‖y‖⁻¹) :=
      setIntegral_mono_on (diskLog_power_integrableOn hR hq) hI measurableSet_ball
        (fun y hy => diskLog_power_le_inverse hR hq hy)
    _ = _ := by
      rw [integral_const_mul, integral_const_mul]
      simp_rw [← Real.rpow_neg_one]
      rw [integral_norm_rpow hR (p:=1) (by norm_num)]
      rw [show (2:ℝ)-1=1 by norm_num, Real.rpow_one, div_one]
      ring

private theorem diskLog_shift_nonneg {R : ℝ} (hR : 0 < R) {z y : Plane}
    (hy : y ∈ ball z R) : 0 ≤ diskLog R (y-z) :=
  diskLog_nonneg hR (by simpa [mem_ball, dist_eq_norm] using hy)

/-- The translated logarithmic kernel belongs to the true restricted
Lebesgue L^q space for every finite q > 0. -/
theorem diskLog_shift_memLp {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (z : Plane) :
    MemLp (fun y => diskLog R (y-z)) (ENNReal.ofReal q) (volume.restrict (ball z R)) := by
  have hI : IntegrableOn (fun y => diskLog R (y-z) ^ q) (ball z R) :=
    integrableOn_ball_translate (diskLog_power_integrableOn hR hq)
  have hm : Measurable (fun y => diskLog R (y-z)) :=
    (diskLog_measurable R).comp (measurable_id.sub measurable_const)
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by simp [hq])
    ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs]
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [abs_of_nonneg (diskLog_shift_nonneg hR hy)]

/-- Hölder for the actual translated disk Green pairing. Both the Lp
source moment and the Lq logarithmic-kernel moment are in area measure. -/
theorem diskLog_holder_bound {R p q : ℝ} (hR : 0 < R)
    (hpq : p.HolderConjugate q) {f : Plane → ℝ} (hf : Continuous f) (z : Plane) :
    (∫ y in ball z R, |f y| * diskLog R (y-z)) ≤
      (∫ y in ball z R, |f y|^p) ^ (1/p:ℝ) *
        (q^q * (surfaceMass * R^2)) ^ (1/q:ℝ) := by
  let μ := (volume : Measure Plane).restrict (ball z R)
  have hF : MemLp (fun y => |f y|) (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hf.abs.aestronglyMeasurable
      (by simp [hpq.pos]) ENNReal.ofReal_ne_top).mp
    simp only [ENNReal.toReal_ofReal hpq.pos.le, Real.norm_eq_abs, abs_abs]
    exact ((hf.abs.rpow_const (fun _ => Or.inr hpq.pos.le)).continuousOn.integrableOn_compact
      (isCompact_closedBall z R)).mono_set ball_subset_closedBall
  have hK : MemLp (fun y => diskLog R (y-z)) (ENNReal.ofReal q) μ :=
    diskLog_shift_memLp hR hpq.symm.pos z
  have hK0 : 0 ≤ᵐ[μ] fun y => diskLog R (y-z) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact diskLog_shift_nonneg hR hy
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hpq
    (Eventually.of_forall fun y => abs_nonneg (f y)) hK0 hF hK
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
    (setIntegral_nonneg measurableSet_ball (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _))
  apply Real.rpow_le_rpow
  · exact setIntegral_nonneg measurableSet_ball
      (fun y hy => Real.rpow_nonneg (diskLog_shift_nonneg hR hy) _)
  · rw [integral_ball_sub_translate (fun y => diskLog R y ^ q)]
    exact diskLog_power_integral_le hR hpq.symm.pos
  · exact div_nonneg (by norm_num) hpq.symm.pos.le

/-- Uniform absolute sup bound on a closed interior subdisk of a locally
smooth signed function, from actual L1 and source Lp bounds on the
double disk. The constant depends only on the displayed four parameters. -/
theorem disk_signed_source_local_sup {R p M N : ℝ}
    (hR : 0<R) (hp : 1<p) (hM : 0≤M) (hN : 0≤N) :
    ∃ C≥0, ∀ (c : Plane) (u : Plane → ℝ),
      ContDiffOn ℝ ∞ u (ball c (3*R)) →
      IntegrableOn (fun z => |u z|) (ball c (2*R)) →
      (∫ z in ball c (2*R), |u z|) ≤ M →
      IntegrableOn (fun z => |Laplacian.laplacian u z|^p) (ball c (2*R)) →
      (∫ z in ball c (2*R), |Laplacian.laplacian u z|^p) ≤ N →
      ∀ x ∈ closedBall c R, |u x| ≤ C := by
  let q := p/(p-1)
  have hp0 : 0<p := by linarith
  have hp1 : 0<p-1 := by linarith
  have hq : 0<q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hp,?_⟩
    unfold q
    field_simp [hp0.ne',hp1.ne']
    ring
  let K := q^q * (surfaceMass * R^2)
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hq.le _) (mul_nonneg surfaceMass_pos.le (sq_nonneg _))
  let C := (2/R^2*M + N^(1/p:ℝ)*K^(1/q:ℝ))/surfaceMass
  have hC : 0≤C := div_nonneg (add_nonneg
    (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) hM)
    (mul_nonneg (Real.rpow_nonneg hN _) (Real.rpow_nonneg hK _))) surfaceMass_pos.le
  refine ⟨C,hC,?_⟩
  intro c u hu huI hMass hfI hSource x hx
  have hx' := mem_closedBall.mp hx
  have hsubR : ball x R ⊆ ball c (2*R) := by
    intro y hy
    apply mem_ball.mpr
    have h := mem_ball.mp hy
    linarith [dist_triangle y x c]
  have hsub2R : ball x (2*R) ⊆ ball c (3*R) := by
    intro y hy
    apply mem_ball.mpr
    have h := mem_ball.mp hy
    linarith [dist_triangle y x c]
  have hMass' : (∫ y in ball x R, |u y|) ≤ M :=
    (setIntegral_mono_set huI (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hsubR)).trans hMass
  have hSource' : (∫ y in ball x R, |Laplacian.laplacian u y|^p) ≤ N :=
    (setIntegral_mono_set hfI (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall hsubR)).trans hSource
  have hu' : ContDiffOn ℝ ∞ u (ball x (2*R)) := hu.mono hsub2R
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension hR (by linarith : R<2*R) hu'
  have hGreen := green_abs_mean_bound hR (by linarith : R<2*R) hu'
  have hEq : (∫ y in ball x R, |Laplacian.laplacian u y| * diskLog R (y-x)) =
      ∫ y in ball x R, |Laplacian.laplacian v y| * diskLog R (y-x) := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    change |Laplacian.laplacian u y| * diskLog R (y-x) =
      |Laplacian.laplacian v y| * diskLog R (y-x)
    rw [hlap hy]
  have hMoment : (∫ y in ball x R, |Laplacian.laplacian v y|^p) ≤ N := by
    refine Eq.trans_le ?_ hSource'
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    change |Laplacian.laplacian v y|^p = |Laplacian.laplacian u y|^p
    rw [hlap hy]
  have hHolder := diskLog_holder_bound hR hpq (laplacian_continuous hv) x
  have hSourceK : (∫ y in ball x R, |Laplacian.laplacian u y| * diskLog R (y-x)) ≤
      N^(1/p:ℝ)*K^(1/q:ℝ) := by
    rw [hEq]
    refine hHolder.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hK _))
    exact Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
      (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)) hMoment (by positivity)
  apply (le_div_iff₀ surfaceMass_pos).mpr
  rw [mul_comm]
  exact hGreen.trans (add_le_add
    (mul_le_mul_of_nonneg_left hMass' (div_nonneg (by norm_num) (sq_nonneg _))) hSourceK)

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
