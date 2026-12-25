/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.GrossWittenArc

/-! # Explicit semicircle logarithmic potential

The weight 2 Im(v)^2 makes only the second cosine Fourier coefficient
survive. Algebraic conjugate-pole factorizations give the potential
both on and outside the support, including at the endpoints.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

theorem integrable_circleLogKernel_semicircle (u : UN 1) :
    Integrable (circleLogKernel u) semicircleHaar :=
  integrable_circleWeightedHaar continuous_semicircleWeight semicircleWeight_nonneg
    (integrable_circleLogKernel_haar u)

private theorem integrable_log_cos2 (u : UN 1) :
    Integrable (fun v => (un1Entry v^2).re*circleLogKernel u v) (unHaar 1) := by
  have hc : Continuous (fun v : UN 1 => (un1Entry v^2).re) :=
    Complex.continuous_re.comp (continuous_un1Entry.pow 2)
  exact (integrable_circleLogKernel_haar u).bdd_mul hc.aestronglyMeasurable
    (ae_of_all _ (real_harmonic_norm_le 2))

theorem integral_circleLogKernel_semicircle (u : UN 1) :
    (∫ v, circleLogKernel u v ∂semicircleHaar)=(un1Entry u^2).re/4 := by
  unfold semicircleHaar
  rw [integral_circleWeightedHaar continuous_semicircleWeight.measurable semicircleWeight_nonneg]
  simp only [semicircleWeight,sub_mul,one_mul]
  rw [integral_sub (integrable_circleLogKernel_haar u) (integrable_log_cos2 u),
    integral_circleLogKernel_haar]
  simp_rw [mul_comm (un1Entry _^2).re (circleLogKernel u _),
    integral_circleLogKernel_harmonic 2 (by norm_num) u]
  norm_num

theorem integral_regularLogKernel_semicircle {r : ℝ} (hr : 0≤r) (hr1 : r<1) (u : UN 1) :
    (∫ v, regularLogKernel r u v ∂semicircleHaar)=r^2*(un1Entry u^2).re/4 := by
  have hc : Continuous (regularLogKernel r u) :=
    (continuous_regularLogKernel hr hr1).comp (continuous_const.prodMk continuous_id)
  have hc2 : Continuous (fun v : UN 1 => (un1Entry v^2).re) :=
    Complex.continuous_re.comp (continuous_un1Entry.pow 2)
  have hi2 : Integrable (fun v => (un1Entry v^2).re*regularLogKernel r u v) (unHaar 1) :=
    (hc2.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold semicircleHaar
  rw [integral_circleWeightedHaar continuous_semicircleWeight.measurable semicircleWeight_nonneg]
  simp only [semicircleWeight,sub_mul,one_mul]
  rw [integral_sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hi2,
    integral_regularLogKernel hr hr1]
  simp_rw [mul_comm (un1Entry _^2).re (regularLogKernel r u _),
    integral_regularLogKernel_harmonic hr hr1 2 (by norm_num) u]
  norm_num
  ring

def semicircleLog (R x : ℝ) (v : UN 1) : ℝ :=
  Real.log |x-R*(un1Entry v).re|

def semicirclePotential (R x : ℝ) : ℝ :=
  ∫ v, semicircleLog R x v ∂semicircleHaar

theorem measurable_semicircleLog (R x : ℝ) : Measurable (semicircleLog R x) :=
  Real.measurable_log.comp (continuous_abs.comp (continuous_const.sub
    (continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry)))).measurable

theorem semicircleLog_negative (R x : ℝ) (v : UN 1) :
    semicircleLog R x (unitNegative*v)=semicircleLog R (-x) v := by
  rw [semicircleLog,semicircleLog,unitNegative_entry,Complex.neg_re,mul_neg,sub_neg_eq_add]
  rw [show -x-R*(un1Entry v).re= -(x+R*(un1Entry v).re) by ring,abs_neg]

theorem semicirclePotential_even (R x : ℝ) :
    semicirclePotential R (-x)=semicirclePotential R x := by
  unfold semicirclePotential
  rw [← integral_semicircle_negative (semicircleLog R x)]
  simp_rw [semicircleLog_negative]

private theorem semicircleLog_inside_ae {R x : ℝ} (hR : 0<R) (hx : |x/R|≤1) :
    let w := semicircleUnit (x/R) hx
    semicircleLog R x =ᵐ[semicircleHaar] fun v =>
      Real.log (R/2)+circleLogKernel w v+circleLogKernel (unitConjugate w) v := by
  let w := semicircleUnit (x/R) hx
  filter_upwards [ae_realCoordinate_ne semicircleHaar (x/R)] with v hv
  change semicircleLog R x v=Real.log (R/2)+circleLogKernel w v+
    circleLogKernel (unitConjugate w) v
  have hw : (un1Entry w).re=x/R := semicircleUnit_re _ _
  have hvc : v≠w := fun h => hv (h ▸ hw)
  have hvc' : v≠unitConjugate w := by
    intro h
    apply hv
    rw [h,unitConjugate_re,hw]
  have h1 : ‖un1Entry w-un1Entry v‖≠0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hvc (un1Entry_injective h.symm)))
  have h2 : ‖un1Entry (unitConjugate w)-un1Entry v‖≠0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hvc' (un1Entry_injective h.symm)))
  have hp := norm_sub_mul_norm_sub_star (un1Entry_norm v) (un1Entry_norm w)
  rw [← unitConjugate_entry,hw,norm_sub_rev (un1Entry v) (un1Entry w),
    norm_sub_rev (un1Entry v) (un1Entry (unitConjugate w))] at hp
  have he : |x-R*(un1Entry v).re| =
      (R/2)*(‖un1Entry w-un1Entry v‖*‖un1Entry (unitConjugate w)-un1Entry v‖) := by
    rw [hp,show x-R*(un1Entry v).re=R*(x/R-(un1Entry v).re) by field_simp,
      abs_mul,abs_of_nonneg hR.le,abs_sub_comm (x/R) (un1Entry v).re]
    ring
  rw [semicircleLog,he,Real.log_mul (by positivity) (mul_ne_zero h1 h2),Real.log_mul h1 h2,
    circleLogKernel,circleLogKernel]
  ring

theorem integrable_semicircleLog_inside {R x : ℝ} (hR : 0<R) (hx : |x/R|≤1) :
    Integrable (semicircleLog R x) semicircleHaar := by
  let w := semicircleUnit (x/R) hx
  exact (((integrable_const _).add (integrable_circleLogKernel_semicircle w)).add
    (integrable_circleLogKernel_semicircle (unitConjugate w))).congr
      (semicircleLog_inside_ae hR hx).symm

theorem semicirclePotential_inside {R x : ℝ} (hR : 0<R) (hx : |x/R|≤1) :
    semicirclePotential R x=Real.log (R/2)+(x/R)^2-1/2 := by
  let w := semicircleUnit (x/R) hx
  unfold semicirclePotential
  rw [integral_congr_ae (semicircleLog_inside_ae hR hx)]
  change (∫ v, Real.log (R/2)+circleLogKernel w v+
    circleLogKernel (unitConjugate w) v ∂semicircleHaar)=_
  have hi : Integrable (fun v => Real.log (R/2)+circleLogKernel w v) semicircleHaar :=
    (integrable_const _).add (integrable_circleLogKernel_semicircle w)
  rw [integral_add hi (integrable_circleLogKernel_semicircle (unitConjugate w)),
    integral_add (integrable_const _) (integrable_circleLogKernel_semicircle w),
    integral_circleLogKernel_semicircle,integral_circleLogKernel_semicircle]
  have h1 := real_sq_eq_harmonic (un1Entry_norm w)
  have h2 := real_sq_eq_harmonic (un1Entry_norm (unitConjugate w))
  have hw : (un1Entry w).re=x/R := semicircleUnit_re _ _
  rw [unitConjugate_re,hw] at h2
  rw [hw] at h1
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  change Real.log (R/2)+(un1Entry w^2).re/4+
    (un1Entry (unitConjugate w)^2).re/4=_
  linarith

/-- The larger real root satisfying a+a⁻¹=2s for s>1. -/
def exteriorRoot (s : ℝ) : ℝ := s+Real.sqrt (s^2-1)

theorem exteriorRoot_gt_one {s : ℝ} (hs : 1<s) : 1<exteriorRoot s := by
  unfold exteriorRoot
  linarith [Real.sqrt_nonneg (s^2-1)]

theorem exteriorRoot_inv {s : ℝ} (hs : 1<s) :
    (exteriorRoot s)⁻¹=s-Real.sqrt (s^2-1) := by
  have hsq := Real.sq_sqrt (show 0≤s^2-1 by nlinarith)
  have hne := (lt_trans zero_lt_one (exteriorRoot_gt_one hs)).ne'
  apply (mul_eq_one_iff_inv_eq₀ hne).mp
  unfold exteriorRoot
  nlinarith

theorem exteriorRoot_add_inv {s : ℝ} (hs : 1<s) :
    exteriorRoot s+(exteriorRoot s)⁻¹=2*s := by
  rw [exteriorRoot_inv hs,exteriorRoot]
  ring

private theorem un1Entry_one_local : un1Entry (1:UN 1)=1 := by simp [un1Entry]

private theorem norm_one_sub_unit_sq (v : UN 1) :
    ‖1-un1Entry v‖^2=2-2*(un1Entry v).re := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,un1Entry_norm,norm_one,one_pow,one_mul,Complex.conj_re]
  ring

theorem semicircleLog_outside {R x : ℝ} (hR : 0<R) (hx : R<x) (v : UN 1) :
    let a := exteriorRoot (x/R)
    semicircleLog R x v =
      Real.log (R*a/2)+2*regularLogKernel a⁻¹ 1 v := by
  let a := exteriorRoot (x/R)
  have hs : 1<x/R := (lt_div_iff₀ hR).2 (by simpa using hx)
  have ha1 : 1<a := exteriorRoot_gt_one hs
  have ha : 0<a := lt_trans zero_lt_one ha1
  have hsum := exteriorRoot_add_inv hs
  change a+a⁻¹=2*(x/R) at hsum
  have hr : 0<a⁻¹ := inv_pos.mpr ha
  have hr1 : a⁻¹<1 := inv_lt_one_of_one_lt₀ ha1
  have hv := le_abs_self (un1Entry v).re |>.trans (Complex.abs_re_le_norm _)
  rw [un1Entry_norm] at hv
  have hpos : 0<x-R*(un1Entry v).re := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hv)]
  have hnorm : ‖1-(a⁻¹:ℝ)*((1:ℂ))*star (un1Entry v)‖^2 =
      1-2*a⁻¹*(un1Entry v).re+(a⁻¹)^2 := by
    have hh := regularArg_norm_sq (a⁻¹) 1 v
    rw [un1Entry_one_local,norm_one_sub_unit_sq] at hh
    nlinarith
  have he : x-R*(un1Entry v).re =
      (R*a/2)*‖1-(a⁻¹:ℝ)*((1:ℂ))*star (un1Entry v)‖^2 := by
    rw [hnorm]
    have hmul : a*a⁻¹=1 := mul_inv_cancel₀ ha.ne'
    have hsum' : R*(a+a⁻¹)=2*x := by rw [hsum]; field_simp
    linear_combination (R*(un1Entry v).re)*hmul-(R*a⁻¹/2)*hmul-hsum'/2
  have harg : 1-(a⁻¹:ℝ)*((1:ℂ))*star (un1Entry v)≠0 := by
    have h := regularLogKernel_arg_ne_zero hr.le hr1 (1:UN 1) v
    rwa [un1Entry_one_local] at h
  change semicircleLog R x v=Real.log (R*a/2)+2*regularLogKernel a⁻¹ 1 v
  rw [semicircleLog,abs_of_nonneg hpos.le,he,
    Real.log_mul (by positivity) (pow_ne_zero _ (norm_ne_zero_iff.mpr harg)),Real.log_pow,
    regularLogKernel,un1Entry_one_local]
  norm_num

theorem integrable_semicircleLog_outside {R x : ℝ} (hR : 0<R) (hx : R<x) :
    Integrable (semicircleLog R x) semicircleHaar := by
  let a := exteriorRoot (x/R)
  have ha : 1<a := exteriorRoot_gt_one ((lt_div_iff₀ hR).2 (by simpa using hx))
  have hpos : 0<a⁻¹ := inv_pos.mpr (lt_trans zero_lt_one ha)
  have hr1 : a⁻¹<1 := inv_lt_one_of_one_lt₀ ha
  have hc : Continuous (regularLogKernel a⁻¹ 1) :=
    (continuous_regularLogKernel hpos.le hr1).comp (continuous_const.prodMk continuous_id)
  apply Integrable.congr ((integrable_const (Real.log (R*a/2))).add
    ((hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul 2))
  filter_upwards [] with v
  exact (semicircleLog_outside hR hx v).symm

theorem semicirclePotential_outside {R x : ℝ} (hR : 0<R) (hx : R<x) :
    semicirclePotential R x=Real.log (R*exteriorRoot (x/R)/2)+(exteriorRoot (x/R))⁻¹^2/2 := by
  let a := exteriorRoot (x/R)
  have ha : 1<a := exteriorRoot_gt_one ((lt_div_iff₀ hR).2 (by simpa using hx))
  have hpos : 0<a⁻¹ := inv_pos.mpr (lt_trans zero_lt_one ha)
  have hr1 : a⁻¹<1 := inv_lt_one_of_one_lt₀ ha
  have hc : Continuous (regularLogKernel a⁻¹ 1) :=
    (continuous_regularLogKernel hpos.le hr1).comp (continuous_const.prodMk continuous_id)
  unfold semicirclePotential
  simp_rw [semicircleLog_outside hR hx]
  rw [integral_add (integrable_const _)
    ((hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul 2),
    integral_const_mul,integral_regularLogKernel_semicircle hpos.le hr1,un1Entry_one_local]
  simp
  ring

theorem integrable_semicircleLog {R x : ℝ} (hR : 0<R) :
    Integrable (semicircleLog R x) semicircleHaar := by
  by_cases hx : |x/R|≤1
  · exact integrable_semicircleLog_inside hR hx
  · rcases lt_or_ge x 0 with hneg|hpos
    · have hRx : R< -x := by
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hneg.le hR.le)] at hx
        have h := lt_of_not_ge hx
        have hh := (lt_div_iff₀ hR).mp (show 1< -x/R by rwa [neg_div])
        simpa using hh
      have hi := integrable_semicircleLog_outside hR hRx
      have hj : Integrable (fun v => semicircleLog R (-x) (unitNegative*v)) semicircleHaar := by
        -- Haar translation preserves the semicircle law (bounded weight and invariance).
        unfold semicircleHaar circleWeightedHaar at hi ⊢
        have hm : Measurable (fun v => ENNReal.ofReal (semicircleWeight v)) :=
          ENNReal.measurable_ofReal.comp continuous_semicircleWeight.measurable
        rw [integrable_withDensity_iff_integrable_smul' hm
          (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hi ⊢
        apply Integrable.congr ((measurePreserving_mul_left (unHaar 1) unitNegative).integrable_comp_of_integrable hi)
        filter_upwards [] with v
        simp [semicircleWeight_negative]
      simpa [semicircleLog_negative] using hj
    · have hRx : R<x := by
        rw [abs_of_nonneg (div_nonneg hpos hR.le)] at hx
        simpa using (lt_div_iff₀ hR).mp (lt_of_not_ge hx)
      exact integrable_semicircleLog_outside hR hRx

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
