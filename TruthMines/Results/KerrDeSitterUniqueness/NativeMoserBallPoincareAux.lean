/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserLocalBound3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMoserEnergy3
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! # Segment and affine-volume estimates for the local Poincaré inequality

The elementary convex-domain proof uses the actual Euclidean gradient
and the Jacobian of a dilation. Its constants are deliberately not
optimized. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped ContDiff ENNReal Pointwise
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

/-- Cauchy--Schwarz with the constant function on a finite measure space. -/
theorem sq_integral_le_mass_mul_integral_sq {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] (f : X→ℝ)
    (hf : Integrable f mu) (hf2 : Integrable (fun x=>f x^2) mu) :
    (∫ x,f x ∂mu)^2≤mu.real univ*(∫ x,f x^2 ∂mu) := by
  have hLp : MemLp f 2 mu := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2
  have h1 : MemLp (fun _ : X=>(1:ℝ)) 2 mu := memLp_const _
  have H := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hLp)
    (by simpa only [ENNReal.ofReal_ofNat] using h1)
  simp only [Real.norm_eq_abs,abs_one,mul_one,Real.rpow_two,←Real.sqrt_eq_rpow,
    one_pow,integral_const,smul_eq_mul] at H
  simp only [sq_abs] at H
  have hA := norm_integral_le_integral_norm (μ:=mu) f
  change |∫ x,f x ∂mu|≤∫ x,|f x| ∂mu at hA
  have hJ : 0≤∫ x,f x^2 ∂mu := integral_nonneg fun _=>sq_nonneg _
  have hM : 0≤mu.real univ := ENNReal.toReal_nonneg
  have h := pow_le_pow_left₀ (abs_nonneg _) (hA.trans H) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hJ,Real.sq_sqrt hM,mul_comm] at h
  exact h

def poincareSegment (x y : E) (t : ℝ) : E := (1-t) • x+t • y

theorem poincareSegment_mem_closedBall {x y c : E} {R t : ℝ}
    (hx : x∈closedBall c R) (hy : y∈closedBall c R)
    (ht : t∈Icc (0:ℝ) 1) :
    poincareSegment x y t∈closedBall c R :=
  convex_closedBall c R hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem poincare_segment_difference_sq (w : E→ℝ) (hw : ContDiff ℝ ∞ w)
    (x y : E) :
    (w y-w x)^2≤‖y-x‖^2*(∫ t in Icc (0:ℝ) 1,gradSq w (poincareSegment x y t)) := by
  let D := fun t=>fderiv ℝ w (poincareSegment x y t) (y-x)
  have hseg : Continuous (poincareSegment x y) := by
    unfold poincareSegment
    fun_prop
  have hD : Continuous D :=
    ((hw.continuous_fderiv (by simp)).comp hseg).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun s=>w (poincareSegment x y s)) (D t) t := by
    have ha : HasDerivAt (poincareSegment x y) (y-x) t := by
      have e : poincareSegment x y=fun s=>s • (y-x)+x := by
        funext s
        unfold poincareSegment
        module
      rw [e]
      simpa using ((hasDerivAt_id t).smul_const (y-x)).add_const x
    exact (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ha
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>hd t) (hD.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le (by norm_num),←integral_Icc_eq_integral_Ioc] at hFTC
  simp only [poincareSegment,sub_self,zero_smul,one_smul,zero_add,sub_zero,add_zero] at hFTC
  let mu := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  let _ : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have hmu : mu.real univ=1 := by
    rw [show mu=volume.restrict (Icc (0:ℝ) 1) from rfl,
      measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hi : Integrable D mu := hD.continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : Integrable (fun t=>D t^2) mu :=
    (hD.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hsq := sq_integral_le_mass_mul_integral_sq mu D hi hi2
  rw [hmu,one_mul] at hsq
  change (∫ t in Icc (0:ℝ) 1,D t)^2≤∫ t in Icc (0:ℝ) 1,D t^2 at hsq
  rw [hFTC] at hsq
  have hG : Continuous (fun t=>gradSq w (poincareSegment x y t)) :=
    (gradSq_smooth hw).continuous.comp hseg
  have hm := setIntegral_mono_on hi2
    ((continuous_const.mul hG).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun t _=>show D t^2≤‖y-x‖^2*gradSq w (poincareSegment x y t) by
      rw [gradSq_eq_norm]
      have L := pow_le_pow_left₀ (norm_nonneg (D t))
        ((fderiv ℝ w (poincareSegment x y t)).le_opNorm (y-x)) 2
      rw [mul_pow,Real.norm_eq_abs,sq_abs,mul_comm] at L
      exact L)
  change (∫ t in Icc (0:ℝ) 1,D t^2)≤
    ∫ t in Icc (0:ℝ) 1,‖y-x‖^2*gradSq w (poincareSegment x y t) at hm
  rw [integral_const_mul] at hm
  exact hsq.trans hm

private theorem integral_closedBall_translate (f : E→ℝ) (c a : E) (R : ℝ) :
    (∫ x in closedBall c R,f (x+a))=∫ x in closedBall (c+a) R,f x := by
  have h := (measurePreserving_add_right (volume : Measure E) a).integral_comp
    (Homeomorph.addRight a).measurableEmbedding ((closedBall (c+a) R).indicator f)
  rw [←integral_indicator measurableSet_closedBall,←integral_indicator measurableSet_closedBall]
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  simp [indicator,dist_eq_norm]

/-- Along an affine contraction toward a fixed point of the ball, the
Lebesgue Jacobian is bounded below by `(1/2)^3`. -/
theorem poincare_affine_ball_integral_le (G : E→ℝ) (hG : Continuous G)
    (hG0 : ∀z,0≤G z) {c x : E} {R t : ℝ}
    (_hR : 0≤R) (hx : x∈closedBall c R) (ht : (1/2:ℝ)≤t) (ht' : t≤1) :
    (∫ y in closedBall c R,G (poincareSegment x y t))≤
      8*(∫ y in closedBall c R,G y) := by
  have htp : 0<t := lt_of_lt_of_le (by norm_num) ht
  have hscale := Measure.setIntegral_comp_smul_of_pos (volume : Measure E)
    (fun z=>G (z+(1-t) • x)) (closedBall c R) htp
  rw [smul_closedBall' htp.ne',Real.norm_eq_abs,abs_of_pos htp] at hscale
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at hscale
  rw [integral_closedBall_translate] at hscale
  have hEq : (∫ y in closedBall c R,G (poincareSegment x y t))=
      (t^3)⁻¹*(∫ z in closedBall (t • c+(1-t) • x) (t*R),G z) := by
    rw [←hscale]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y _
    simp [poincareSegment,add_comm]
  have hc : dist (t • c+(1-t) • x) c≤(1-t)*R := by
    rw [dist_eq_norm,show t • c+(1-t) • x-c=(1-t) • (x-c) by module,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht')]
    exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hx)
      (sub_nonneg.mpr ht')
  have hsub : closedBall (t • c+(1-t) • x) (t*R)⊆closedBall c R := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    have hh := dist_triangle z (t • c+(1-t) • x) c
    linarith
  have hI : IntegrableOn G (closedBall c R) volume :=
    hG.continuousOn.integrableOn_compact (isCompact_closedBall c R)
  have hsmall := setIntegral_mono_set hI (ae_of_all _ hG0) (ae_of_all _ hsub)
  have hK : (t^3)⁻¹≤8 := by
    apply (inv_le_iff_one_le_mul₀ (pow_pos htp 3)).2
    have H := pow_le_pow_left₀ (by norm_num : 0≤(1/2:ℝ)) ht 3
    norm_num at H
    linarith
  rw [hEq]
  exact (mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr (pow_nonneg htp.le 3))).trans
    (mul_le_mul_of_nonneg_right hK (integral_nonneg hG0))

end TruthMines.Results.KerrDeSitterUniqueness.MoserLocal
