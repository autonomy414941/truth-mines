/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.LaplaceAnalytic
public import TruthMines.Core.Probability.FreeProbability.HuaPickrell
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The complex Cauchy power integral

The scalar normalization in the complex-charge circular Jacobi
ensemble is a genuine analytic integral. We first obtain the complex
Laplace scale of Euler's Gamma integral and then use convolution and
Fourier inversion of the half-line Gamma kernel. This includes
the singular range of real parts strictly greater than one half.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Complex Real Set Filter MeasureTheory
open scoped Topology FourierTransform BigOperators Convolution NNReal ENNReal ComplexConjugate InnerProductSpace
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Analysis.LaplaceAnalytic

private theorem gamma_scale_integrable (a c : ℝ) (ha : 0<a) (hc : 0<c) :
    IntegrableOn (fun t : ℝ=>t^(a-1)*Real.exp (-(c*t))) (Ioi 0) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=a-1) (b:=c)
    (by norm_num) (by linarith) hc
  simp only [Real.rpow_one,sub_add_cancel,div_one,one_div_one,mul_one] at h
  apply Integrable.of_integral_ne_zero
  have he : (∫ t : ℝ in Ioi 0,t^(a-1)*Real.exp (-(c*t)))=
      ∫ t : ℝ in Ioi 0,t^(a-1)*Real.exp (-c*t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    congr 2 <;> ring
  rw [he,h]
  exact mul_ne_zero (Real.rpow_pos_of_pos hc _).ne' (Real.Gamma_pos_of_pos ha).ne'

private theorem gammaLaplace_norm (a c : ℂ) (t : ℝ) (ht : 0<t) :
    ‖(t:ℂ)^(a-1)*Complex.exp (-(c*(t:ℂ)))‖=t^(a.re-1)*Real.exp (-c.re*t) := by
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.norm_exp]
  simp [Complex.mul_re]

private theorem gammaLaplace_integrable (a c : ℂ) (ha : 0<a.re) (hc : 0<c.re) :
    IntegrableOn (fun t : ℝ=>(t:ℂ)^(a-1)*Complex.exp (-(c*(t:ℂ)))) (Ioi 0) := by
  have hm : ContinuousOn (fun t : ℝ=>(t:ℂ)^(a-1)*Complex.exp (-(c*(t:ℂ)))) (Ioi 0) := by
    refine (continuousOn_of_forall_continuousAt (fun t ht=>?_)).mul (by fun_prop)
    exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)).comp
      Complex.continuous_ofReal.continuousAt
  refine (gamma_scale_integrable a.re c.re ha hc).mono'
    (hm.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [gammaLaplace_norm _ _ _ ht,neg_mul]

private theorem gammaLaplace_analytic (a c : ℂ) (ha : 0<a.re) (hc : 0<c.re) :
    AnalyticAt ℂ (fun z : ℂ=>∫ t : ℝ in Ioi 0,(t:ℂ)^(a-1)*Complex.exp (-(z*(t:ℂ)))) c := by
  let L : ℝ→ℂ→L[ℂ]ℂ := fun t=>(-(t:ℂ)) • ContinuousLinearMap.id ℂ ℂ
  let f : ℝ→ℂ := fun t=>(t:ℂ)^(a-1)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let r : ℝ≥0 := ⟨c.re/2,by positivity⟩
  have hr : 0<(r:ℝ) := by change 0<c.re/2;exact half_pos hc
  have hL : Continuous L := by unfold L;fun_prop
  have hf : ContinuousOn f (Ioi 0) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)).comp
      Complex.continuous_ofReal.continuousAt
  have hnorm (t : ℝ) (ht : 0<t) : ‖L t‖=t := by
    simp [L,norm_smul,Real.norm_of_nonneg ht.le]
  have hInt : Integrable (fun t=>‖f t*Complex.exp (L t c)‖*Real.exp ((r:ℝ)*‖L t‖)) μ := by
    have hscale : Integrable (fun t : ℝ=>t^(a.re-1)*Real.exp (-((c.re-(r:ℝ))*t))) μ :=
      gamma_scale_integrable a.re _ ha (by change 0<c.re-c.re/2;linarith)
    refine hscale.congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have he : L t c= -(c*(t:ℂ)) := by simp [L,mul_comm]
    rw [he,show f t=(t:ℂ)^(a-1) by rfl,gammaLaplace_norm _ _ _ ht,hnorm _ ht,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have h := analyticAt_laplace_of_integrable_exp_margin μ L hL.aestronglyMeasurable f
    (hf.aestronglyMeasurable measurableSet_Ioi) c hr hInt
  have he : (fun z : ℂ=>∫ t,f t*Complex.exp (L t z) ∂μ)=
      fun z : ℂ=>∫ t : ℝ in Ioi 0,(t:ℂ)^(a-1)*Complex.exp (-(z*(t:ℂ))) := by
    funext z
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t=>by simp [f,L,mul_comm])
  rwa [he] at h

/-- Euler Gamma's scaled half-line integral for an arbitrary complex
scale in the right half-plane. Analyticity and the known positive
real-scale identity determine the exact complex continuation. -/
theorem integral_complex_gammaLaplace (a c : ℂ) (ha : 0<a.re) (hc : 0<c.re) :
    (∫ t : ℝ in Ioi 0,(t:ℂ)^(a-1)*Complex.exp (-(c*(t:ℂ))))=c^(-a)*Complex.Gamma a := by
  let S : Set ℂ := {z|0<z.re}
  let F : ℂ→ℂ := fun z=>∫ t : ℝ in Ioi 0,(t:ℂ)^(a-1)*Complex.exp (-(z*(t:ℂ)))
  let G : ℂ→ℂ := fun z=>z^(-a)*Complex.Gamma a
  have hF : AnalyticOnNhd ℂ F S := fun z hz=>gammaLaplace_analytic a z ha hz
  have hG : AnalyticOnNhd ℂ G S := by
    intro z hz
    exact ((analyticAt_id.cpow analyticAt_const) (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).mul analyticAt_const
  have hreal (x : ℝ) (hx : 0<x) : F (x:ℂ)=G (x:ℂ) := by
    unfold F G
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hx,one_div,
      Complex.inv_cpow_ofReal_nonneg hx.le,Complex.cpow_neg]
  have hconn : IsPreconnected S := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1:ℂ)∈S := by simp [S]
  have hcl : (1:ℂ)∈closure ({z|F z=G z}\{(1:ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t : ℝ := 1+ε/2
    have ht : 0<t := by dsimp [t];positivity
    refine ⟨(t:ℂ),⟨hreal t ht,?_⟩,?_⟩
    · intro h
      have hh := congrArg Complex.re h
      simp [t] at hh
      linarith
    · rw [dist_comm,dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_of_nonneg (by dsimp [t];linarith)]
      dsimp [t]
      linarith
  exact hF.eqOn_of_preconnected_of_mem_closure hG hconn h1 hcl hc

private def gammaHalfKernel (a : ℂ) : ℝ→ℂ :=
  (Ioi (0:ℝ)).indicator (fun t=>(t:ℂ)^(a-1)*Complex.exp (-(t:ℂ)))

private theorem integrable_gammaHalfKernel (a : ℂ) (ha : 0<a.re) :
    Integrable (gammaHalfKernel a) := by
  rw [gammaHalfKernel,integrable_indicator_iff measurableSet_Ioi]
  simpa using gammaLaplace_integrable a 1 ha (by simp)

private theorem gammaHalf_positive (a : ℂ) (t : ℝ) (ht : 0<t) :
    gammaHalfKernel a t=(t:ℂ)^(a-1)*Complex.exp (-(t:ℂ)) := Set.indicator_of_mem (show t∈Ioi (0:ℝ) from ht) _

private theorem gammaHalf_nonpositive (a : ℂ) (t : ℝ) (ht : t≤0) :
    gammaHalfKernel a t=0 := Set.indicator_of_notMem (not_lt.mpr ht) _

private theorem gammaHalf_norm (a : ℂ) (t : ℝ) (ht : 0<t) :
    ‖gammaHalfKernel a t‖=t^(a.re-1)*Real.exp (-t) := by
  rw [gammaHalf_positive _ _ ht]
  simpa using gammaLaplace_norm a 1 t ht

private theorem fourier_gammaHalfKernel (a : ℂ) (ha : 0<a.re) (ξ : ℝ) :
    𝓕 (gammaHalfKernel a) ξ=(1+Complex.I*((2*Real.pi*ξ:ℝ):ℂ))^(-a)*Complex.Gamma a := by
  rw [Real.fourier_eq']
  have he : (fun t : ℝ=>Complex.exp ((↑(-2*Real.pi*⟪t,ξ⟫_ℝ))*Complex.I) • gammaHalfKernel a t)=
      (Ioi (0:ℝ)).indicator (fun t=>(t:ℂ)^(a-1)*
        Complex.exp (-((1+Complex.I*((2*Real.pi*ξ:ℝ):ℂ))*(t:ℂ)))) := by
    funext t
    by_cases ht : 0<t
    · rw [gammaHalf_positive _ _ ht,Set.indicator_of_mem (show t∈Ioi (0:ℝ) from ht),smul_eq_mul,← mul_assoc,mul_comm _ ((t:ℂ)^(a-1)),mul_assoc,← Complex.exp_add]
      congr 2
      simp only [Real.inner_apply,Complex.ofReal_mul,Complex.ofReal_neg]
      ring
    · rw [gammaHalf_nonpositive _ _ (not_lt.mp ht),smul_zero,Set.indicator_of_notMem (show t∉Ioi (0:ℝ) from ht)]
  rw [he,integral_indicator measurableSet_Ioi]
  exact integral_complex_gammaLaplace a _ ha (by simp [Complex.mul_re])

/-- Real nonnegative Cauchy weight with a full complex charge. -/
def complexCauchyPower (a : ℂ) (t : ℝ) : ℝ :=
  (1+t^2)^(-a.re)*Real.exp (2*a.im*Complex.arg (1+Complex.I*(t:ℂ)))

theorem complexCauchyPower_norm (a : ℂ) (t : ℝ) :
    complexCauchyPower a t=‖(1+Complex.I*(t:ℂ))^(-a)‖^2 := by
  rw [complexCauchyPower,Complex.norm_cpow_of_ne_zero (scalar_one_add_I_ne_zero t)]
  simp only [Complex.neg_re,Complex.neg_im,mul_neg,Real.exp_neg,div_inv_eq_mul,mul_pow]
  have hp : (‖1+Complex.I*(t:ℂ)‖^(-a.re))^2=(1+t^2)^(-a.re) := by
    calc
      _=(‖1+Complex.I*(t:ℂ)‖^(-a.re))^(2:ℝ) := by norm_num
      _=‖1+Complex.I*(t:ℂ)‖^((-a.re)*2) := (Real.rpow_mul (norm_nonneg _) _ _).symm
      _=‖1+Complex.I*(t:ℂ)‖^(2*(-a.re)) := by congr 1;ring
      _=(‖1+Complex.I*(t:ℂ)‖^(2:ℝ))^(-a.re) := Real.rpow_mul (norm_nonneg _) _ _
      _=_ := by rw [Real.rpow_two,← Complex.normSq_eq_norm_sq,scalar_one_add_I_normSq]
  rw [hp,← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem complexCauchyPower_exp (a : ℂ) (t : ℝ) :
    complexCauchyPower a t=Real.exp (2*((-a)*Complex.log (1+Complex.I*(t:ℂ))).re) := by
  rw [complexCauchyPower_norm,Complex.cpow_def_of_ne_zero (scalar_one_add_I_ne_zero t),
    Complex.norm_exp,← Real.exp_nat_mul]
  congr 1
  simp [mul_comm]

theorem integrable_complexCauchyPower (a : ℂ) (ha : (1/2:ℝ)<a.re) :
    Integrable (complexCauchyPower a) := by
  have hbase : Integrable (fun t : ℝ=>(1+t^2)^(-a.re)) := by
    refine ⟨(show Measurable (fun t : ℝ=>(1+t^2)^(-a.re)) by fun_prop).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm _]
    have he : (fun t : ℝ=>ENNReal.ofReal ‖(1+t^2)^(-a.re)‖)=
        fun t : ℝ=>ENNReal.ofReal ((1+t^2)^(-a.re)) := by
      funext t
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    rw [he,real_cauchy_power_lintegral a.re ha]
    exact ENNReal.ofReal_lt_top
  have hm : Measurable (complexCauchyPower a) := by unfold complexCauchyPower;fun_prop
  refine (hbase.mul_const (Real.exp (2 * |a.im| * Real.pi))).mono' hm.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro t
  rw [complexCauchyPower,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have harg : |Complex.arg (1+Complex.I*(t:ℂ))|≤Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  calc
    _≤2 * |a.im*Complex.arg (1+Complex.I*(t:ℂ))| :=
      by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _≤_ := by rw [abs_mul,← mul_assoc];exact mul_le_mul_of_nonneg_left harg (by positivity : 0≤2*|a.im|)

private def gammaReflected (a : ℂ) (x : ℝ) : ℂ := conj (gammaHalfKernel a (-x))

private theorem integrable_gammaReflected (a : ℂ) (ha : 0<a.re) :
    Integrable (gammaReflected a) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (integrable_gammaHalfKernel a ha))

private theorem fourier_reflect_conj (f : ℝ→ℂ) (ξ : ℝ) :
    𝓕 (fun x=>conj (f (-x))) ξ=conj (𝓕 f ξ) := by
  rw [Real.fourier_eq',Real.fourier_eq',← integral_conj]
  rw [← integral_neg_eq_self (fun x : ℝ=>Complex.exp ((↑(-2*π*⟪x,ξ⟫_ℝ))*Complex.I) • conj (f (-x)))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x=>by
    simp only [Real.inner_apply,smul_eq_mul,map_mul,← Complex.exp_conj,
      map_mul,Complex.conj_ofReal,Complex.conj_I,neg_neg,Complex.ofReal_mul,Complex.ofReal_neg]
    congr 2
    simp only [map_neg,map_ofNat,map_natCast,Complex.conj_ofReal]
    ring)

private def gammaCorr (a : ℂ) : ℝ→ℂ :=
  gammaHalfKernel a ⋆[ContinuousLinearMap.mul ℂ ℂ] gammaReflected a

private theorem integrable_gammaCorr (a : ℂ) (ha : 0<a.re) :
    Integrable (gammaCorr a) :=
  (integrable_gammaHalfKernel a ha).integrable_convolution _ (integrable_gammaReflected a ha)

private theorem gammaCorr_integral (a : ℂ) (x : ℝ) :
    gammaCorr a x=∫ t : ℝ,gammaHalfKernel a t*conj (gammaHalfKernel a (t-x)) := by
  rw [gammaCorr,convolution_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t=>by simp [gammaReflected,neg_sub])

private theorem gammaCorr_reflect (a : ℂ) (x : ℝ) : gammaCorr a (-x)=conj (gammaCorr a x) := by
  rw [gammaCorr_integral,gammaCorr_integral,← integral_conj]
  calc
    _=∫ t : ℝ,gammaHalfKernel a (t-x)*conj (gammaHalfKernel a t) := by
      rw [← integral_add_right_eq_self
        (fun t : ℝ=>gammaHalfKernel a t*conj (gammaHalfKernel a (t- -x))) (-x)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t=>by simp [sub_eq_add_neg])
    _=_ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t=>by simp [mul_comm])

private def gammaCorrForm (a : ℂ) (x y : ℝ) : ℂ :=
  ((↑(y+x):ℂ)^(a-1)*Complex.exp (-((y+x:ℝ):ℂ)))*
    conj ((y:ℂ)^(a-1)*Complex.exp (-(y:ℂ)))

private theorem gammaCorr_right_form (a : ℂ) (x : ℝ) (hx : 0≤x) :
    gammaCorr a x=∫ y : ℝ in Ioi 0,gammaCorrForm a x y := by
  rw [gammaCorr_integral]
  rw [← integral_add_right_eq_self
    (fun t : ℝ=>gammaHalfKernel a t*conj (gammaHalfKernel a (t-x))) x,
      ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [add_sub_cancel_right]
  by_cases hy : 0<y
  · rw [gammaHalf_positive _ _ hy,gammaHalf_positive _ _ (by linarith),
      Set.indicator_of_mem (show y∈Ioi (0:ℝ) from hy),gammaCorrForm]
  · rw [gammaHalf_nonpositive _ _ (not_lt.mp hy),map_zero,mul_zero,Set.indicator_of_notMem (show y∉Ioi (0:ℝ) from hy)]

private theorem gammaCorrForm_norm (a : ℂ) (x y : ℝ) (hx : 0≤x) (hy : 0<y) :
    ‖gammaCorrForm a x y‖=(y+x)^(a.re-1)*y^(a.re-1)*Real.exp (-(2*y+x)) := by
  have h₁ : ‖((↑(y+x):ℂ)^(a-1)*Complex.exp (-((y+x:ℝ):ℂ)))‖=
      (y+x)^(a.re-1)*Real.exp (-(y+x)) := by
    simpa using gammaLaplace_norm a 1 (y+x) (by linarith)
  have h₂ : ‖((y:ℂ)^(a-1)*Complex.exp (-(y:ℂ)))‖=
      y^(a.re-1)*Real.exp (-y) := by simpa using gammaLaplace_norm a 1 y hy
  rw [gammaCorrForm,norm_mul,Complex.norm_conj,h₁,h₂]
  rw [show ((y+x)^(a.re-1)*Real.exp (-(y+x)))*(y^(a.re-1)*Real.exp (-y))=
    (y+x)^(a.re-1)*y^(a.re-1)*(Real.exp (-(y+x))*Real.exp (-y)) by ring,
    ← Real.exp_add]
  congr 2
  ring

private theorem rpow_shift_bound (p x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : 0<y) :
    (y+x)^p≤max 1 (2^p)*(1+y^p) := by
  have hC : (1:ℝ)≤max 1 (2^p) := le_max_left _ _
  have hC0 : (0:ℝ)≤max 1 (2^p) := zero_le_one.trans hC
  have hyp : 0≤y^p := Real.rpow_nonneg hy.le _
  by_cases hp : p≤0
  · have h := Real.rpow_le_rpow_of_nonpos hy (by linarith [hx.1] : y≤y+x) hp
    exact h.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) hC))
  · have hp0 : 0≤p := (lt_of_not_ge hp).le
    by_cases hsmall : y≤1
    · have h2 : (y+x)^p≤2^p := Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) hp0
      exact h2.trans ((le_max_right _ _).trans (le_mul_of_one_le_right hC0 (by linarith)))
    · have hy1 : 1≤y := le_of_lt (lt_of_not_ge hsmall)
      have h2 : (y+x)^p≤(2*y)^p := Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) hp0
      rw [Real.mul_rpow (by positivity) hy.le] at h2
      exact h2.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hyp).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC0))

private def gammaCorrBound (a : ℂ) (y : ℝ) : ℝ :=
  max 1 (2^(a.re-1))*(y^(a.re-1)*Real.exp (-2*y)+y^(2*a.re-2)*Real.exp (-2*y))

private theorem gammaCorrBound_integrable (a : ℂ) (ha : (1/2:ℝ)<a.re) :
    IntegrableOn (gammaCorrBound a) (Ioi 0) := by
  unfold gammaCorrBound
  have h1 := gamma_scale_integrable a.re 2 (by linarith) (by norm_num)
  have h2 := gamma_scale_integrable (2*a.re-1) 2 (by linarith) (by norm_num)
  change Integrable _ (volume.restrict (Ioi (0:ℝ)))
  simpa only [show (2*a.re-1)-1=2*a.re-2 by ring,neg_mul,Pi.add_apply] using
    (h1.add h2).const_mul (max 1 (2^(a.re-1)))

private theorem gammaCorrForm_bound (a : ℂ) (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : 0<y) :
    ‖gammaCorrForm a x y‖≤gammaCorrBound a y := by
  rw [gammaCorrForm_norm _ _ _ hx.1 hy]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rpow_shift_bound (a.re-1) x y hx hy) (Real.rpow_nonneg hy.le (a.re-1)))
    (Real.exp_pos (-(2*y+x))).le
  have he : Real.exp (-(2*y+x))≤Real.exp (-2*y) :=
    Real.exp_le_exp.mpr (by linarith [hx.1])
  refine h.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
  unfold gammaCorrBound
  rw [show (2*a.re-2)= (a.re-1)+(a.re-1) by ring,Real.rpow_add hy]
  ring

private theorem gammaCorr_continuous_right (a : ℂ) (ha : (1/2:ℝ)<a.re) :
    ContinuousWithinAt (gammaCorr a) (Ici 0) 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hbound : Integrable (gammaCorrBound a) μ := gammaCorrBound_integrable a ha
  have hMeas : ∀ᶠ x in 𝓝[Ici (0:ℝ)] 0,AEStronglyMeasurable (gammaCorrForm a x) μ := by
    apply Filter.Eventually.of_forall
    intro x
    exact (by unfold gammaCorrForm;fun_prop : Measurable (gammaCorrForm a x)).aestronglyMeasurable
  have hBd : ∀ᶠ x in 𝓝[Ici (0:ℝ)] 0,∀ᵐ y ∂μ,‖gammaCorrForm a x y‖≤gammaCorrBound a y := by
    have hle : ∀ᶠ x : ℝ in 𝓝[Ici (0:ℝ)] 0,x≤1 :=
      (eventually_le_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (s:=Ici (0:ℝ)),hle] with x hx h1
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    exact gammaCorrForm_bound a x y ⟨hx,h1⟩ hy
  have hLim : ∀ᵐ y ∂μ,Tendsto (fun x=>gammaCorrForm a x y) (𝓝[Ici (0:ℝ)] 0) (𝓝 (gammaCorrForm a 0 y)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    have hc : ContinuousAt (fun x=>gammaCorrForm a x y) 0 := by
      unfold gammaCorrForm
      refine ContinuousAt.mul ?_ continuousAt_const
      refine ContinuousAt.mul ?_ (by fun_prop)
      have hpow : ContinuousAt (fun z : ℂ=>z^(a-1)) ((y+0:ℝ):ℂ) :=
        continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr (by simpa using hy))
      have hbase : ContinuousAt (fun x : ℝ=>((y+x:ℝ):ℂ)) 0 := by fun_prop
      exact ContinuousAt.comp' (f:=fun x : ℝ=>((y+x:ℝ):ℂ)) hpow hbase
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht := tendsto_integral_filter_of_dominated_convergence (gammaCorrBound a) hMeas hBd hbound hLim
  change Tendsto (gammaCorr a) (𝓝[Ici (0:ℝ)] 0) (𝓝 (gammaCorr a 0))
  rw [gammaCorr_right_form a 0 le_rfl]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=Ici (0:ℝ))] with x hx
  exact (gammaCorr_right_form a x hx).symm

private theorem gammaCorr_continuousAt_zero (a : ℂ) (ha : (1/2:ℝ)<a.re) :
    ContinuousAt (gammaCorr a) 0 := by
  rw [continuousAt_iff_continuous_left_right]
  have hR := gammaCorr_continuous_right a ha
  refine ⟨?_,hR⟩
  have hneg : ContinuousWithinAt (fun x : ℝ=>gammaCorr a (-x)) (Iic 0) 0 := by
    have h' : ContinuousWithinAt (gammaCorr a) (Ici 0) (- (0:ℝ)) := by simpa using hR
    exact h'.comp continuous_neg.continuousWithinAt (fun x hx=>by simpa using hx)
  have hc : ContinuousWithinAt (fun x : ℝ=>conj (gammaCorr a (-x))) (Iic 0) 0 :=
    Complex.continuous_conj.continuousAt.comp_continuousWithinAt hneg
  exact hc.congr (fun x _=>by rw [gammaCorr_reflect,conj_conj]) (by rw [gammaCorr_reflect,conj_conj])

private theorem gammaCorr_zero (a : ℂ) (ha : (1/2:ℝ)<a.re) :
    gammaCorr a 0=(2^(-(2*a.re-1))*Real.Gamma (2*a.re-1):ℝ) := by
  rw [gammaCorr_integral]
  simp only [sub_zero,Complex.mul_conj]
  have he : (fun t=>Complex.normSq (gammaHalfKernel a t))=
      (Ioi (0:ℝ)).indicator (fun t=>t^(2*a.re-2)*Real.exp (-2*t)) := by
    funext t
    by_cases ht : 0<t
    · rw [Set.indicator_of_mem (show t∈Ioi (0:ℝ) from ht),Complex.normSq_eq_norm_sq,gammaHalf_norm _ _ ht,mul_pow]
      rw [show (t^(a.re-1))^2=t^(2*a.re-2) by
        calc
          _=(t^(a.re-1))^(2:ℝ) := by norm_num
          _=t^((a.re-1)*2) := (Real.rpow_mul ht.le _ _).symm
          _=_ := by congr 1;ring,
        ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    · rw [gammaHalf_nonpositive _ _ (not_lt.mp ht),Complex.normSq_zero,Set.indicator_of_notMem (show t∉Ioi (0:ℝ) from ht)]
  have hR : (∫ t : ℝ,Complex.normSq (gammaHalfKernel a t))=
      2^(-(2*a.re-1))*Real.Gamma (2*a.re-1) := by
    rw [he,integral_indicator measurableSet_Ioi]
    have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=2*a.re-2) (b:=2)
      (by norm_num) (by linarith) (by norm_num)
    simp only [Real.rpow_one,div_one,one_div_one,mul_one,neg_mul] at h
    convert h using 2 <;> ring
  exact_mod_cast hR

private theorem fourier_gammaCorr (a : ℂ) (ha : (1/2:ℝ)<a.re) (ξ : ℝ) :
    𝓕 (gammaCorr a) ξ=(‖Complex.Gamma a‖^2*complexCauchyPower a (2*π*ξ):ℝ) := by
  have ha0 : 0<a.re := by linarith
  rw [gammaCorr,Real.fourier_mul_convolution_eq (integrable_gammaHalfKernel a ha0)
    (integrable_gammaReflected a ha0)]
  unfold gammaReflected
  rw [fourier_reflect_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,fourier_gammaHalfKernel a ha0,
    norm_mul,mul_pow,← complexCauchyPower_norm, mul_comm]

/-- The exact asymmetric Cauchy power integral, including all
Re(a)>1/2. This is the scalar complex-charge Gamma ratio used in
circular Jacobi normalization. -/
theorem complexCauchyPower_integral (a : ℂ) (ha : (1/2:ℝ)<a.re) :
    (∫ t : ℝ,complexCauchyPower a t)=
      (2*π)*2^(-(2*a.re-1))*Real.Gamma (2*a.re-1)/‖Complex.Gamma a‖^2 := by
  have ha0 : 0<a.re := by linarith
  have hInt : Integrable (𝓕 (gammaCorr a)) := by
    have h := ((integrable_complexCauchyPower a ha).comp_mul_left'
      (show (2*π:ℝ)≠0 by positivity)).const_mul (‖Complex.Gamma a‖^2)
    have h' := Complex.ofRealCLM.integrable_comp h
    refine h'.congr (Filter.Eventually.of_forall ?_)
    intro ξ
    exact (fourier_gammaCorr a ha ξ).symm
  have h := (integrable_gammaCorr a ha0).fourierInv_fourier_eq hInt (gammaCorr_continuousAt_zero a ha)
  rw [Real.fourierInv_eq',gammaCorr_zero a ha] at h
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] at h
  simp_rw [fourier_gammaCorr a ha] at h
  have hR : (∫ v : ℝ,‖Complex.Gamma a‖^2*complexCauchyPower a (2*π*v))=
      2^(-(2*a.re-1))*Real.Gamma (2*a.re-1) := by exact_mod_cast h
  rw [integral_const_mul,Measure.integral_comp_mul_left _ (2*π),smul_eq_mul] at hR
  rw [abs_of_pos (by positivity : 0<(2*π:ℝ)⁻¹)] at hR
  have hΓ : ‖Complex.Gamma a‖≠0 := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos ha0)
  apply (eq_div_iff (pow_ne_zero 2 hΓ)).mpr
  field_simp [Real.pi_ne_zero] at hR ⊢
  nlinarith

end TruthMines.Core.Probability.GaussianSpectral
