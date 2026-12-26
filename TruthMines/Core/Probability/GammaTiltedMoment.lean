/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Exact integer complex Laplace integrals and tilted gamma moments -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Complex Real Filter Set Finset Matrix
open scoped BigOperators NNReal ENNReal Topology
namespace TruthMines.Core.Probability.GaussianSpectral

theorem complexLaplace_norm (n : ℕ) (b : ℂ) {x : ℝ} (hx : 0≤x) :
    ‖(x:ℂ)^n*Complex.exp (-b*(x:ℂ))‖=x^n*Real.exp (-b.re*x) := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_eq_self.mpr hx,
    Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem complexLaplace_integrable (n : ℕ) (b : ℂ) (hb : 0<b.re) :
    IntegrableOn (fun x : ℝ=>(x:ℂ)^n*Complex.exp (-b*(x:ℂ))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(n:ℝ)) (p:=1) (b:=b.re)
    (by linarith [show 0≤(n:ℝ) by positivity]) one_pos hb
  have h' : IntegrableOn (fun x : ℝ=>x^n*Real.exp (-b.re*x)) (Ioi 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one] using h
  refine h'.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact le_of_eq (complexLaplace_norm n b hx.le)

theorem complexLaplace_tendsto (n : ℕ) (b : ℂ) (hb : 0<b.re) :
    Tendsto (fun x : ℝ=>(x:ℂ)^n*Complex.exp (-b*(x:ℂ))) atTop (𝓝 0) := by
  have he : (fun x : ℝ=>x^(n:ℝ)*Real.exp (-b.re*x)) =ᶠ[atTop]
      (fun x : ℝ=>‖(x:ℂ)^n*Complex.exp (-b*(x:ℂ))‖) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [complexLaplace_norm n b hx,Real.rpow_natCast]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) b.re hb).congr' he)

theorem complexLaplace_step (n : ℕ) (b : ℂ) (hb : 0<b.re) :
    b*(∫ x : ℝ in Ioi 0,(x:ℂ)^(n+1)*Complex.exp (-b*(x:ℂ)))=
      (n+1:ℂ)*(∫ x : ℝ in Ioi 0,(x:ℂ)^n*Complex.exp (-b*(x:ℂ))) := by
  let f (x : ℝ) := (x:ℂ)^(n+1)*Complex.exp (-b*(x:ℂ))
  let g (x : ℝ) := (n+1:ℂ)*((x:ℂ)^n*Complex.exp (-b*(x:ℂ)))-
      b*((x:ℂ)^(n+1)*Complex.exp (-b*(x:ℂ)))
  have hg (x : ℝ) : HasDerivAt f (g x) x := by
    have ho : HasDerivAt (fun y : ℝ=>(y:ℂ)) 1 x := by
      simpa using! (hasDerivAt_id' x).ofReal_comp
    convert ((ho.pow (n+1)).mul ((ho.const_mul (-b)).cexp)) using 1 <;> simp [f,g,Nat.cast_succ] <;> ring
  have h1 := (complexLaplace_integrable n b hb).const_mul (n+1:ℂ)
  have h2 := (complexLaplace_integrable (n+1) b hb).const_mul b
  have hi : IntegrableOn g (Ioi 0) := h1.sub h2
  have hT : Tendsto f atTop (𝓝 0) := complexLaplace_tendsto (n+1) b hb
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun x _=>hg x) hi hT
  change (∫ x : ℝ in Ioi 0,(n+1:ℂ)*((x:ℂ)^n*Complex.exp (-b*(x:ℂ)))-
      b*((x:ℂ)^(n+1)*Complex.exp (-b*(x:ℂ))))=0-f 0 at hF
  rw [integral_sub h1 h2,integral_const_mul,integral_const_mul] at hF
  simp [f] at hF
  simpa only [neg_mul] using (sub_eq_zero.mp hF).symm

theorem complexLaplace_moment (n : ℕ) (b : ℂ) (hb : 0<b.re) :
    (∫ x : ℝ in Ioi 0,(x:ℂ)^n*Complex.exp (-b*(x:ℂ)))=
      (n.factorial:ℂ)/(b^(n+1)) := by
  have hn : b≠0 := by intro h; simp [h] at hb
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,zero_add,pow_one]
    rw [integral_exp_mul_complex_Ioi (a:=-b) (by simpa),Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq]
  | succ n ih =>
    have h := complexLaplace_step n b hb
    rw [ih] at h
    calc
      _ = (n+1:ℂ)*((n.factorial:ℂ)/b^(n+1))/b := (eq_div_iff hn).2 (by simpa only [mul_comm] using h)
      _ = _ := by rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]; field_simp [hn]; ring

abbrev gammaBase (α : ℕ) : Measure ℝ := gammaMeasure ((α:ℝ)+1) 1

theorem gammaBase_probability (α : ℕ) : IsProbabilityMeasure (gammaBase α) :=
  isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one

theorem gammaDensity_nat (α : ℕ) (x : ℝ) :
    gammaPDFReal ((α:ℝ)+1) 1 x=if 0≤x then (α.factorial:ℝ)⁻¹*x^α*Real.exp (-x) else 0 := by
  unfold gammaPDFReal
  simp [Real.Gamma_nat_eq_factorial,Real.rpow_natCast,div_eq_mul_inv]

theorem gammaBase_smul (α : ℕ) (f : ℝ→ℂ) (x : ℝ) : (gammaPDF ((α:ℝ)+1) 1 x).toReal • f x=
    (Ici (0:ℝ)).indicator (fun x=>(α.factorial:ℂ)⁻¹*((x:ℂ)^α*Complex.exp (-(x:ℂ))*f x)) x := by
  rw [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by positivity) zero_lt_one x),
    gammaDensity_nat]
  by_cases hx : 0≤x
  · rw [if_pos hx,indicator_of_mem (show x∈Set.Ici (0:ℝ) from hx),Complex.real_smul]
    push_cast
    ring
  · simp [hx]

theorem gammaBase_integral (α : ℕ) (f : ℝ→ℂ) :
    (∫ x,f x ∂gammaBase α)=(α.factorial:ℂ)⁻¹*
      ∫ x in Ioi (0:ℝ),(x:ℂ)^α*Complex.exp (-(x:ℂ))*f x := by
  rw [gammaBase,gammaMeasure,integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [gammaBase_smul]
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul]
  · exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  · filter_upwards [] with x
    exact ENNReal.ofReal_lt_top

theorem gammaBase_tilted_moment (α j : ℕ) (a : ℝ) :
    (∫ x,(x:ℂ)^j*Complex.exp ((a:ℂ)*I*x) ∂gammaBase α)=
      ((α+j).factorial:ℂ)/(α.factorial:ℂ) * (1-(a:ℂ)*I)⁻¹^(α+j+1) := by
  rw [gammaBase_integral]
  have he (x : ℝ) : (x:ℂ)^α*Complex.exp (-(x:ℂ))*((x:ℂ)^j*Complex.exp ((a:ℂ)*I*x))=
      (x:ℂ)^(α+j)*Complex.exp (-(1-(a:ℂ)*I)*(x:ℂ)) := by
    rw [pow_add,show -(1-(a:ℂ)*I)*(x:ℂ)=-(x:ℂ)+(a:ℂ)*I*x by ring,Complex.exp_add]
    ring
  simp_rw [he]
  rw [complexLaplace_moment (α+j) (1-(a:ℂ)*I) (by simp [Complex.mul_re]),inv_pow]
  ring



theorem gammaBase_tilted_integrable (α j : ℕ) (a : ℝ) :
    Integrable (fun x : ℝ=>(x:ℂ)^j*Complex.exp ((a:ℂ)*I*x)) (gammaBase α) := by
  have hm : AEMeasurable (gammaPDF ((α:ℝ)+1) 1) (volume : Measure ℝ) :=
    (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)).aemeasurable
  have hf : ∀ᵐ x ∂(volume : Measure ℝ),gammaPDF ((α:ℝ)+1) 1 x<∞ :=
    Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
  rw [gammaBase,gammaMeasure,integrable_withDensity_iff_integrable_smul₀' hm hf]
  have hEq : (fun x : ℝ=>(gammaPDF ((α:ℝ)+1) 1 x).toReal • ((x:ℂ)^j*Complex.exp ((a:ℂ)*I*x)))=
      (Ici (0:ℝ)).indicator (fun x=>(α.factorial:ℂ)⁻¹*((x:ℂ)^α*Complex.exp (-(x:ℂ))*
        ((x:ℂ)^j*Complex.exp ((a:ℂ)*I*x)))) := funext (gammaBase_smul α _)
  rw [hEq]
  rw [integrable_indicator_iff measurableSet_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
  have he (x : ℝ) : (x:ℂ)^α*Complex.exp (-(x:ℂ))*((x:ℂ)^j*Complex.exp ((a:ℂ)*I*x))=
      (x:ℂ)^(α+j)*Complex.exp (-(1-(a:ℂ)*I)*(x:ℂ)) := by
    rw [pow_add,show -(1-(a:ℂ)*I)*(x:ℂ)=-(x:ℂ)+(a:ℂ)*I*x by ring,Complex.exp_add]
    ring
  simp_rw [he]
  exact (complexLaplace_integrable (α+j) (1-(a:ℂ)*I) (by simp [Complex.mul_re])).const_mul _


/-! ## Moments for every positive real gamma shape -/

theorem gammaRealMoment_weight (a : ℝ) (ha : 0<a) (n : ℕ) :
    (fun x : ℝ=>(gammaPDF a 1 x).toReal • (x:ℂ)^n) =ᵐ[(volume : Measure ℝ)]
      (Ioi (0:ℝ)).indicator (fun x=>((Real.Gamma a)⁻¹*x^(a+(n:ℝ)-1)*Real.exp (-x):ℝ)) := by
  have hn : ∀ᵐ x : ℝ ∂volume,x≠0 := by rw [ae_iff]; simpa using (measure_singleton (0:ℝ))
  filter_upwards [hn] with x hx
  by_cases h : 0<x
  · rw [indicator_of_mem (show x∈Ioi (0:ℝ) from h),gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha zero_lt_one x),
      Complex.real_smul,gammaPDFReal,if_pos h.le]
    simp only [Real.one_rpow,one_div,mul_one,one_mul]
    have he : x^(a+(n:ℝ)-1)=x^(a-1)*x^n := by
      rw [show a+(n:ℝ)-1=a-1+n by ring,Real.rpow_add h,Real.rpow_natCast]
    rw [he]
    push_cast
    ring
  · have hneg : x<0 := lt_of_le_of_ne (le_of_not_gt h) hx
    rw [indicator_of_notMem (show x∉Ioi (0:ℝ) from h),gammaPDF_of_neg hneg,ENNReal.toReal_zero,zero_smul]

theorem gammaRealMoment_integrable (a : ℝ) (ha : 0<a) (n : ℕ) :
    Integrable (fun x : ℝ=>(x:ℂ)^n) (gammaMeasure a 1) := by
  have hm : AEMeasurable (gammaPDF a 1) (volume : Measure ℝ) :=
    (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)).aemeasurable
  have hf : ∀ᵐ x ∂(volume : Measure ℝ),gammaPDF a 1 x<∞ :=
    Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
  rw [gammaMeasure,integrable_withDensity_iff_integrable_smul₀' hm hf]
  apply Integrable.congr _ (gammaRealMoment_weight a ha n).symm
  rw [integrable_indicator_iff measurableSet_Ioi]
  have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=a+(n:ℝ)-1) (p:=1) (b:=1)
    (by linarith [show (0:ℝ)≤(n:ℝ) by positivity] : -1<a+(n:ℝ)-1) one_pos one_pos
  have h1 : IntegrableOn (fun x : ℝ=>x^(a+(n:ℝ)-1)*Real.exp (-x)) (Ioi 0) := by simpa using h0
  simpa only [mul_assoc,IntegrableOn] using! (h1.const_mul ((Real.Gamma a)⁻¹)).ofReal

theorem gammaRealMoment (a : ℝ) (ha : 0<a) (n : ℕ) :
    (∫ x : ℝ,(x:ℂ)^n ∂gammaMeasure a 1)= (Real.Gamma (a+n):ℂ)/(Real.Gamma a:ℂ) := by
  rw [gammaMeasure,integral_withDensity_eq_integral_toReal_smul]
  · rw [integral_congr_ae (gammaRealMoment_weight a ha n),integral_indicator measurableSet_Ioi]
    rw [integral_complex_ofReal]
    have he : (fun x : ℝ=>(Real.Gamma a)⁻¹*x^(a+(n:ℝ)-1)*Real.exp (-x))=
      (fun x : ℝ=>(Real.Gamma a)⁻¹*(x^(a+(n:ℝ)-1)*Real.exp (-(1*x)))) := by funext x; simp [mul_assoc]
    rw [he,integral_const_mul,Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0<a+(n:ℝ)) one_pos]
    push_cast
    simp
    ring
  · exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  · filter_upwards [] with x
    exact ENNReal.ofReal_lt_top

end TruthMines.Core.Probability.GaussianSpectral
