/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.HermitianWeyl
public import TruthMines.Core.Probability.FreeProbability.WishartEigenvalueProbability
public import TruthMines.Core.Probability.GammaTiltedMoment
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The exact real-shape complex Laguerre normalization -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal ComplexOrder
namespace TruthMines.Core.Probability.GaussianSpectral

open TruthMines.Core.Probability.ComplexGaussian
open TruthMines.Core.MeasureTheory.GaugeTheory
open Set Polynomial TruthMines.Core.MeasureTheory.Andreief
variable {N : ℕ}

private theorem det_vandermonde_nat (N : ℕ) :
    (Matrix.vandermonde (fun i : Fin N=>(i.val:ℂ))).det=∏ j : Fin N,(j.val.factorial:ℂ) := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial,Fin.prod_univ_eq_prod_range (fun j : ℕ=>(j.factorial:ℂ))]
    rw [← Nat.cast_prod,Nat.prod_range_succ_factorial]

theorem gammaMomentDet (a : ℝ) (ha : 0<a) (N : ℕ) :
    (Matrix.of fun i j : Fin N=>∫ z : ℝ,(z:ℂ)^(i.val+j.val) ∂gammaMeasure a 1).det =
      (∏ j : Fin N,(j.val.factorial:ℂ))*(∏ j : Fin N,(Real.Gamma (a+j.val):ℂ)/(Real.Gamma a:ℂ)) := by
  let V : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j=>(ascPochhammer ℂ i.val).eval ((a:ℂ)+j.val)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j=>(Real.Gamma (a+j.val):ℂ)/(Real.Gamma a:ℂ)
  have he : (Matrix.of fun i j : Fin N=>∫ z : ℝ,(z:ℂ)^(i.val+j.val) ∂gammaMeasure a 1)=V*D := by
    ext i j
    change (∫ z : ℝ,(z:ℂ)^(i.val+j.val) ∂gammaMeasure a 1)=(V*D) i j
    rw [gammaRealMoment a ha,Matrix.mul_diagonal]
    change (Real.Gamma (a+(↑(i.val+j.val):ℝ)):ℂ)/(Real.Gamma a:ℂ)=
      (ascPochhammer ℂ i.val).eval ((a:ℂ)+j.val)*((Real.Gamma (a+j.val):ℂ)/(Real.Gamma a:ℂ))
    have hpos : 0<((a:ℂ)+j.val).re := by simp [Complex.add_re]; positivity
    have hn (k : ℕ) : (a:ℂ)+j.val≠ -(k:ℂ) := by
      intro h; have hr:=congrArg Complex.re h
      simp at hr
      linarith [show 0≤(j.val:ℝ) by positivity,show 0≤(k:ℝ) by positivity]
    have hG := Complex.Gamma_ne_zero_of_re_pos hpos
    have hg := (div_eq_iff hG).mp (Complex.Gamma_add_nat_div_Gamma_eq (n:=i.val) ((a:ℂ)+j.val) hn)
    simp_rw [← Complex.Gamma_ofReal,Complex.ofReal_add,Complex.ofReal_natCast,Nat.cast_add]
    rw [show (a:ℂ)+((i.val:ℂ)+(j.val:ℂ))=(a:ℂ)+j.val+i.val by ring,hg]
    ring
  rw [he,Matrix.det_mul,Matrix.det_diagonal]
  have hv : V.det=(Matrix.vandermonde (fun i : Fin N=>(a:ℂ)+i.val)).det := by
    rw [← Matrix.det_transpose]
    exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
      (fun j=>ascPochhammer_natDegree ℂ j.val) (fun j=>monic_ascPochhammer ℂ j.val)).symm
  rw [hv]
  simp_rw [add_comm (a:ℂ)]
  rw [Matrix.det_vandermonde_add,det_vandermonde_nat]

theorem gammaVandermonde_integral (a : ℝ) (ha : 0<a) (N : ℕ) :
    (∫ x,vandermondeWeight x ∂Measure.pi (fun _ : Fin N=>gammaMeasure a 1))=
      spectralNormalizer N*(∏ j : Fin N,Real.Gamma (a+j.val)/Real.Gamma a) := by
  haveI := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let f : Fin N→ℝ→ℂ := fun i x=>(x:ℂ)^i.val
  have hf (i j : Fin N) : Integrable (fun x=>f i x*f j x) (gammaMeasure a 1) := by
    simpa [f,pow_add] using gammaRealMoment_integrable a ha (i.val+j.val)
  have h := andreief_integral (gammaMeasure a 1) f f hf
  have he (x : Fin N→ℝ) : detEvaluation f x*detEvaluation f x=(vandermondeWeight x:ℂ) := by
    rw [show detEvaluation f x=(Matrix.vandermonde (fun i=>(x i:ℂ))).det from detEvaluation_powers x,← pow_two,← vandermondeWeight_complex]
  simp_rw [he] at h
  rw [integral_complex_ofReal] at h
  have hm : (Matrix.of fun i j : Fin N=>∫ x,f i x*f j x ∂gammaMeasure a 1)=
    Matrix.of (fun i j : Fin N=>∫ x : ℝ,(x:ℂ)^(i.val+j.val) ∂gammaMeasure a 1) := by
    ext i j; simp [f,pow_add]
  rw [hm,gammaMomentDet a ha N] at h
  apply Complex.ofReal_injective
  rw [h,spectralNormalizer]
  push_cast
  ring
def gammaSpectralWeight (a : ℝ) (x : Fin N→ℝ) : ℝ :=
  if ∀ i,0<x i then (∏ i, (x i)^(a-1))*Real.exp (-(∑ i,x i)) else 0

theorem measurable_gammaSpectralWeight (a : ℝ) : Measurable (gammaSpectralWeight (N:=N) a) := by
  unfold gammaSpectralWeight
  apply Measurable.ite
  · have he : {x : Fin N→ℝ | ∀ i,0<x i}=⋂ i : Fin N,{x : Fin N→ℝ | 0<x i} := by ext x; simp
    rw [he]
    exact MeasurableSet.iInter (fun i : Fin N=>(isOpen_lt (continuous_const : Continuous (fun _ : Fin N→ℝ=>(0:ℝ))) (continuous_apply i)).measurableSet)
  · fun_prop
  · exact measurable_const
def gammaSpectralBaseReal (a : ℝ) (N : ℕ) : Measure (Fin N→ℝ) :=
  Measure.pi (fun _=>gammaMeasure a 1)

theorem gammaSpectralBaseReal_lebesgue (a : ℝ) (ha : 0<a) (N : ℕ) :
    gammaSpectralBaseReal a N=(volume : Measure (Fin N→ℝ)).withDensity
      (fun x=>∏ i : Fin N,gammaPDF a 1 (x i)) := by
  letI := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let f : Fin N→ℝ→ℝ≥0∞ := fun _=>gammaPDF a 1
  have hf (i : Fin N) : Measurable (f i) := ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  have hs (i : Fin N) : SigmaFinite ((volume : Measure ℝ).withDensity (f i)) := by
    change SigmaFinite (gammaMeasure a 1); infer_instance
  simpa only [f,gammaSpectralBaseReal,gammaMeasure,volume_pi]
    using (@finite_pi_withDensity (Fin N) ℝ inferInstance inferInstance (volume : Measure ℝ) inferInstance f hf hs)

theorem gammaSpectralWeight_ae (a : ℝ) (ha : 0<a) (N : ℕ) :
    (fun x : Fin N→ℝ=>ENNReal.ofReal (gammaSpectralWeight a x)) =ᵐ[(volume : Measure (Fin N→ℝ))]
      (fun x=>ENNReal.ofReal ((Real.Gamma a)^N)*(∏ i : Fin N,gammaPDF a 1 (x i))) := by
  have hn : ∀ᵐ t : ℝ ∂volume,t≠0 := by rw [ae_iff]; simpa using (measure_singleton (0:ℝ))
  have h0 : ∀ᵐ x : Fin N→ℝ ∂volume,∀ i,x i≠0 :=
    Filter.eventually_all.2 (fun i=>(Measure.quasiMeasurePreserving_eval (fun _ : Fin N=>(volume : Measure ℝ)) i).ae hn)
  filter_upwards [h0] with x h0
  unfold gammaSpectralWeight
  by_cases hx : ∀ i,0<x i
  · rw [if_pos hx]
    change ENNReal.ofReal ((∏ i : Fin N,(x i)^(a-1))*Real.exp (-(∑ i,x i)))=
      ENNReal.ofReal ((Real.Gamma a)^N)*(∏ i : Fin N,ENNReal.ofReal (gammaPDFReal a 1 (x i)))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>gammaPDFReal_nonneg ha zero_lt_one _),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.Gamma_pos_of_pos ha).le _)]
    congr 1
    simp only [gammaPDFReal,show ∀ i,0≤x i from fun i=>(hx i).le,if_true,Real.one_rpow,one_div,one_mul,mul_one,
      prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_sum,Finset.sum_neg_distrib]
    have hΓ : (Real.Gamma a)^N*((Real.Gamma a)⁻¹)^N=1 := by
      rw [← mul_pow,mul_inv_cancel₀ (Real.Gamma_pos_of_pos ha).ne',one_pow]
    calc
      _ = ((Real.Gamma a)^N*((Real.Gamma a)⁻¹)^N)*(∏ i : Fin N,(x i)^(a-1))*Real.exp (-(∑ i,x i)) := by rw [hΓ,one_mul]
      _ = _ := by ring
  · obtain ⟨i,hi⟩ := not_forall.mp hx
    have hneg : x i<0 := lt_of_le_of_ne (le_of_not_gt hi) (h0 i)
    rw [if_neg hx,ENNReal.ofReal_zero,prod_eq_zero (mem_univ i) (gammaPDF_of_neg hneg),mul_zero]

theorem spectralVolume_gammaWeight (a : ℝ) (ha : 0<a) (N : ℕ) :
    (spectralVolume N).withDensity (fun x=>ENNReal.ofReal (gammaSpectralWeight a x))=
      ENNReal.ofReal ((Real.Gamma a)^N) • ((gammaSpectralBaseReal a N).withDensity (fun x=>ENNReal.ofReal (vandermondeWeight x))) := by
  have hw : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (vandermondeWeight x)) :=
    ENNReal.measurable_ofReal.comp (continuous_vandermondeWeight N).measurable
  have hs : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (gammaSpectralWeight a x)) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaSpectralWeight a)
  have hg : Measurable (fun x : Fin N→ℝ=>∏ i : Fin N,gammaPDF a 1 (x i)) :=
    Finset.measurable_prod _ (fun i _=>(ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)).comp (measurable_pi_apply i))
  rw [spectralVolume,gammaSpectralBaseReal_lebesgue a ha N,← withDensity_mul _ hw hs,← withDensity_mul _ hg hw,
    ← withDensity_smul _ (hg.mul hw)]
  apply withDensity_congr_ae
  filter_upwards [gammaSpectralWeight_ae a ha N] with x hx
  rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hx,Pi.mul_apply]
  ring
theorem gammaSpectralBaseReal_weight_mass (a : ℝ) (ha : 0<a) (N : ℕ) :
    ((gammaSpectralBaseReal a N).withDensity (fun x=>ENNReal.ofReal (vandermondeWeight x))) Set.univ=
      ENNReal.ofReal (spectralNormalizer N*(∏ j : Fin N,Real.Gamma (a+j.val)/Real.Gamma a)) := by
  haveI := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have hi : Integrable (@vandermondeWeight N) (gammaSpectralBaseReal a N) :=
    integrable_vandermondeWeight_of_moments N (gammaMeasure a 1) (gammaRealMoment_integrable a ha)
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall vandermondeWeight_nonneg)]
  rw [gammaSpectralBaseReal,gammaVandermonde_integral a ha N]
theorem gammaBase_weight_laguerre (α N : ℕ) [NeZero N] :
    ((gammaSpectralBaseReal ((α:ℝ)+1) N).withDensity (fun x=>ENNReal.ofReal (vandermondeWeight x)))=
      ENNReal.ofReal (laguerreNormalizer α N) • laguerreEigenvalueLaw α N := by
  have hw : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (vandermondeWeight x/laguerreNormalizer α N)) :=
    ENNReal.measurable_ofReal.comp ((continuous_vandermondeWeight N).div_const _).measurable
  unfold laguerreEigenvalueLaw
  rw [← withDensity_smul _ hw]
  change (wishartSpectralBase α N).withDensity _=(wishartSpectralBase α N).withDensity _
  congr 1
  funext x
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (laguerreNormalizer_pos α N).le]
  congr 1
  field_simp [(laguerreNormalizer_pos α N).ne']

end TruthMines.Core.Probability.GaussianSpectral
