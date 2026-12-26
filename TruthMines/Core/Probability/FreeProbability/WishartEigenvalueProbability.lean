/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartEigenvalueIntegral

/-! # Native Laguerre eigenvalue probability and its exact density -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory ProbabilityTheory Complex Filter Set
open scoped BigOperators NNReal ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.MeasureTheory.GaugeTheory

local instance (α : ℕ) : IsProbabilityMeasure (gammaBase α) := gammaBase_probability α

/-- The symmetric complex Laguerre eigenvalue law with shape excess
α relative to independent gamma variables of shape α+1 and rate one. -/
def laguerreEigenvalueLaw (α N : ℕ) [NeZero N] : Measure (Fin N→ℝ) :=
  (wishartSpectralBase α N).withDensity (fun x=>ENNReal.ofReal (vandermondeWeight x/laguerreNormalizer α N))

theorem laguerreEigenvalueLaw_probability (α N : ℕ) [NeZero N] :
    IsProbabilityMeasure (laguerreEigenvalueLaw α N) := by
  have hi := (wishartWeight_integrable α N).div_const (laguerreNormalizer α N)
  have hn : ∀ᵐ x ∂wishartSpectralBase α N,0≤vandermondeWeight x/laguerreNormalizer α N :=
    Filter.Eventually.of_forall (fun x=>div_nonneg (vandermondeWeight_nonneg x) (laguerreNormalizer_pos α N).le)
  refine ⟨?_⟩
  rw [laguerreEigenvalueLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,integral_div,wishartWeight_integral,
    div_self (laguerreNormalizer_pos α N).ne',ENNReal.ofReal_one]

theorem integral_laguerreEigenvalueLaw (α N : ℕ) [NeZero N] (f : (Fin N→ℝ)→ℂ) :
    (∫ x,f x ∂laguerreEigenvalueLaw α N)= (laguerreNormalizer α N:ℂ)⁻¹ *
      ∫ x,(vandermondeWeight x:ℂ)*f x ∂wishartSpectralBase α N := by
  rw [laguerreEigenvalueLaw,integral_withDensity_eq_integral_toReal_smul]
  · have h (x : Fin N→ℝ) : (ENNReal.ofReal (vandermondeWeight x/laguerreNormalizer α N)).toReal • f x=
        (laguerreNormalizer α N:ℂ)⁻¹*((vandermondeWeight x:ℂ)*f x) := by
      rw [ENNReal.toReal_ofReal (div_nonneg (vandermondeWeight_nonneg x) (laguerreNormalizer_pos α N).le),
        Complex.real_smul]
      push_cast
      ring
    simp_rw [h,integral_const_mul]
  · exact ENNReal.measurable_ofReal.comp ((continuous_vandermondeWeight N).div_const _).measurable
  · filter_upwards [] with x
    exact ENNReal.ofReal_lt_top

theorem wishartSpectralBase_lebesgue (α N : ℕ) :
    wishartSpectralBase α N=(volume : Measure (Fin N→ℝ)).withDensity
      (fun x=>∏ i : Fin N,gammaPDF ((α:ℝ)+1) 1 (x i)) := by
  let f : Fin N→ℝ→ℝ≥0∞ := fun _=>gammaPDF ((α:ℝ)+1) 1
  have hf (i : Fin N) : Measurable (f i) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  have hs (i : Fin N) : SigmaFinite ((volume : Measure ℝ).withDensity (f i)) := by
    change SigmaFinite (gammaBase α)
    infer_instance
  simpa only [f,wishartSpectralBase,gammaBase,gammaMeasure,volume_pi]
    using (@finite_pi_withDensity (Fin N) ℝ inferInstance inferInstance (volume : Measure ℝ) inferInstance f hf hs)

/-- Normalization with respect to native Lebesgue measure, not the
normalized product gamma reference measure. -/
def laguerreLebesgueNormalizer (α N : ℕ) : ℝ :=
  (N.factorial:ℝ)*∏ j : Fin N,(j.val.factorial:ℝ)*((α+j.val).factorial:ℝ)

theorem laguerreLebesgueNormalizer_eq (α N : ℕ) :
    laguerreLebesgueNormalizer α N=laguerreNormalizer α N*(α.factorial:ℝ)^N := by
  unfold laguerreLebesgueNormalizer laguerreNormalizer
  simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  field_simp

/-- Forrester's complex Laguerre density, with the exact rectangular
exponent and support on the nonnegative orthant. -/
theorem laguerreEigenvalueLaw_lebesgue (α N : ℕ) [NeZero N] :
    laguerreEigenvalueLaw α N=(volume : Measure (Fin N→ℝ)).withDensity (fun x=>
      if ∀ i,0≤x i then ENNReal.ofReal (vandermondeWeight x*(∏ i,(x i)^α)*
        Real.exp (-(∑ i,x i))/laguerreLebesgueNormalizer α N) else 0) := by
  have hg : Measurable (fun x : Fin N→ℝ=>∏ i : Fin N,gammaPDF ((α:ℝ)+1) 1 (x i)) :=
    Finset.measurable_prod _ (fun i _=>(ENNReal.measurable_ofReal.comp
      (measurable_gammaPDFReal _ _)).comp (measurable_pi_apply i))
  have hw : Measurable (fun x : Fin N→ℝ=>ENNReal.ofReal (vandermondeWeight x/laguerreNormalizer α N)) :=
    ENNReal.measurable_ofReal.comp ((continuous_vandermondeWeight N).div_const _).measurable
  rw [laguerreEigenvalueLaw,wishartSpectralBase_lebesgue,← withDensity_mul _ hg hw]
  congr 1
  funext x
  by_cases hx : ∀ i,0≤x i
  · rw [if_pos hx]
    change (∏ i : Fin N,ENNReal.ofReal (gammaPDFReal ((α:ℝ)+1) 1 (x i))) *
      ENNReal.ofReal (vandermondeWeight x/laguerreNormalizer α N)=_
    have hn (i : Fin N) := gammaPDFReal_nonneg (a:=(α:ℝ)+1) (r:=1) (by positivity) zero_lt_one (x i)
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=>hn i), ← ENNReal.ofReal_mul (prod_nonneg fun i _=>hn i)]
    congr 1
    simp only [gammaDensity_nat,hx,if_true,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      ← Real.exp_sum,sum_neg_distrib,laguerreLebesgueNormalizer_eq]
    field_simp [(laguerreNormalizer_pos α N).ne']
    rw [show ((1/(α.factorial:ℝ))^N*∏ i : Fin N,(x i)^α)*vandermondeWeight x*(α.factorial:ℝ)^N=
      (((1/(α.factorial:ℝ))^N*(α.factorial:ℝ)^N)*(∏ i : Fin N,(x i)^α))*vandermondeWeight x by ring,
      ← mul_pow,one_div,inv_mul_cancel₀ (by positivity : (α.factorial:ℝ)≠0),one_pow,one_mul]
  · obtain ⟨i,hi⟩ := not_forall.mp hx
    rw [if_neg hx]
    change (∏ i : Fin N,gammaPDF ((α:ℝ)+1) 1 (x i))*ENNReal.ofReal (vandermondeWeight x/laguerreNormalizer α N)=0
    rw [prod_eq_zero (mem_univ i) (gammaPDF_of_neg (lt_of_not_ge hi)),zero_mul]

theorem gammaBase_ae_pos (α : ℕ) : ∀ᵐ x ∂gammaBase α,0<x := by
  rw [ae_iff]
  have hs : {x : ℝ | ¬0<x}=Set.Iic 0 := by ext x; simp [not_lt]
  rw [hs]
  have he : Set.Iic (0:ℝ)=Set.Iio 0 ∪ {0} := by ext x; simp [le_iff_lt_or_eq]
  have hn : gammaBase α {0}=0 := (withDensity_absolutelyContinuous _ _) (measure_singleton _)
  rw [he,measure_union (by simp [Set.disjoint_left]; exact fun _ h=>ne_of_lt h) (measurableSet_singleton (0:ℝ)),hn,add_zero,
    gammaBase,gammaMeasure,withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

theorem laguerreEigenvalueLaw_ae_pos (α N : ℕ) [NeZero N] :
    ∀ᵐ x ∂laguerreEigenvalueLaw α N,∀ i,0<x i := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply Filter.eventually_all.2
  intro i
  exact (measurePreserving_eval (fun _ : Fin N=>gammaBase α) i).quasiMeasurePreserving.ae (gammaBase_ae_pos α)

/-- The actual Laguerre law has no repeated positive eigenvalues. -/
theorem laguerreEigenvalueLaw_ae_injective (α N : ℕ) [NeZero N] :
    ∀ᵐ x ∂laguerreEigenvalueLaw α N,Function.Injective x :=
  vandermondeLaw_ae_injective N (wishartSpectralBase α N) (laguerreNormalizer α N)

end TruthMines.Core.Probability.GaussianSpectral
