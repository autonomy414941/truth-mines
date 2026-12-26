/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.PointProcess.ProjectionKernel
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The actual finite projection determinantal probability and marginals -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Complex
open scoped BigOperators ComplexOrder ENNReal
namespace TruthMines.Core.Probability.ProjectionKernel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r k m : ℕ}

def features (f : Fin r→X→ℂ) (z : Fin k→X) : Matrix (Fin k) (Fin r) ℂ :=
  Matrix.of fun i j=>f j (z i)

omit [MeasurableSpace X] in
theorem featureKernel_gram (f : Fin r→X→ℂ) (z : Fin k→X) :
    (Matrix.of fun i j=>featureKernel f (z i) (z j))=features f z*(features f z)ᴴ := by
  ext i j
  simp [features,featureKernel,Matrix.mul_apply]

omit [MeasurableSpace X] in
theorem featureDet_nonneg (f : Fin r→X→ℂ) (z : Fin k→X) :
    0≤correlationDeterminant (featureKernel f) z := by
  rw [correlationDeterminant,featureKernel_gram]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).det_nonneg

omit [MeasurableSpace X] in
theorem featureDet_re_nonneg (f : Fin r→X→ℂ) (z : Fin k→X) :
    0≤(correlationDeterminant (featureKernel f) z).re :=
  (Complex.nonneg_iff.mp (featureDet_nonneg f z)).1

omit [MeasurableSpace X] in
theorem featureDet_coe_re (f : Fin r→X→ℂ) (z : Fin k→X) :
    (((correlationDeterminant (featureKernel f) z).re:ℝ):ℂ)=correlationDeterminant (featureKernel f) z := by
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using (Complex.nonneg_iff.mp (featureDet_nonneg f z)).2

omit [MeasurableSpace X] in
theorem featureDet_zero_of_rank_lt (f : Fin r→X→ℂ) (h : r<k) (z : Fin k→X) :
    correlationDeterminant (featureKernel f) z=0 := by
  rw [correlationDeterminant,featureKernel_gram]
  by_contra hd
  have hr := Matrix.rank_of_det_ne_zero hd
  have hb := (Matrix.rank_mul_le_left (features f z) (features f z)ᴴ).trans
      (Matrix.rank_le_card_width (features f z))
  rw [hr,Fintype.card_fin,Fintype.card_fin] at hb
  omega

theorem measurable_featureDet (f : Fin r→X→ℂ) (hf : ∀ i,Measurable (f i)) :
    Measurable (correlationDeterminant (featureKernel f) : (Fin k→X)→ℂ) := by
  unfold correlationDeterminant
  apply (continuous_id.matrix_det.measurable).comp
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun z : Fin k→X=>featureKernel f (z i) (z j))
  unfold featureKernel
  apply Finset.measurable_sum
  intro l _
  have hi : Measurable (fun z : Fin k→X=>f l (z i)) := (hf l).comp (measurable_pi_apply i)
  have hj : Measurable (fun z : Fin k→X=>star (f l (z j))) := by
    exact Complex.continuous_conj.measurable.comp ((hf l).comp (measurable_pi_apply j))
  have he : ((fun z : Fin k→X=>f l (z i))*(fun z=>star (f l (z j))))=
      (fun z : Fin k→X=>f l (z i)*star (f l (z j))) := by
    funext z
    exact Pi.mul_apply _ _ _
  rw [← he]
  exact hi.mul hj

theorem featureDet_integrable (f : Fin r→X→ℂ) [SigmaFinite μ]
    (hf : ∀ a b,Integrable (fun x=>f a x*star (f b x)) μ) :
    Integrable (correlationDeterminant (featureKernel f) : (Fin k→X)→ℂ)
      (Measure.pi (fun _ : Fin k=>μ)) := by
  have h := featureDet_integrable_append (m:=k) f hf (fun i : Fin 0=>Fin.elim0 i)
  simpa [Fin.append_right_nil] using h

/-- Finite Cartesian concatenation transports the product measures. -/
theorem append_measurePreserving (μ : Measure X) [SigmaFinite μ] (m k : ℕ) :
    MeasurePreserving (fun p : (Fin m→X)×(Fin k→X)=>Fin.append p.1 p.2)
      ((Measure.pi (fun _ : Fin m=>μ)).prod (Measure.pi (fun _ : Fin k=>μ)))
      (Measure.pi (fun _ : Fin (m+k)=>μ)) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => X)).symm
  let e' := MeasurableEquiv.piCongrLeft (fun _ : Fin (m+k)=>X) finSumFinEquiv
  have he := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin k=>μ)
  have he' := measurePreserving_piCongrLeft (fun _ : Fin (m+k)=>μ) finSumFinEquiv
  have hh : (fun p : (Fin m→X)×(Fin k→X)=>Fin.append p.1 p.2)=e'∘e := by
    funext p i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · rw [Fin.append_left]
      change p.1 j=e' (e p) (Fin.castAdd k j)
      rw [← finSumFinEquiv_apply_left,MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    · rw [Fin.append_right]
      change p.2 j=e' (e p) (Fin.natAdd m j)
      rw [← finSumFinEquiv_apply_right,MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
  rw [hh]
  exact he'.comp he

/-- The symmetric ordered coordinate model of a finite projection DPP. -/
def law (μ : Measure X) (f : Fin r→X→ℂ) : Measure (Fin r→X) :=
  (Measure.pi (fun _ : Fin r=>μ)).withDensity (fun z=>
    ENNReal.ofReal ((correlationDeterminant (featureKernel f) z).re/r.factorial))

theorem law_probability [SigmaFinite μ] (f : Fin r→X→ℂ)
    (hf : ∀ a b,Integrable (fun x=>f a x*star (f b x)) μ)
    (ho : ∀ a b,(∫ x,f a x*star (f b x) ∂μ)=if a=b then 1 else 0) :
    IsProbabilityMeasure (law μ f) := by
  have hI : Integrable (fun x : Fin r→X=>(correlationDeterminant (featureKernel f) x).re)
      (Measure.pi (fun _ : Fin r=>μ)) := (featureDet_integrable (k:=r) f hf).re
  have hz := featureDet_marginal f hf ho r (k:=0) (by omega) (fun i : Fin 0=>Fin.elim0 i)
  have hmass : (∫ x : Fin r→X,correlationDeterminant (featureKernel f) x
    ∂Measure.pi (fun _ : Fin r=>μ))=(r.factorial:ℂ) := by
    simpa [Fin.append_right_nil,Nat.descFactorial_self,correlationDeterminant] using hz
  have hmassR : (∫ x : Fin r→X,(correlationDeterminant (featureKernel f) x).re
    ∂Measure.pi (fun _ : Fin r=>μ))=(r.factorial:ℝ) := by
    have hR := integral_re (featureDet_integrable (k:=r) f hf)
    change (∫ x : Fin r→X,(correlationDeterminant (featureKernel f) x).re ∂Measure.pi (fun _ : Fin r=>μ))=
      (∫ x : Fin r→X,correlationDeterminant (featureKernel f) x ∂Measure.pi (fun _ : Fin r=>μ)).re at hR
    rw [hR,hmass]
    simp
  refine ⟨?_⟩
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hI.div_const _) (Filter.Eventually.of_forall
      (fun x=>div_nonneg (featureDet_re_nonneg f x) (by positivity))),
    integral_div,hmassR,div_self (by exact_mod_cast Nat.factorial_ne_zero r),ENNReal.ofReal_one]

/-- The actual k-coordinate marginal of the projection determinantal law.
Multiplication by the falling factorial of r gives the factorial density. -/
theorem law_marginal [SigmaFinite μ] (f : Fin (m+k)→X→ℂ)
    (hm : ∀ i,Measurable (f i))
    (hf : ∀ a b,Integrable (fun x=>f a x*star (f b x)) μ)
    (ho : ∀ a b,(∫ x,f a x*star (f b x) ∂μ)=if a=b then 1 else 0) :
    Measure.map (fun z : Fin (m+k)→X=>z∘Fin.natAdd m) (law μ f)=
      (Measure.pi (fun _ : Fin k=>μ)).withDensity (fun z=>
        ENNReal.ofReal ((m.factorial:ℝ)*(correlationDeterminant (featureKernel f) z).re/(m+k).factorial)) := by
  let tail : (Fin (m+k)→X)→Fin k→X := fun z=>z∘Fin.natAdd m
  have ht : Measurable tail := Measurable.of_eval (fun i=>measurable_pi_apply (Fin.natAdd m i))
  let d : (Fin (m+k)→X)→ℝ≥0∞ := fun z=>ENNReal.ofReal ((correlationDeterminant (featureKernel f) z).re/(m+k).factorial)
  have hd : Measurable d := ENNReal.measurable_ofReal.comp ((Complex.measurable_re.comp (measurable_featureDet f hm)).div_const _)
  ext1 s hs
  rw [Measure.map_apply ht hs,law,withDensity_apply _ (ht hs),withDensity_apply _ hs,
    ← lintegral_indicator (ht hs),← lintegral_indicator hs]
  change (∫⁻ z,(tail ⁻¹' s).indicator d z ∂Measure.pi (fun _ : Fin (m+k)=>μ))=_
  rw [← (append_measurePreserving μ m k).lintegral_comp (hd.indicator (ht hs))]
  have hM : Measurable (fun p : (Fin m→X)×(Fin k→X)=>(tail ⁻¹' s).indicator d (Fin.append p.1 p.2)) :=
    (hd.indicator (ht hs)).comp (append_measurePreserving μ m k).measurable
  rw [lintegral_prod_symm' _ hM]
  apply lintegral_congr
  intro z
  have he (x : Fin m→X) : tail (Fin.append x z)=z := by
    funext i
    exact Fin.append_right _ _ _
  by_cases hz : z∈s
  · have hx (x : Fin m→X) : (tail ⁻¹' s).indicator d (Fin.append x z)=d (Fin.append x z) :=
      Set.indicator_of_mem (by change tail (Fin.append x z)∈s; rw [he]; exact hz) _
    simp_rw [hx]
    rw [Set.indicator_of_mem hz]
    have hi : Integrable (fun x : Fin m→X=>(correlationDeterminant (featureKernel f) (Fin.append x z)).re)
        (Measure.pi (fun _ : Fin m=>μ)) := (featureDet_integrable_append f hf z (m:=m)).re
    have hR := integral_re (featureDet_integrable_append f hf z (m:=m))
    change (∫ x : Fin m→X,(correlationDeterminant (featureKernel f) (Fin.append x z)).re ∂Measure.pi (fun _ : Fin m=>μ))=
      (∫ x : Fin m→X,correlationDeterminant (featureKernel f) (Fin.append x z) ∂Measure.pi (fun _ : Fin m=>μ)).re at hR
    rw [show (fun x : Fin m→X=>d (Fin.append x z))=(fun x=>
        ENNReal.ofReal ((correlationDeterminant (featureKernel f) (Fin.append x z)).re/(m+k).factorial)) by rfl,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (Filter.Eventually.of_forall
        (fun x=>div_nonneg (featureDet_re_nonneg f (Fin.append x z)) (by positivity))),
      integral_div,hR,
      featureDet_marginal f hf ho m (le_refl _) z,Nat.add_sub_cancel_right,Nat.descFactorial_self]
    simp [Complex.mul_re]
  · have hx (x : Fin m→X) : (tail ⁻¹' s).indicator d (Fin.append x z)=0 :=
      Set.indicator_of_notMem (by change tail (Fin.append x z)∉s; rw [he]; exact hz) _
    simp_rw [hx]
    rw [lintegral_zero,Set.indicator_of_notMem hz]

end TruthMines.Core.Probability.ProjectionKernel
