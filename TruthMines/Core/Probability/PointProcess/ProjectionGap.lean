/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.PointProcess.ProjectionLaw
public import TruthMines.Core.MeasureTheory.Andreief

/-! # Exact gap probabilities of finite projection determinantal ensembles

The finite matrix determinant is the actual compressed projection on the
complement of a Borel set, obtained by the Andréief integral rather than
a formal or asymptotic determinant.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Complex
open scoped BigOperators ENNReal
namespace TruthMines.Core.Probability.ProjectionKernel
open TruthMines.Core.MeasureTheory.Andreief
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : ℕ}

def gapSet (A : Set X) : Set (Fin r→X) := {z | ∀ i,z i∉A}

theorem measurableSet_gapSet {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (gapSet (r:=r) A) := by
  have he : gapSet (r:=r) A=⋂ i : Fin r,(fun z : Fin r→X=>z i) ⁻¹' Aᶜ := by
    ext z
    simp [gapSet]
  rw [he]
  exact MeasurableSet.iInter (fun i=>measurable_pi_apply i hA.compl)

omit [MeasurableSpace X] in
theorem featureDet_full_product (f : Fin r→X→ℂ) (z : Fin r→X) :
    correlationDeterminant (featureKernel f) z=
      detEvaluation f z*detEvaluation (fun i x=>star (f i x)) z := by
  rw [correlationDeterminant,featureKernel_gram,Matrix.det_mul]
  congr 1
  · rw [detEvaluation,← Matrix.det_transpose]
    congr 1

omit [MeasurableSpace X] in
private theorem featureDet_gap_indicator (f : Fin r→X→ℂ) (A : Set X) (z : Fin r→X) :
    (gapSet A).indicator (correlationDeterminant (featureKernel f)) z=
      detEvaluation f z*detEvaluation (fun i=>Aᶜ.indicator (fun x=>star (f i x))) z := by
  classical
  by_cases h : z∈gapSet A
  · rw [Set.indicator_of_mem h,featureDet_full_product]
    congr 1
    unfold detEvaluation
    congr 1
    ext i j
    change star (f i (z j))=Aᶜ.indicator (fun x=>star (f i x)) (z j)
    exact (Set.indicator_of_mem (show z j∈Aᶜ from h j) (fun x : X=>star (f i x))).symm
  · rw [Set.indicator_of_notMem h]
    have hn : ∃ j,z j∈A := by
      by_contra! h'
      exact h h'
    obtain ⟨j,hj⟩ := hn
    have hd : detEvaluation (fun i=>Aᶜ.indicator (fun x=>star (f i x))) z=0 := by
      unfold detEvaluation
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      change Aᶜ.indicator (fun x=>star (f i x)) (z j)=0
      exact Set.indicator_of_notMem (show z j∉Aᶜ from fun hn=>hn hj) (fun x : X=>star (f i x))
    rw [hd,mul_zero]

/-- Avoiding a Borel set in the exact projection determinantal probability
is the determinant of the finite Gram matrix integrated on its complement. -/
theorem law_gap [SigmaFinite μ] (f : Fin r→X→ℂ)
    (hf : ∀ a b,Integrable (fun x=>f a x*star (f b x)) μ) {A : Set X} (hA : MeasurableSet A) :
    ((law μ f) (gapSet A)).toReal=
      (Matrix.of fun i j=>∫ x in Aᶜ,f i x*star (f j x) ∂μ).det.re := by
  classical
  let g : Fin r→X→ℂ := fun i=>Aᶜ.indicator (fun x=>star (f i x))
  have hE : MeasurableSet (gapSet (r:=r) A) := measurableSet_gapSet hA
  have he (i j : Fin r) :
      (fun x=>f i x*g j x)=Aᶜ.indicator (fun x=>f i x*star (f j x)) := by
    funext x
    by_cases h : x∈Aᶜ <;> simp [g,h]
  have hfg (i j : Fin r) : Integrable (fun x=>f i x*g j x) μ := by
    rw [he]
    exact (hf i j).indicator hA.compl
  have hmatrix : (Matrix.of fun i j=>∫ x,f i x*g j x ∂μ)=
      Matrix.of fun i j=>∫ x in Aᶜ,f i x*star (f j x) ∂μ := by
    ext i j
    change (∫ x,f i x*g j x ∂μ)=∫ x in Aᶜ,f i x*star (f j x) ∂μ
    rw [he,integral_indicator hA.compl]
  have hint : (∫ z in gapSet A,correlationDeterminant (featureKernel f) z
      ∂Measure.pi (fun _ : Fin r=>μ))=
        (r.factorial:ℂ)*(Matrix.of fun i j=>∫ x in Aᶜ,f i x*star (f j x) ∂μ).det := by
    rw [← integral_indicator hE]
    simp_rw [featureDet_gap_indicator f A]
    change (∫ z,detEvaluation f z*detEvaluation g z ∂Measure.pi (fun _ : Fin r=>μ))=_
    rw [andreief_integral μ f g hfg,hmatrix]
  have hi : Integrable (fun z : Fin r→X=>(correlationDeterminant (featureKernel f) z).re)
      ((Measure.pi (fun _ : Fin r=>μ)).restrict (gapSet A)) :=
    (featureDet_integrable f hf).re.restrict
  have hnn : 0≤ᵐ[(Measure.pi (fun _ : Fin r=>μ)).restrict (gapSet A)]
      (fun z=>(correlationDeterminant (featureKernel f) z).re/r.factorial) :=
    Filter.Eventually.of_forall (fun z=>div_nonneg (featureDet_re_nonneg f z) (by positivity))
  have hR := integral_re ((featureDet_integrable (k:=r) f hf).restrict (s:=gapSet A))
  change (∫ z in gapSet A,(correlationDeterminant (featureKernel f) z).re
      ∂Measure.pi (fun _ : Fin r=>μ))=
        (∫ z in gapSet A,correlationDeterminant (featureKernel f) z
          ∂Measure.pi (fun _ : Fin r=>μ)).re at hR
  rw [law,withDensity_apply _ hE,← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),integral_div,hR,hint]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero r)

end TruthMines.Core.Probability.ProjectionKernel
