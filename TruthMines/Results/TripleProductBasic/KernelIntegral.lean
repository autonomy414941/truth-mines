/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.KernelL1

/-!
# Removing the choice of the unipotent representative

Apply Fubini on each fiber and translate the last root. Apply the
same translation to the absolute integral before any cancellation.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (basic v A) F) (hw : unramified v χ α W)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma split_domain {f : Domain v → E} (hf : Integrable f (volume v)) :
    (∫ a, f a ∂volume v) =
      ∫ w, ∫ y, ∫ d, f (w,y,d) ∂unitAdditiveHaar v ∂tensorHaar v ∂angularHaar v := by
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  unfold volume at *
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with w hw
  exact integral_prod _ hw

private lemma shift_integral (f : Angular v → Angles v → Triple v → LocalField v → E)
    (c : Triple v) {g : Variables v → E} (hg : Integrable g (localMeasures v))
    (he : ∀ a, g a = f a.1 a.2.1 (a.2.2.1 + c) a.2.2.2) :
    (∫ a, g a ∂localMeasures v) =
      ∫ z, ∫ w, ∫ y, ∫ d, f z w y d ∂unitAdditiveHaar v ∂tensorHaar v
        ∂angularHaar v ∂angles v := by
  let : IsProbabilityMeasure (angles v) := isProbabilityMeasure_iff.mpr (angle_univ v)
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  let : SFinite (volume v) := by unfold volume; infer_instance
  let : (tensorHaar v).IsAddRightInvariant := by unfold tensorHaar; infer_instance
  unfold localMeasures at *
  rw [integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with z hz
  rw [split_domain hz]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    simp only [he]
    exact integral_add_right_eq_self (fun y => ∫ d, f z w y d ∂unitAdditiveHaar v) c

include h hw

public lemma Lifts.inner (P : Parameters) (x : Base) (p : ℤ) (u : Uppers v)
    (k : CompactFactors v) :
    (∫ a, kernel v χ F P α W ⟨x.T,x.κ,p⟩ (matrixTuple u x.diagonal k) a ∂localMeasures v) =
      prefactor P α W x p * orbital v χ (basic v A) x p := by
  rw [shift_integral (fun z w y d => prefactor P α W x p *
    (basic v A x w y d * oscillator v χ x p z w y d))
    (lastRoot u) (h.integrable hw _ _ _) (h.kernel_value hw P x p u k)]
  simp only [integral_const_mul,orbital]

public lemma Lifts.inner_norm (P : Parameters) (x : Base) (p : ℤ) (u : Uppers v)
    (k : CompactFactors v) :
    (∫ a, ‖kernel v χ F P α W ⟨x.T,x.κ,p⟩ (matrixTuple u x.diagonal k) a‖ ∂localMeasures v) =
      ‖prefactor P α W x p‖ * fiberNorm v (basic v A) x := by
  let : IsProbabilityMeasure (angles v) := isProbabilityMeasure_iff.mpr (angle_univ v)
  rw [shift_integral (fun _ w y d => ‖prefactor P α W x p‖ * ‖basic v A x w y d‖)
    (lastRoot u) (h.integrable hw _ _ _).norm (fun a => by
      rw [h.kernel_value hw P x p u k a,oscillator,norm_mul,norm_mul,phase_norm,mul_one])]
  rw [fiberNorm,split_domain (chart_integrable v A x).norm]
  simp [integral_const_mul,onChart]

end TruthMines.Results.TripleProductBasic
