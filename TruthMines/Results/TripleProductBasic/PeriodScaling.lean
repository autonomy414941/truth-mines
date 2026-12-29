/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FreeMeasure
public import TruthMines.Results.TripleProductBasic.FlagMeasure
public import TruthMines.Results.TripleProductBasic.ShortRows

/-!
# Invertibility and the action of the angular units
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

attribute [local instance] free_sigma

variable {v}

private lemma reversible {F G : Free v → Free v} (hf : Measurable F) (hg : Measurable G)
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F) :
    MeasurableEmbedding F :=
  MeasurableEmbedding.of_measurable_inverse hf
    (by rw [Set.range_eq_univ.mpr hr.surjective]; exact MeasurableSet.univ) hg hl

variable (v)

public lemma change_embedding (a : Levels) (r : ℤ) : MeasurableEmbedding (change v a r) := by
  apply reversible (change_measure v a r).measurable (change_measure v (-a) (-r)).measurable
  · intro x
    simp [change,← mul_assoc,← power_add,power_zero]
  · intro x
    simp [change,← mul_assoc,← power_add,power_zero]

@[expose] public def unitChange (z : Angular v) (w : Angles v) (x : Free v) : Free v :=
  (fun i => z.val.val * (w i).val.val * x.1 i,z.val.val * x.2)

private lemma single_unit (z : Angular v) :
    MeasurePreserving (fun t => z.val.val * t) (unitAdditiveHaar v) (unitAdditiveHaar v) := by
  refine ⟨measurable_const_mul _,?_⟩
  rw [unitAdditiveHaar_map_mul,Place.moduleCharacter_def,
    (Place.mem_subgroup_fin v z.val).mp z.property,one_pow,inv_one,ENNReal.ofReal_one,one_smul]

public lemma unit_change (z : Angular v) (w : Angles v) :
    MeasurePreserving (unitChange v z w) (freeMeasure v) (freeMeasure v) := by
  have h : MeasurePreserving
      (fun a : Triple v => fun i => z.val.val * (w i).val.val * a i)
      (tensorHaar v) (tensorHaar v) := project_three fun i => single_unit v (z * w i)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  exact h.prod (single_unit v z)

public lemma change_inverse (z : Angular v) (w : Angles v) (x : Free v) :
    unitChange v (z⁻¹) (w⁻¹) (unitChange v z w x) = x := by
  apply Prod.ext
  · funext i
    change (z.val⁻¹).val * ((w i).val⁻¹).val * (z.val.val * (w i).val.val * x.1 i) = x.1 i
    rw [mul_assoc,mul_left_comm (((w i).val⁻¹).val),mul_assoc z.val.val,Units.inv_mul_cancel_left,
      Units.mul_inv_cancel_left]
  · exact Units.inv_mul_cancel_left _ _

public lemma unit_embedding (z : Angular v) (w : Angles v) :
    MeasurableEmbedding (unitChange v z w) := by
  apply reversible (unit_change v z w).measurable (unit_change v z⁻¹ w⁻¹).measurable
    (change_inverse v z w)
  intro x
  simpa only [inv_inv] using change_inverse v z⁻¹ w⁻¹ x

end Fourier

end TruthMines.Results.TripleProductBasic
