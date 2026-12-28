/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Lift

/-!
# Top radical and hyperspecial covariance

These actions are on arbitrary matrices, including those outside
the supported orbits.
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

public lemma charge_mul (χ : Scale v) (T : Orders) (u u' : Uppers v) :
    charge v χ T (u*u') = charge v χ T u * charge v χ T u' := by
  simp only [charge,Pi.mul_apply,Upper.first,mul_add,sum_add_distrib,neg_add,
    AddChar.map_add_eq_mul]

namespace Lifts

variable {χ : Scale v} {f : Section v} {F : Bundle v} (h : Lifts χ f F)
include h

public lemma right : compactRight v F := by
  intro T κ w d g k'
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  have he : (fun i => matrixTuple u m k i * (k' i).val) = matrixTuple u m (k*k') := by
    funext i
    simp only [matrixTuple,Pi.mul_apply,Subgroup.coe_mul,mul_assoc]
  rw [he,h,h]

public lemma left : radical v χ F := by
  intro T κ w d g u' hn
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  have he : (fun i => (u' i).val * matrixTuple u m k i) = matrixTuple (u'*u) m k := by
    funext i
    simp only [matrixTuple,Pi.mul_apply,Subgroup.coe_mul,mul_assoc]
  have hu : lastRoot (u'*u) = lastRoot u := by
    funext i
    rw [lastRoot,Pi.mul_apply,Upper.second,hn,zero_add]
    rfl
  rw [he,h,h,value,value,charge_mul,hu]
  split <;> simp [mul_assoc]

end Lifts

public lemma scaled_frame (u : Upper v) (m : B → ℤ)
    (k : ↥(finitePlaceIntegralSubgroup 3 v)) (a : Angular v) (s : LocalField v) :
    ∃ (u' : Upper v) (k' : ↥(finitePlaceIntegralSubgroup 3 v)),
      shear v (-s) * Gn.diag ![1,1,a.val] * (u.val * iwasawaDiagonal v m * k.val) =
        u'.val * iwasawaDiagonal v m * k'.val ∧
      u'.val.val 0 1 = u.val.val 0 1 ∧ u'.val.val 1 2 = a.val.val⁻¹ * u.val.val 1 2 - s := by
  let t : B → (LocalField v)ˣ := ![1,1,a.val]
  have ht : Gn.diag t ∈ finitePlaceIntegralSubgroup 3 v := by
    apply compact_diagonal
    intro i
    fin_cases i
    · exact norm_one
    · exact norm_one
    · exact (Place.mem_subgroup_fin v a.val).mp a.property
  have hc : Gn.diag t * iwasawaDiagonal v m = iwasawaDiagonal v m * Gn.diag t := by
    rw [iwasawaDiagonal,← map_mul,← map_mul,mul_comm t]
  refine ⟨Upper.translate (-s) * Upper.conjugate t u,⟨Gn.diag t,ht⟩*k,?_,?_,?_⟩
  · change shear v (-s) * Gn.diag t * _ = shear v (-s) *
      (Gn.diag t * u.val * (Gn.diag t)⁻¹) * iwasawaDiagonal v m * (Gn.diag t * k.val)
    rw [mul_assoc _ (iwasawaDiagonal v m) (Gn.diag t * k.val),
      ← mul_assoc (iwasawaDiagonal v m),← hc]
    group
  · rw [Upper.first,Upper.translate_first,Upper.conjugate_val]
    change 0 + (1 : LocalField v) * _ * (1 : LocalField v)⁻¹ = _
    simp
  · rw [Upper.second,Upper.translate_second,Upper.conjugate_val]
    change -s + (1 : LocalField v) * _ * a.val.val⁻¹ = _
    ring

public lemma Lifts.frame {χ : Scale v} {f : Section v} {F : Bundle v}
    (h : Lifts χ f F) (hs : spherical v f) : frameInvariant v F := by
  intro T κ w w' d g ε a s hε hu
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  choose u' k' he h₁ h₂ using fun i => scaled_frame (u i) (m i) (k i) (a i) (s i)
  have he' : (fun i => shear v (-s i) * Gn.diag ![1,1,(a i).val] * matrixTuple u m k i) =
      matrixTuple u' m k' := funext he
  let x := Base.read T κ m
  have hc : charge v χ T u' = charge v χ T u := by simp only [charge,h₁]
  have hb : f x w' (lastRoot u') (ε*d + ∑ i, entry v (κ i) (w' i) * s i) =
      f x w (lastRoot u) d := by
    apply hs x w w' _ _ _ _ ε (fun i => (a i).val.val) s 0 hε _ rfl
    intro i
    refine ⟨(Place.mem_subgroup_fin v _).mp (a i).property,(hu i).1,by simp,?_,?_⟩
    · rw [fiber,fiber,entry,entry,(hu i).2]
      ring
    · rw [lastRoot,h₂,Pi.zero_apply,mul_zero,add_zero]
      rfl
  rw [he',h,h,value,value,hc]
  split
  · exact congrArg _ hb
  · rfl

end TruthMines.Results.TripleProductBasic
