/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Extension
public import TruthMines.Results.TripleProductBasic.Statement.Physical
public import TruthMines.Results.TripleProductBasic.RadicalChange

/-!
# The original paired character on all row directions

The top unipotent transforms exactly with the pairing of (3.6.4)
in the paired row coordinates.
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

open Matrix
open scoped Matrix

namespace Geometry

private lemma inverse_phase (χ : Scale v) (z : LocalField v) :
    phase v (opposite v χ) (-z) = phase v χ z := by
  change (Place.fin v).psi ((-χ.val.val) * (-z)) = (Place.fin v).psi (χ.val.val * z)
  rw [neg_mul_neg]

public lemma Extends.character {F : Bundle v} {b : Physical v} {χ : Scale v}
    (h : Extends F b) (hf : radical v (opposite v χ) F) : physicalRadical v χ b := by
  intro p g u hu
  by_cases hp : p ∈ openOrbit v
  swap
  · rw [h.2 _ _ hp,h.2 _ _ hp,mul_zero]
  obtain ⟨T,κ,w,d,r,rfl⟩ := hp
  choose u' h₁ h₂ h₃ using fun i => rotated_upper r i (u i) (hu i)
  have he : block v r * (fun i => (u i).val * g i) =
      (fun i => (u' i).val * (block v r * g) i) := by
    funext i
    rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,← h₁,mul_assoc]
  rw [h.1,h.1,he,prolong,prolong]
  by_cases hi : 0 ≤ T ∧ 0 ≤ κ
  swap
  · rw [ite_eq_right hi,ite_eq_right hi,mul_zero]
  have hc : charge v (opposite v χ) (fun i => (T i).toNat) u' =
      phase v (opposite v χ) (-(∑ i, ∑ j : Fin 2, (turn v (coordinates v T κ w d) r).1 i j *
        (u i).val.val 0 j.succ)) := by
    unfold charge
    congr 2
    apply sum_congr rfl
    intro i _
    rw [Int.toNat_of_nonneg (hi.1 i),h₃,mul_sum]
    exact sum_congr rfl fun j _ => by rw [turn_row]; ac_rfl
  rw [ite_eq_left hi,ite_eq_left hi,hf _ _ _ _ _ u' h₂,hc,inverse_phase]
  ac_rfl

end Geometry

end TruthMines.Results.TripleProductBasic
