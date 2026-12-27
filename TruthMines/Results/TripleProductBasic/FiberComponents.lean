/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Aligned

/-!
# Transformation of the four open fiber coordinates

The common scalar includes the three lower diagonal entries. The
third-order tensor is kept throughout the calculation.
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

@[expose] public def epsilon (r : Rotation v) : LocalField v :=
  r.2.val.val * ∏ i, (r.1 i).val.val 1 1

@[expose] public def ratio (r : Rotation v) (i : B) : LocalField v :=
  (r.1 i).val.val 0 0 * ((r.1 i).val.val 1 1)⁻¹

variable {r : Rotation v} (hr : aligned r)

include hr

public lemma aligned.epsilon_norm : ‖epsilon r‖ = 1 := by
  rw [Geometry.epsilon,norm_mul,norm_prod,(Place.mem_subgroup_fin v _).mp r.2.property,
    prod_eq_one (fun i _ => (hr.units i).2),one_mul]

public lemma aligned.ratio_norm (i : B) : ‖ratio r i‖ = 1 := by
  rw [Geometry.ratio,norm_mul,norm_inv,(hr.units i).1,(hr.units i).2,inv_one,one_mul]

private lemma tensor_level (i : B) (a : Corner) (ha : ∀ j, j ≠ i → a j = 1) :
    tensorMatrix v r (tip i) a =
      (r.1 i).val.val 0 (a i) * ((r.1 i).val.val 1 1)⁻¹ *
        ∏ j, (r.1 j).val.val 1 1 := by
  have hn : (r.1 i).val.val 1 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [(hr.units i).2]; simp)
  rw [tensorMatrix,Matrix.of_apply,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j => (r.1 j).val.val 1 1) (mem_univ i)]
  have hp : (∏ j ∈ univ.erase i, (r.1 j).val.val (tip i j) (a j)) =
      ∏ j ∈ univ.erase i, (r.1 j).val.val 1 1 := by
    apply prod_congr rfl
    intro j hj
    have h := (mem_erase.mp hj).1
    rw [tip,ite_eq_right h,ha j h]
  rw [hp,tip,ite_eq_left rfl,mul_assoc,inv_mul_cancel_left₀ hn]

public lemma aligned.tip_value (T κ : Levels) (w : Angles v) (d : LocalField v) (i : B) :
    (turn v (coordinates v T κ w d) r).2 (tip i) =
      epsilon r * ratio r i * entry v (κ i) (w i) := by
  have hz (a : Corner) (ha : a i = 1) : tensorMatrix v r a (tip i) = 0 := by
    rw [tensorMatrix,Matrix.of_apply]
    apply prod_eq_zero (mem_univ i)
    rw [ha,tip,ite_eq_left rfl,hr i]
  rw [turn_tensor,hz top rfl,mul_zero,zero_add,sum_eq_single_of_mem i (mem_univ i)]
  · rw [tensor_level hr i (tip i) (fun _ h => ite_eq_right h),tip,ite_eq_left rfl,
      Geometry.epsilon,Geometry.ratio]
    ac_rfl
  · intro j _ hn
    rw [hz (tip j) (ite_eq_right hn.symm),mul_zero]

public lemma aligned.tip_norm (T κ : Levels) (w : Angles v) (d : LocalField v) (i : B) :
    ‖(turn v (coordinates v T κ w d) r).2 (tip i)‖ = v.step ^ (-(κ i)) := by
  rw [hr.tip_value,norm_mul,norm_mul,hr.epsilon_norm,hr.ratio_norm,norm_entry,one_mul,one_mul]

public lemma aligned.top_value (T κ : Levels) (w : Angles v) (d : LocalField v) :
    (turn v (coordinates v T κ w d) r).2 top =
      epsilon r * d + ∑ i, epsilon r * entry v (κ i) (w i) * (r.1 i).val.val 0 1 *
        ((r.1 i).val.val 1 1)⁻¹ := by
  rw [turn_tensor,mul_add,mul_sum]
  congr 1
  · rw [Geometry.epsilon,tensorMatrix,Matrix.of_apply]
    unfold top
    ac_rfl
  · apply sum_congr rfl
    intro i _
    rw [tensor_level hr i top (fun _ _ => rfl),Geometry.epsilon]
    unfold top
    ac_rfl

omit hr

private lemma aligned_one (v : FinPlace K) : aligned (1 : Rotation v) := by
  intro i
  exact Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)

public lemma coordinate_tip (v : FinPlace K) (T κ : Levels) (w : Angles v) (d : LocalField v)
    (i : B) : (coordinates v T κ w d).2 (tip i) = entry v (κ i) (w i) := by
  rw [← turn_one (coordinates v T κ w d),(aligned_one v).tip_value]
  simp [epsilon,ratio]

public lemma coordinate_top (v : FinPlace K) (T κ : Levels) (w : Angles v) (d : LocalField v) :
    (coordinates v T κ w d).2 top = d := by
  rw [← turn_one (coordinates v T κ w d),(aligned_one v).top_value]
  simp [epsilon]

end Geometry

end TruthMines.Results.TripleProductBasic
