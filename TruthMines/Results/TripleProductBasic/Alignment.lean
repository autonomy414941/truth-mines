/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Actions

/-!
# Comparing aligned row frames and tensor components
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Overlaps of the row frames

If the second entry of every paired row is zero in both frames,
the change of basis is upper triangular with unit diagonal entries.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

@[expose] public def aligned (r : Rotation v) : Prop := ∀ i, (r.1 i).val.val 1 0 = 0

private lemma diagonal_units (k : ↥(finitePlaceIntegralSubgroup 2 v)) (hk : k.val.val 1 0 = 0) :
    ‖k.val.val 0 0‖ = 1 ∧ ‖k.val.val 1 1‖ = 1 := by
  have h := finitePlaceIntegralSubgroup_norm_det v k.property
  rw [Matrix.det_fin_two,hk,mul_zero,sub_zero,norm_mul] at h
  have ha := finitePlaceIntegralEntryNorm v k.property 0 0
  have hb := finitePlaceIntegralEntryNorm v k.property 1 1
  exact ⟨le_antisymm ha (h ▸ mul_le_of_le_one_right (norm_nonneg _) hb),
    le_antisymm hb (h ▸ mul_le_of_le_one_left (norm_nonneg _) ha)⟩

public lemma aligned.units {r : Rotation v} (hr : aligned r) (i : B) :
    ‖(r.1 i).val.val 0 0‖ = 1 ∧ ‖(r.1 i).val.val 1 1‖ = 1 := diagonal_units _ (hr i)

public lemma aligned.inv {r : Rotation v} (hr : aligned r) : aligned r⁻¹ := by
  intro i
  let k := r.1 i
  have he : (k.val⁻¹).val * k.val.val = (1 : Matrix (Fin 2) (Fin 2) (LocalField v)) :=
    k.val.inv_val
  have h := congrArg (fun M => M 1 0) he
  change ((k.val⁻¹).val * k.val.val) 1 0 = (1 : Matrix (Fin 2) (Fin 2) (LocalField v)) 1 0 at h
  rw [Matrix.mul_apply,Fin.sum_univ_two,hr i,mul_zero,add_zero,Matrix.one_apply,
    ite_eq_right (by decide)] at h
  exact (mul_eq_zero.mp h).resolve_right (norm_ne_zero_iff.mp (by rw [(hr.units i).1]; simp))

public lemma aligned_of_row {T κ : Levels} {w : Angles v} {d : LocalField v}
    {r : Rotation v} (h : ∀ i, (turn v (coordinates v T κ w d) r).1 i 1 = 0) :
    aligned r := by
  have ha : aligned r⁻¹ := by
    intro i
    have he := h i
    rw [turn_row] at he
    exact (mul_eq_zero.mp he).resolve_right (Units.ne_zero _)
  simpa only [inv_inv] using ha.inv

public lemma aligned.row_norm {r : Rotation v} (hr : aligned r) (T κ : Levels)
    (w : Angles v) (d : LocalField v) (i : B) :
    ‖(turn v (coordinates v T κ w d) r).1 i 0‖ = v.step ^ (-(T i)) := by
  rw [turn_row,norm_mul,norm_power]
  change ‖((r⁻¹).1 i).val.val 0 0‖ * _ = _
  rw [(hr.inv.units i).1,one_mul]

end Geometry

end

/-!
## Embedding the two-dimensional compact factors

The lower block acts on the matrix rows while leaving the first
row fixed.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

private lemma zero_index :
    (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ B).symm 0 = .inl 0 :=
  (Equiv.symm_apply_eq _).mpr rfl

private lemma succ_index (j : Fin 2) :
    (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ B).symm j.succ = .inr j := by
  exact (by decide : ∀ j : Fin 2, (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ B).symm j.succ = .inr j) j

variable (r : Rotation v) (i : B)

public lemma block_first (j : B) : (block v r i).val 0 j = if j = 0 then 1 else 0 := by
  change Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (LocalField v)) 0 0 (r.1 i).val.val
    (finSumFinEquiv.symm 0) (finSumFinEquiv.symm j) = _
  induction j using Fin.cases
  · rw [zero_index,fromBlocks_apply₁₁]; simp
  · rw [zero_index,succ_index,fromBlocks_apply₁₂]; simp

public lemma block_left (j : Fin 2) : (block v r i).val j.succ 0 = 0 := by
  change Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (LocalField v)) 0 0 (r.1 i).val.val
    (finSumFinEquiv.symm j.succ) (finSumFinEquiv.symm 0) = _
  rw [zero_index,succ_index,fromBlocks_apply₂₁]
  rfl

public lemma block_lower (j l : Fin 2) :
    (block v r i).val j.succ l.succ = (r.1 i).val.val j l := by
  change Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (LocalField v)) 0 0 (r.1 i).val.val
    (finSumFinEquiv.symm j.succ) (finSumFinEquiv.symm l.succ) = _
  rw [succ_index,succ_index,fromBlocks_apply₂₂]

private lemma block_subring (j l : B) :
    (block v r i).val j l ∈ (Place.fin v).subring := by
  induction j using Fin.cases
  · rw [block_first]; split <;> simp
  · induction l using Fin.cases
    · rw [block_left]; simp
    · rw [block_lower,Place.mem_subring_fin]
      exact finitePlaceIntegralEntryNorm v (r.1 i).property _ _

public lemma block_compact : block v r i ∈ finitePlaceIntegralSubgroup 3 v := by
  rw [finitePlaceIntegralSubgroup,integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff]
  refine ⟨block_subring r i,?_⟩
  have he : (block v r i)⁻¹ = block v r⁻¹ i := (congrFun (block_inv r) i).symm
  change ((block v r i)⁻¹).val ∈ _
  rw [he]
  exact block_subring r⁻¹ i

end Geometry

end

/-!
## Transformation of the four open fiber coordinates

The common scalar includes the three lower diagonal entries. The
third-order tensor is kept throughout the calculation.
-/

section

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

end

end TruthMines.Results.TripleProductBasic
