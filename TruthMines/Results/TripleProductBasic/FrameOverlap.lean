/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FiberComponents
public import TruthMines.Results.TripleProductBasic.BlockEntries
import Mathlib.Tactic.FinCases

/-!
# Compatibility of the tensor and matrix changes of frame

Normalize the first column to the specified power of the
uniformizer. The shear parameter has opposite signs in the last
tensor coordinate and in the two lower matrix rows.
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

variable {r : Rotation v} {T κ T' κ' : Levels} {w w' : Angles v} {d d' : LocalField v}

public lemma frame_levels
    (h : turn v (coordinates v T κ w d) r = coordinates v T' κ' w' d') :
    aligned r ∧ T = T' ∧ κ = κ' := by
  have hr := aligned_of_row (r := r) (T := T) (κ := κ) (w := w) (d := d) (by
    intro i; rw [h]; rfl)
  have hu : Function.Injective (fun n : ℤ => v.step ^ (-n)) :=
    fun a b he => neg_injective ((zpow_right_strictMono₀ v.one_lt_step).injective he)
  refine ⟨hr,funext fun i => hu ?_,funext fun i => hu ?_⟩
  · dsimp only
    rw [← hr.row_norm T κ w d i,h]
    exact norm_power v _
  · dsimp only
    rw [← hr.tip_norm T κ w d i,h,coordinate_tip,norm_entry]

public lemma frame_first (h : turn v (coordinates v T κ w d) r = coordinates v T κ w' d')
    (i : B) : (r.1 i).val.val 0 0 = 1 := by
  have he := congrArg (fun a : Ambient v => a.1 i 0)
    (show turn v (coordinates v T κ w' d') r⁻¹ = coordinates v T κ w d by
      rw [← h,turn_mul,mul_inv_cancel,turn_one])
  change (turn v (coordinates v T κ w' d') r⁻¹).1 i 0 = power v (T i) at he
  rw [turn_row,Prod.fst_inv,Pi.inv_apply,inv_inv] at he
  exact mul_right_cancel₀ (show power v (T i) ≠ 0 from Units.ne_zero _) (he.trans (one_mul _).symm)

public lemma block_shear (hr : aligned r) (i : B) (ha : (r.1 i).val.val 0 0 = 1)
    (u : Angular v) (hu : u.val.val = ((r.1 i).val.val 1 1)⁻¹) :
    (block v r i)⁻¹ = shear v (-(r.1 i).val.val 0 1) * Gn.diag ![1,1,u.val] := by
  rw [inv_eq_iff_eq_inv,_root_.mul_inv_rev,← map_inv]
  let t : B → (LocalField v)ˣ := ![1,1,u.val]⁻¹
  have h₂ : (t 2).val = (r.1 i).val.val 1 1 := by
    change (u.val⁻¹).val = _
    rw [Units.val_inv_eq_inv_val,hu,inv_inv]
  have h₁ : (t 1).val = 1 := rfl
  have h₀ : (t 0).val = 1 := rfl
  have hb (a b : Fin 2) := block_lower r i a b
  have hc (a : Fin 2) := block_left r i a
  have hz : (shear v (-(r.1 i).val.val 0 1))⁻¹ = shear v ((r.1 i).val.val 0 1) := by
    apply Units.ext
    change Matrix.transvection (1 : B) 2 (- -((r.1 i).val.val 0 1)) = _
    rw [neg_neg]
    rfl
  rw [hz]
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  change (block v r i).val a b =
    (Matrix.diagonal (fun j => (t j).val) * Matrix.transvection (1 : B) 2 ((r.1 i).val.val 0 1)) a b
  rw [Matrix.diagonal_mul]
  induction a using Fin.cases <;> induction b using Fin.cases
  · simp [block_first,h₀,Matrix.transvection]
  · rename_i j
    fin_cases j <;> simp [block_first,h₀,Matrix.transvection]
  · rename_i j
    rw [hc]
    fin_cases j <;> simp [Matrix.transvection]
  · rename_i j l
    rw [hb]
    fin_cases j <;> fin_cases l <;> simp [Matrix.transvection,ha,hr i,h₁,h₂]

end Geometry

end TruthMines.Results.TripleProductBasic
