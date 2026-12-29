/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.TensorAction
public import TruthMines.Results.TripleProductBasic.DiagonalAction

/-!
# Overlaps of the row frames

If the second entry of every paired row is zero in both frames,
the change of basis is upper triangular with unit diagonal entries.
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

end TruthMines.Results.TripleProductBasic
