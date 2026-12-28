/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.BlockEntries

/-!
# Rotating the top radical

The first row of the radical transforms on the right by the
inverse matrix. Pairing it with the normalized row is equivalent
to pairing the original row with the rotated direction.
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

private lemma lower_fixed (u : Upper v) (hu : u.val.val 1 2 = 0) (j : Fin 2) (l : B) :
    u.val.val j.succ l = (1 : Matrix B B (LocalField v)) j.succ l := by
  by_cases h : l ≤ j.succ
  · rw [Upper.lower u h,Matrix.one_apply]
  · have hx := (by decide : ∀ (j : Fin 2) (l : B), ¬l ≤ j.succ → j.succ = 1 ∧ l = 2) j l h
    rw [hx.1,hx.2,hu,Matrix.one_apply_ne (by decide)]

variable (r : Rotation v) (i : B) (u : Upper v) (hu : u.val.val 1 2 = 0)

private lemma first_fixed (l : B) : (block v r i * u.val).val 0 l = u.val.val 0 l := by
  simp [Units.val_mul,Matrix.mul_apply,block_first]

include hu in
private lemma lower_rotated (j : Fin 2) (l : B) :
    (block v r i * u.val * block v r⁻¹ i).val j.succ l =
    (1 : Matrix B B (LocalField v)) j.succ l := by
  have he (b : B) : (block v r i * u.val).val j.succ b = (block v r i).val j.succ b := by
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_succ,block_left,zero_mul,zero_add]
    simp only [lower_fixed u hu,Matrix.one_apply]
    induction b using Fin.cases <;> simp [block_left]
  have hi : block v r i * block v r⁻¹ i = 1 := by
    rw [block_inv,Pi.inv_apply,mul_inv_cancel]
  rw [Units.val_mul,Matrix.mul_apply]
  simp_rw [he]
  rw [← Matrix.mul_apply,← Units.val_mul,hi]
  rfl

private lemma first_rotated :
    (block v r i * u.val * block v r⁻¹ i).val 0 0 = 1 := by
  rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [first_fixed,block_left,mul_zero,sum_const_zero,add_zero,block_first,
    ite_true,mul_one,Upper.lower u (by decide : (0 : B) ≤ 0)]

include hu in
public lemma rotated_upper :
    ∃ u' : Upper v, u'.val * block v r i = block v r i * u.val ∧ u'.val.val 1 2 = 0 ∧
      u'.val.val 0 1 = ∑ j : Fin 2, ((r.1 i)⁻¹).val.val j 0 * u.val.val 0 j.succ := by
  let g := block v r i * u.val * block v r⁻¹ i
  have hg : g ∈ Gn.N 3 (LocalField v) := by
    apply (Gn.mem_N _).mpr
    intro a b h
    induction a using Fin.cases
    · have hb : b = 0 := by omega
      rw [hb,Matrix.one_apply_eq]
      exact first_rotated r i u
    · exact lower_rotated r i u hu _ _
  refine ⟨⟨g,hg⟩,?_,?_,?_⟩
  · change g * _ = _
    dsimp only [g]
    rw [block_inv,Pi.inv_apply,inv_mul_cancel_right]
  · exact (lower_rotated r i u hu 0 2).trans (Matrix.one_apply_ne (by decide))
  · change (block v r i * u.val * block v r⁻¹ i).val 0 (0 : Fin 2).succ = _
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_succ,block_first,ite_eq_right (by decide),
      mul_zero,zero_add]
    apply sum_congr rfl
    intro j _
    rw [first_fixed,block_lower,mul_comm]
    rfl

end Geometry

end TruthMines.Results.TripleProductBasic
