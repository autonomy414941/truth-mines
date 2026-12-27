/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Bundle

/-!
# Simple-root coordinates and lower-row translations

Use the actual upper unipotent and the integral subgroup of GL₃.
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

namespace Upper

public lemma lower (u : Upper v) {i j : B} (h : j ≤ i) :
    u.val.val i j = if i = j then 1 else 0 := by
  rw [(Gn.mem_N u.val).mp u.property h,Matrix.one_apply]

public lemma first (u w : Upper v) :
    (u*w).val.val 0 1 = u.val.val 0 1 + w.val.val 0 1 := by
  change (u.val.val * w.val.val) 0 1 = _
  rw [Matrix.mul_apply,Fin.sum_univ_three,lower u (by decide : (0 : B) ≤ 0),
    lower w (by decide : (1 : B) ≤ 1),lower w (by decide : (1 : B) ≤ 2)]
  simp [add_comm]

public lemma second (u w : Upper v) :
    (u*w).val.val 1 2 = u.val.val 1 2 + w.val.val 1 2 := by
  change (u.val.val * w.val.val) 1 2 = _
  rw [Matrix.mul_apply,Fin.sum_univ_three,lower u (by decide : (0 : B) ≤ 1),
    lower u (by decide : (1 : B) ≤ 1),lower w (by decide : (2 : B) ≤ 2)]
  simp [add_comm]

public lemma first_inv (u : Upper v) : (u⁻¹).val.val 0 1 = -u.val.val 0 1 := by
  have h := first u⁻¹ u
  rw [inv_mul_cancel] at h
  exact eq_neg_of_add_eq_zero_left (h.symm.trans (Matrix.one_apply_ne (by decide)))

public lemma second_inv (u : Upper v) : (u⁻¹).val.val 1 2 = -u.val.val 1 2 := by
  have h := second u⁻¹ u
  rw [inv_mul_cancel] at h
  exact eq_neg_of_add_eq_zero_left (h.symm.trans (Matrix.one_apply_ne (by decide)))

@[expose] public def translate (y : LocalField v) : Upper v := by
  refine ⟨shear v y,?_⟩
  have h := (Whittaker.Genericity.upperUnipotentRoot (by decide : (1 : B) < 2) y).property
  rw [← Whittaker.Exhaustion.longestInversion_eq_upperUnipotent]
  exact h

public lemma translate_first (y : LocalField v) : (translate y).val.val 0 1 = 0 := by
  change Matrix.transvection (1 : B) 2 y 0 1 = _
  simp [Matrix.transvection]

public lemma translate_second (y : LocalField v) : (translate y).val.val 1 2 = y := by
  change Matrix.transvection (1 : B) 2 y 1 2 = _
  simp [Matrix.transvection]

end Upper

end TruthMines.Results.TripleProductBasic
