/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupUpper
public import TruthMines.Results.TripleProductBasic.TensorAction
import Mathlib.Tactic.FinCases

/-!
# The short blocks in the tensor coordinates

The three first-row contributions produce the separate tips.
Their other terms all contribute to the same last coordinate.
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

variable {v}

public lemma power_add (v : FinPlace K) (a b : ℤ) :
    power v (a+b) = power v a * power v b := by rw [power,zpow_add]; rfl

public lemma power_zero (v : FinPlace K) : power v 0 = 1 := by simp [power]

public lemma power_neg (v : FinPlace K) (a : ℤ) : power v (-a) = (power v a)⁻¹ := by
  rw [power,zpow_neg,Units.val_inv_eq_inv_val]
  rfl

public lemma power_ne (v : FinPlace K) (a : ℤ) : power v a ≠ 0 := Units.ne_zero _

namespace Level

variable (m : Level) (h : ShortUppers v) (k : KParts v)

@[expose] public def rotate : Rotation v := (k.2,1)

@[expose] public def shortMatrix (i : B) : FinitePlaceGL 2 v :=
  (h i).val * iwasawaDiagonal v (m.H i) * (k.2 i).val

public lemma short_row (i : B) (j : Fin 2) :
    ((m.shortMatrix h k i)⁻¹).val j 0 =
      ((k.2 i)⁻¹).val.val j 0 * power v (m.T i) := by
  rw [shortMatrix,mul_inv_rev,mul_inv_rev,iwasawaDiagonal,← map_inv]
  change (((k.2 i)⁻¹).val.val * (Matrix.diagonal
    (fun l => ((v.uniformizer ^ m.H i l)⁻¹).val) * ((h i)⁻¹).val.val)) j 0 = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_mul,Matrix.diagonal_mul,
    short_entry ((h i)⁻¹) (le_refl 0),short_entry ((h i)⁻¹) (by decide : (0 : Fin 2) ≤ 1)]
  simp [T,P,power]

public lemma short_low (i : B) (j : Fin 2) :
    (m.shortMatrix h k i).val 1 j = power v (m.R i) * (k.2 i).val.val 1 j := by
  change ((h i).val.val * Matrix.diagonal (fun l => power v (m.H i l)) *
    (k.2 i).val.val) 1 j = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,Matrix.mul_diagonal,Matrix.mul_diagonal,
    short_entry (h i) (by decide : (0 : Fin 2) ≤ 1),short_entry (h i) (le_refl 1)]
  simp [R]

public lemma short_high (i : B) (j : Fin 2) :
    (m.shortMatrix h k i).val 0 j = power v (m.R i) *
      (power v (m.P i - m.R i) * (k.2 i).val.val 0 j +
        short h i * (k.2 i).val.val 1 j) := by
  change ((h i).val.val * Matrix.diagonal (fun l => power v (m.H i l)) *
    (k.2 i).val.val) 0 j = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,Matrix.mul_diagonal,Matrix.mul_diagonal,
    short_entry (h i) (le_refl 0)]
  have he : power v (m.P i) = power v (m.R i) * power v (m.P i - m.R i) := by
    rw [← power_add,add_sub_cancel]
  change (if (0 : Fin 2) = 0 then 1 else 0) * power v (m.P i) * _ +
    short h i * power v (m.R i) * _ = _
  rw [ite_eq_left rfl,he]
  ring

public lemma short_product (a : Corner) (i : B) :
    (∏ j, (m.shortMatrix h k j).val (tip i j) (a j)) =
      power v (∑ j, m.R j) * (power v (m.P i - m.R i) *
        tensorMatrix v (rotate k) (tip i) a +
        short h i * tensorMatrix v (rotate k) top a) := by
  rw [Fin.sum_univ_three,power_add,power_add]
  fin_cases i <;> simp [tensorMatrix,rotate,Fin.prod_univ_three,tip,top,short_high,short_low] <;>
    ring

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
