/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupBase
import Mathlib.Tactic.FinCases

/-!
# Removing the two by two block from the long matrix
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

open Matrix
open scoped Matrix

variable {v}

public lemma embedding_mul (h h' : FinitePlaceGL 2 v) :
    embedding v (h*h') = embedding v h * embedding v h' :=
  map_mul (Units.map (blockMatrix v)) h h'

private lemma embedding_val (h : FinitePlaceGL 2 v) :
    (embedding v h).val = !![1,0,0; 0,h.val 0 0,h.val 0 1; 0,h.val 1 0,h.val 1 1] := by
  ext i j
  change Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (LocalField v)) 0 0 h.val
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
  fin_cases i <;> fin_cases j <;> rfl

public lemma embedding_upper (h : Short v) :
    (embedding v h.val)⁻¹ = (Upper.translate (-h.val.val 0 1)).val := by
  apply Units.ext
  rw [show (embedding v h.val)⁻¹ = embedding v (h⁻¹).val from
    (map_inv (Units.map (blockMatrix v)) h.val).symm,embedding_val]
  have he : (h⁻¹).val.val 0 1 = -h.val.val 0 1 := by
    have e := short_mul (fun _ => h⁻¹) (fun _ => h) 0
    have eh : (fun _ : B => h⁻¹) * (fun _ => h) = 1 :=
      funext fun _ => inv_mul_cancel _
    rw [eh] at e
    exact eq_neg_of_add_eq_zero_left (e.symm.trans (Matrix.one_apply_ne (by decide)))
  rw [short_entry h⁻¹ (le_refl 0),short_entry h⁻¹ (le_refl 1),
    short_entry h⁻¹ (by decide : (0 : Fin 2) ≤ 1),he]
  change _ = Matrix.transvection (1 : B) 2 (-h.val.val 0 1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

namespace Level

variable (m : Level) (i : B)

@[expose] public def inverseAxes (v : FinPlace K) : B → (LocalField v)ˣ :=
  ![1,v.uniformizer ^ (-m.P i),v.uniformizer ^ (-m.R i)]

public lemma embedding_diag :
    (embedding v (iwasawaDiagonal v (m.H i)))⁻¹ = Gn.diag (m.inverseAxes i v) := by
  rw [inv_eq_iff_eq_inv,← map_inv]
  apply Units.ext
  rw [embedding_val,Gn.val_diag]
  ext j l
  fin_cases j <;> fin_cases l <;>
    simp [iwasawaDiagonal,inverseAxes,P,R]

public lemma diag_mul :
    Gn.diag (m.inverseAxes i v) * iwasawaDiagonal v (m.L i) =
      iwasawaDiagonal v (m.diag i) := by
  unfold iwasawaDiagonal
  rw [← map_mul]
  congr 1
  funext j
  fin_cases j
  · exact one_mul _
  · change v.uniformizer ^ (-m.P i) * v.uniformizer ^ m.L i 1 =
      v.uniformizer ^ (m.L i 1 - m.P i)
    rw [← _root_.zpow_add,neg_add_eq_sub]
  · change v.uniformizer ^ (-m.R i) * v.uniformizer ^ m.L i 2 =
      v.uniformizer ^ (m.L i 2 - m.R i)
    rw [← _root_.zpow_add,neg_add_eq_sub]

end Level

end Fourier

end TruthMines.Results.TripleProductBasic
