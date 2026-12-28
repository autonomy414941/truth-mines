/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupMatrix
public import TruthMines.Results.TripleProductBasic.DualAction
import Mathlib.Tactic.FinCases

/-!
# The compact diagonal reversing the radical character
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

@[expose] public def signs : B → (LocalField v)ˣ := ![-1,1,1]

@[expose] public def negative : FinitePlaceGL 3 v := Gn.diag (signs v)

@[expose] public def mirror : Gamma v := (fun _ => negative v,1,1)

public lemma negative_mem : negative v ∈ finitePlaceIntegralSubgroup 3 v := by
  apply compact_diagonal
  intro i
  fin_cases i <;> simp [signs]

public lemma mirror_pack : ∃ k, mirror v = pack v k :=
  ⟨(fun _ => ⟨_,negative_mem v⟩,1),rfl⟩

public lemma mirror_grade : grade v (mirror v) = 0 := by
  obtain ⟨k,he⟩ := mirror_pack v
  rw [he,grade_pack]

public lemma mirror_square : mirror v * mirror v = 1 := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (one_mul _) (one_mul _))
  change Gn.diag (signs v) * Gn.diag (signs v) = 1
  have he : signs v * signs v = 1 := by
    funext j
    fin_cases j <;> simp [signs]
  rw [← map_mul,he,map_one]

public lemma negative_commutes (m : B → ℤ) :
    negative v * iwasawaDiagonal v m = iwasawaDiagonal v m * negative v := by
  rw [negative,iwasawaDiagonal,← map_mul,← map_mul,mul_comm]

public lemma mirror_torus (m : Level) :
    mirror v * m.torus v = m.torus v * mirror v := by
  refine Prod.ext (funext fun i => negative_commutes v (m.L i))
    (Prod.ext ((one_mul _).trans (mul_one _).symm) ((one_mul _).trans (mul_one _).symm))

public lemma mirror_dilation (l : ℤ) :
    mirror v * dilation v l = dilation v l * mirror v := by
  exact Prod.ext (funext fun _ => negative_commutes v (d3 l))
    (Prod.ext ((one_mul _).trans (mul_one _).symm) ((one_mul _).trans (mul_one _).symm))

public lemma mirror_rotation (ε : Angular v) :
    mirror v * rotation v ε = rotation v ε * mirror v := by
  refine Prod.ext (funext fun i => ?_)
    (Prod.ext ((one_mul _).trans (mul_one _).symm) (one_mul _ |>.trans (mul_one _).symm))
  change negative v * embedding v (axis v ε) = embedding v (axis v ε) * negative v
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,negative,Gn.val_diag,embedding_val]
  ext j l
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  fin_cases j <;> fin_cases l <;> simp [signs]

end Fourier

end TruthMines.Results.TripleProductBasic
