module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Frame
import Mathlib.Algebra.BigOperators.Fin

/-! # Plane Gale dual of a systematic eight-point arc -/

@[expose] public section

open Matrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

variable {F : Type*} [Field F]

/-- Five affine plane points followed by the three negative coordinate rows. -/
def systematicGale (a b : Fin 5 → F) : Matrix (Fin 8) (Fin 3) F :=
  .of (Fin.append (fun i : Fin 5 => ![1,a i,b i]) (fun i j : Fin 3 => -(1 : Matrix (Fin 3) (Fin 3) F) i j))

private theorem transpose_mulVec (a b : Fin 5 → F) (x : Fin 8 → F) (j : Fin 5) :
    ((systematicArc a b).transpose *ᵥ x) j =
      x (Fin.castAdd 3 j) + x 5 + a j * x 6 + b j * x 7 := by
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, systematicArc, Matrix.one_apply, add_assoc]

private theorem gale_front (a b : Fin 5 → F) (y : Fin 3 → F) (j : Fin 5) :
    (systematicGale a b *ᵥ y) (Fin.castAdd 3 j) = y 0 + a j * y 1 + b j * y 2 := by
  simp [systematicGale, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.append_left]

private theorem gale_back (a b : Fin 5 → F) (y : Fin 3 → F) (i : Fin 3) :
    (systematicGale a b *ᵥ y) (Fin.natAdd 5 i) = -y i := by
  change ∑ j, Fin.append (fun i : Fin 5 => ![1,a i,b i])
      (fun i j : Fin 3 => -(1 : Matrix (Fin 3) (Fin 3) F) i j) (Fin.natAdd 5 i) j * y j = _
  simp only [Fin.append_right]
  change ((-(1 : Matrix (Fin 3) (Fin 3) F)) *ᵥ y) i = _
  simp [Matrix.neg_mulVec]

/-- The column space of the explicit eight-by-three plane matrix is precisely
the space of linear relations among the eight systematic point representatives. -/
theorem systematicGale_range (a b : Fin 5 → F) :
    LinearMap.ker (systematicArc a b).transpose.mulVecLin =
      LinearMap.range (systematicGale a b).mulVecLin := by
  classical
  apply Submodule.ext
  intro x
  change (systematicArc a b).transpose *ᵥ x = 0 ↔ ∃ y, systematicGale a b *ᵥ y = x
  constructor
  · intro h
    let y : Fin 3 → F := fun i => -x (Fin.natAdd 5 i)
    refine ⟨y, funext (Fin.addCases (m := 5) (n := 3) (fun j => ?_) (fun i => ?_))⟩
    · have hz := congrFun h j
      rw [transpose_mulVec] at hz
      rw [gale_front]
      change -x 5 + a j * -x 6 + b j * -x 7 = x (Fin.castAdd 3 j)
      change x (Fin.castAdd 3 j) + x 5 + a j * x 6 + b j * x 7 = 0 at hz
      linear_combination -hz
    · rw [gale_back]
      exact neg_neg _
  · rintro ⟨y,rfl⟩
    funext j
    rw [transpose_mulVec, gale_front]
    change _ + (systematicGale a b *ᵥ y) (Fin.natAdd 5 (0 : Fin 3)) +
      a j * (systematicGale a b *ᵥ y) (Fin.natAdd 5 (1 : Fin 3)) +
      b j * (systematicGale a b *ᵥ y) (Fin.natAdd 5 (2 : Fin 3)) = 0
    simp only [gale_back]
    ring

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
