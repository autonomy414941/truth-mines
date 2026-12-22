module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxCoordinateDerivative

/-!
# Coordinate factors of the box Hodge Laplacians
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.LinearAlgebra.DiscreteHodge
open Matrix
open scoped Matrix

/-- The vertex Gram factor in the differentiated direction is the open path
vertex Laplacian. -/
theorem boxDirectionalFactor_vertexGram {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a : Fin 4}
    (hm : 0 < m a) (ha : a ∉ s) :
    let e := finCongr (show m a - 1 + 1 = boxCellSide m s a by simp [boxCellSide, ha]; omega)
    (boxDirectionalFactor m s a a).transpose * boxDirectionalFactor m s a a =
      Matrix.reindex e e ((pathIncidence (m a - 1)).transpose * pathIncidence (m a - 1)) := by
  dsimp only
  rw [boxDirectionalFactor_incidence hm ha]
  simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]

/-- The edge Gram factor in the differentiated direction is the open path
edge Laplacian. -/
theorem boxDirectionalFactor_edgeGram {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a : Fin 4}
    (hm : 0 < m a) (ha : a ∉ s) :
    let e := finCongr (show m a - 1 = boxCellSide m (insert a s) a by simp [boxCellSide])
    boxDirectionalFactor m s a a * (boxDirectionalFactor m s a a).transpose =
      Matrix.reindex e e (pathIncidence (m a - 1) * (pathIncidence (m a - 1)).transpose) := by
  dsimp only
  rw [boxDirectionalFactor_incidence hm ha]
  simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]

theorem boxDirectionalFactor_vertexGram_ne {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a i : Fin 4}
    (hi : i ≠ a) :
    (boxDirectionalFactor m s a i).transpose * boxDirectionalFactor m s a i = 1 := by
  rw [boxDirectionalFactor_identity hi]
  simp [Matrix.reindex_apply, Matrix.transpose_submatrix]

theorem boxDirectionalFactor_edgeGram_ne {m : Fin 4 → ℕ} {s : Finset (Fin 4)} {a i : Fin 4}
    (hi : i ≠ a) :
    boxDirectionalFactor m s a i * (boxDirectionalFactor m s a i).transpose = 1 := by
  rw [boxDirectionalFactor_identity hi]
  simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.transpose_one]
  let e : Fin (boxCellSide m (insert a s) i) ≃ Fin (boxCellSide m s i) :=
    finCongr (by simp [boxCellSide, hi])
  calc
    _ = ((1 * 1) : Matrix (Fin (boxCellSide m s i)) (Fin (boxCellSide m s i)) ℝ).submatrix e e :=
      Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
    _ = _ := by rw [Matrix.one_mul, Matrix.submatrix_one_equiv]

end TruthMines.YangMills4DPlaquetteCorrelationLength
