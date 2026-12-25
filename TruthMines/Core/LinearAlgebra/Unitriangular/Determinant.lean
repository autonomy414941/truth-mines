/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.LinearAlgebra.Unitriangular.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
/-! # Determinant of a unitriangular matrix -/
@[expose] public section
namespace TruthMines.Core.LinearAlgebra.Unitriangular
variable {R : Type*} [CommRing R] {n : ℕ}

@[simp] theorem det_toMatrix (u : Unitriangular n R) : u.toMatrix.det = 1 := by
  have h : u.toMatrix.IsUpperTriangular := fun _ _ hij => u.below_diag_zero hij
  rw [Matrix.det_of_isUpperTriangular h]
  simp

end TruthMines.Core.LinearAlgebra.Unitriangular
