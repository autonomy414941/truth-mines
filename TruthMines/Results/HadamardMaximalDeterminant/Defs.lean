module

public import TruthMines.Results.HadamardMaximalDeterminant.Statement
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Core Definitions for the Hadamard Maximal Determinant Problem

Defines sign matrices (`±1` entries), circulant matrices, bordered bicirculant
matrices `X(a, b)` of odd order `2 * m + 1`, periodic autocorrelation functions
`paf`, Ehlich admissibility, and maximal determinant lower-bound predicates.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant

theorem isSignMatrix_borderedBicirculant {m : ℕ} {a b : Fin m → ℤ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1) :
    IsSignMatrix (borderedBicirculant a b) := by
  intro i j
  dsimp [borderedBicirculant, Matrix.reindex_apply, Matrix.submatrix_apply, borderedBicirculantSum]
  rcases (borderedEquiv m).symm i with ⟨⟩ | (i1 | i2) <;>
  rcases (borderedEquiv m).symm j with ⟨⟩ | (j1 | j2)
  · left; rfl
  · left; rfl
  · right; rfl
  · left; rfl
  · exact ha (j1 - i1)
  · exact hb (j2 - i1)
  · right; rfl
  · exact hb (i2 - j1)
  · rcases ha (i2 - j2) with h | h
    · right; simp [circulant, h]
    · left; simp [circulant, h]

theorem det_borderedBicirculant {m : ℕ} (a b : Fin m → ℤ) :
    (borderedBicirculant a b).det = (borderedBicirculantSum a b).det := by
  unfold borderedBicirculant
  exact Matrix.det_reindex_self (borderedEquiv m) (borderedBicirculantSum a b)

end TruthMines.Results.HadamardMaximalDeterminant
