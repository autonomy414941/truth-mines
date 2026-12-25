/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! A determinant of a square matrix of homogeneous forms of degree d
is homogeneous of degree the matrix size times d. -/

@[expose] public noncomputable section
open MvPolynomial

namespace TruthMines.Core.Algebra.Polynomial

theorem determinant_isHomogeneous {R ι κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (MvPolynomial ι R)) {d : ℕ}
    (h : ∀ i j, (M i j).IsHomogeneous d) :
    M.det.IsHomogeneous (Fintype.card κ * d) := by
  classical
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro s _
  have hp : (∏ i : κ, M (s i) i).IsHomogeneous (Fintype.card κ * d) := by
    simpa [nsmul_eq_mul] using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : κ => M (s i) i) (fun _ => d) (fun i _ => h (s i) i)
  have hs : (↑(↑(Equiv.Perm.sign s) : ℤ) : MvPolynomial ι R).IsHomogeneous 0 := by
    simpa only [map_intCast] using
      (MvPolynomial.isHomogeneous_C (σ:=ι) ((↑(Equiv.Perm.sign s) : ℤ) : R))
  simpa only [zero_add] using hs.mul hp

end TruthMines.Core.Algebra.Polynomial
