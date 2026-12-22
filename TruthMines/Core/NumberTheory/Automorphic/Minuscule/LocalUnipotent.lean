/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.LocalResidue
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.SchubertEquiv

/-!
# Upper triangular representatives for the minuscule residue cells

Only indices from a uniformizer row to a higher ordinary column may be
nonzero in C. Consequently C² = 0 over the integer ring itself. The
representative is (1+C) a_I, in that order.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open Matrix
open TruthMines.Core.NumberTheory.Arith

noncomputable section

open scoped BigOperators

variable {R : Type*} [Ring R] {n : ℕ}

/-- The square-zero matrix with the chosen coordinates in the free slots. -/
def freeEntryMatrix (I : Finset (Fin n)) (c : minusculeFreePositions I → R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if h : (i,j) ∈ minusculeFreePositions I then c ⟨(i,j),h⟩ else 0

theorem freeEntryMatrix_sq_zero (I : Finset (Fin n)) (c : minusculeFreePositions I → R) :
    freeEntryMatrix I c * freeEntryMatrix I c = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : (i,a) ∈ minusculeFreePositions I
  · have hj : (a,j) ∉ minusculeFreePositions I := fun h =>
      (mem_freePositions.mp ha).2.2 (mem_freePositions.mp h).2.1
    simp [freeEntryMatrix, ha, hj]
  · simp [freeEntryMatrix, ha]

/-- The integral unipotent with explicit inverse 1-C. -/
def freeUnipotent (I : Finset (Fin n)) (c : minusculeFreePositions I → R) :
    GeneralLinearGroup (Fin n) R :=
  ⟨1 + freeEntryMatrix I c, 1 - freeEntryMatrix I c, by
    rw [add_mul,one_mul,mul_sub,mul_one,freeEntryMatrix_sq_zero,sub_zero]
    abel, by
    rw [sub_mul,one_mul,mul_add,mul_one,freeEntryMatrix_sq_zero,add_zero]
    abel⟩

variable {K : Type*} [Field K] [NumberField K]

/-- Lift each independent residue coordinate once into the existing integer
ring. The particular lift disappears on passage to a matrix coset. -/
def liftFreeEntries (v : FinPlace K) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res (Place.fin v).Completion) :
    minusculeFreePositions I → Local.integers (Place.fin v).Completion :=
  fun i => (IsLocalRing.residue_surjective (R := Local.integers (Place.fin v).Completion) (c i)).choose

@[simp] theorem residue_liftFreeEntries (v : FinPlace K) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res (Place.fin v).Completion)
    (i : minusculeFreePositions I) :
    IsLocalRing.residue _ (liftFreeEntries v I c i) = c i :=
  (IsLocalRing.residue_surjective (R := Local.integers (Place.fin v).Completion) (c i)).choose_spec

/-- The integral factor of the representative, in the same K as the
principal series and the adelic restricted product. -/
def liftedUnipotent (v : FinPlace K) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res (Place.fin v).Completion) :
    finitePlaceIntegralSubgroup n v :=
  finitePlaceIntegralEquiv n v (freeUnipotent I (liftFreeEntries v I c))

theorem liftedUnipotent_apply (v : FinPlace K) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res (Place.fin v).Completion)
    (i j : Fin n) :
    (liftedUnipotent v I c).val i j =
      (((1 + freeEntryMatrix I (liftFreeEntries v I c)) i j :
        Local.integers (Place.fin v).Completion) : (Place.fin v).Completion) := rfl

/-- The same unipotent viewed in the upper Borel. -/
def liftedUnipotentBorel (v : FinPlace K) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res (Place.fin v).Completion) :
    upperBorel (F := (Place.fin v).Completion) n := by
  refine ⟨(liftedUnipotent v I c).val, mem_upperBorel_of_triangular _ ?_⟩
  intro i j hij
  rw [liftedUnipotent_apply]
  have h : (i,j) ∉ minusculeFreePositions I := fun hh => hij.not_gt (mem_freePositions.mp hh).1
  have hij' : j < i := hij
  have hne : i ≠ j := ne_of_gt hij'
  simp [Matrix.add_apply,Matrix.one_apply_ne hne,freeEntryMatrix,h]

theorem liftedUnipotentBorel_diagonal (v : FinPlace K) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res (Place.fin v).Completion) :
    upperBorelDiagonal n (liftedUnipotentBorel v I c) = 1 := by
  funext i
  apply Units.ext
  rw [upperBorelDiagonal_val]
  change (liftedUnipotent v I c).val i i = 1
  rw [liftedUnipotent_apply]
  simp [Matrix.add_apply,freeEntryMatrix,mem_freePositions]

/-- The honest upper triangular representative of a residual Schubert
cell, with the unipotent factor on the left of the diagonal. -/
def schubertRepresentative (v : FinPlace K) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res (Place.fin v).Completion) :
    upperBorel (F := (Place.fin v).Completion) n :=
  liftedUnipotentBorel v I c *
    diagonalInBorel (fun i => if i ∈ I then v.uniformizer else 1)

theorem schubertRepresentative_val (v : FinPlace K) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res (Place.fin v).Completion) :
    (schubertRepresentative v I c).val = (liftedUnipotent v I c).val * minusculeDiagonal v I :=
  rfl

theorem schubertRepresentative_diagonal_order (v : FinPlace K) (I : Finset (Fin n))
    (c : minusculeFreePositions I → Local.res (Place.fin v).Completion) (i : Fin n) :
    v.ord (upperBorelDiagonal n (schubertRepresentative v I c) i) = if i ∈ I then 1 else 0 := by
  unfold schubertRepresentative
  rw [map_mul, liftedUnipotentBorel_diagonal, one_mul, upperBorelDiagonal_diagonalInBorel]
  by_cases hi : i ∈ I <;> simp [hi]

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
