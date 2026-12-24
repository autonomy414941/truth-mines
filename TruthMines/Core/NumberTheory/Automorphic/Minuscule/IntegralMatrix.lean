/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.LocalStabilizer
public import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant

/-!
# Reduction of integral matrices before taking their column subspaces

A minuscule diagonal is integral but is not an automorphism of the integral
lattice. Reduce its matrix without requiring an integral inverse, using
exactly the same residue map as for integral automorphisms.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open Matrix
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "CompletionAt" => (fun v : FinPlace K => Place.Completion (Place.fin v))

/-- Place an integral matrix in the existing integer subring without
choosing any other presentation of the completion. -/
def integerMatrix (v : FinPlace K) (A : Matrix (Fin n) (Fin n) (CompletionAt v))
    (hA : A ∈ (Place.fin v).subring.matrix) : Matrix (Fin n) (Fin n) (Local.integers (CompletionAt v)) :=
  fun i j => ⟨A i j,hA i j⟩

/-- The entrywise reduction of an integral matrix, without an invertibility
assumption over the integer ring. -/
def reduceIntegerMatrix (v : FinPlace K) (A : Matrix (Fin n) (Fin n) (CompletionAt v))
    (hA : A ∈ (Place.fin v).subring.matrix) : Matrix (Fin n) (Fin n) (Local.res (CompletionAt v)) :=
  (integerMatrix v A hA).map (IsLocalRing.residue _)

theorem reduceIntegerMatrix_mul (v : FinPlace K) {A B : Matrix (Fin n) (Fin n) (CompletionAt v)}
    (hA : A ∈ (Place.fin v).subring.matrix) (hB : B ∈ (Place.fin v).subring.matrix) :
    reduceIntegerMatrix v (A*B) (((Place.fin v).subring.matrix (n := Fin n)).mul_mem hA hB) =
      reduceIntegerMatrix v A hA * reduceIntegerMatrix v B hB := by
  have h : integerMatrix v (A*B) (((Place.fin v).subring.matrix (n := Fin n)).mul_mem hA hB) =
      integerMatrix v A hA * integerMatrix v B hB := by
    let ι := (Local.integers (CompletionAt v)).toSubring.subtype
    apply Matrix.map_injective (f := ι) Subtype.val_injective
    change (integerMatrix v (A*B) _).map ι = (integerMatrix v A hA * integerMatrix v B hB).map ι
    rw [Matrix.map_mul]
    rfl
  unfold reduceIntegerMatrix
  rw [h,Matrix.map_mul]

theorem hasIntegralEntries_of_integralGroup (v : FinPlace K) (g : finitePlaceIntegralSubgroup n v) :
    g.val.val ∈ (Place.fin v).subring.matrix := by
  intro i j
  exact Local.mem_integers.mpr (finitePlaceIntegralEntryNorm v g.prop i j)

theorem reduceIntegerMatrix_integralGroup (v : FinPlace K) (g : finitePlaceIntegralSubgroup n v) :
    reduceIntegerMatrix v g.val.val (hasIntegralEntries_of_integralGroup v g) =
      (reduceIntegralGroup n v g).val := by
  ext i j
  rw [reduceIntegralGroup_apply_entry]
  change IsLocalRing.residue _ (integerMatrix v g.val.val _ i j) = IsLocalRing.residue _
    ((finitePlaceIntegralEquiv n v).symm g i j)
  congr 1
  apply Subtype.ext
  exact (finitePlaceIntegralEquiv_symm_apply_entry v g i j).symm

theorem hasIntegralEntries_minusculeDiagonal (v : FinPlace K) (I : Finset (Fin n)) :
    (minusculeDiagonal v I).val ∈ (Place.fin v).subring.matrix := by
  intro i j
  rw [minusculeDiagonal_matrix]
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi]; exact (integerUniformizer v).property
    · rw [ite_eq_right hi]; exact (Local.integers (CompletionAt v)).one_mem
  · rw [Matrix.diagonal_apply_ne _ h]
    exact (Local.integers (CompletionAt v)).zero_mem

/-- The actual diagonal reduces to zero in the uniformizer positions and
to one in all other positions. -/
theorem reduceIntegerMatrix_minusculeDiagonal (v : FinPlace K) (I : Finset (Fin n)) :
    reduceIntegerMatrix v (minusculeDiagonal v I).val (hasIntegralEntries_minusculeDiagonal v I) =
      Matrix.diagonal (fun i => if i ∈ I then (0 : Local.res (CompletionAt v)) else 1) := by
  have hπ : IsLocalRing.residue _ (integerUniformizer v) = 0 :=
    (residue_eq_zero_iff_dvd_integerUniformizer v _).mpr dvd_rfl
  ext i j
  change IsLocalRing.residue _ (integerMatrix v (minusculeDiagonal v I).val _ i j) = _
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi,← hπ]
      congr 1
      apply Subtype.ext
      change (minusculeDiagonal v I).val i i = (v.uniformizer : CompletionAt v)
      simp [minusculeDiagonal_matrix,hi]
    · rw [ite_eq_right hi,← map_one (IsLocalRing.residue (Local.integers (CompletionAt v)))]
      congr 1
      apply Subtype.ext
      change (minusculeDiagonal v I).val i i = 1
      simp [minusculeDiagonal_matrix,hi]
  · rw [Matrix.diagonal_apply_ne _ hij,← map_zero (IsLocalRing.residue (Local.integers (CompletionAt v)))]
    congr 1
    apply Subtype.ext
    change (minusculeDiagonal v I).val i j = 0
    simp [minusculeDiagonal_matrix,hij]

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
