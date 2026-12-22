/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.LocalUnipotent
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.ResidueSubspace

/-!
# Column subspaces of the actual Schubert matrices

The reduced minuscule diagonal projects onto the complementary
coordinate span. The upper triangular factor sends those standard
columns to exactly the normalized columns of the cell.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open Matrix
open TruthMines.Core.NumberTheory.Arith

noncomputable section

open scoped BigOperators

variable {k : Type*} [Field k] {n : ℕ}

/-- The residue of the minuscule diagonal on a field of residue values. -/
def coordinateResidueDiagonal (k : Type*) [Field k] (I : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) k :=
  Matrix.diagonal (fun i => if i ∈ I then 0 else 1)

theorem range_coordinateResidueDiagonal (k : Type*) [Field k] (I : Finset (Fin n)) :
    (coordinateResidueDiagonal k I).toLin'.range = coordinateResidueSubspace k I := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine (mem_coordinateResidueSubspace _ _).mpr fun i hi => ?_
    change (coordinateResidueDiagonal k I *ᵥ y) i = 0
    simp [coordinateResidueDiagonal,Matrix.mulVec_diagonal,hi]
  · intro hx
    refine ⟨x,?_⟩
    funext i
    change (coordinateResidueDiagonal k I *ᵥ x) i = x i
    by_cases hi : i ∈ I
    · simp [coordinateResidueDiagonal,Matrix.mulVec_diagonal,hi,
        (mem_coordinateResidueSubspace _ _).mp hx i hi]
    · simp [coordinateResidueDiagonal,Matrix.mulVec_diagonal,hi]

private theorem freeUnipotent_column (I : Finset (Fin n)) (c : minusculeFreePositions I → k)
    (j : (Iᶜ : Finset (Fin n))) :
    (freeUnipotent I c).val.toLin' (Pi.single j.val 1) = chartColumn I c j := by
  change (freeUnipotent I c).val *ᵥ Pi.single j.val 1 = _
  rw [Matrix.mulVec_single_one]
  funext i
  change (1 + freeEntryMatrix I c) i j.val = chartColumn I c j i
  by_cases h : (i,j.val) ∈ minusculeFreePositions I
  · have hne : i ≠ j.val := ne_of_lt (mem_freePositions.mp h).1
    simp [Matrix.add_apply,Matrix.one_apply_ne hne,freeEntryMatrix,chartColumn,h]
  · by_cases he : i = j.val
    · subst i
      simp [Matrix.add_apply,freeEntryMatrix,chartColumn,h]
    · simp [Matrix.add_apply,Matrix.one_apply_ne he,freeEntryMatrix,chartColumn,h,he]

private theorem coordinateResidueEquiv_sum_single (I : Finset (Fin n))
    (b : (Iᶜ : Finset (Fin n)) → k) :
    ((coordinateResidueEquiv k I b : coordinateResidueSubspace k I) : Fin n → k) =
      ∑ j, b j • Pi.single j.val (1 : k) := by
  classical
  funext i
  change (if hi : i ∈ I then 0 else b ⟨i,Finset.mem_compl.mpr hi⟩) =
    (∑ j : (Iᶜ : Finset (Fin n)), b j • Pi.single j.val (1 : k)) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i ∈ I
  · rw [dite_eq_left hi]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hne : i ≠ j.val := fun h => Finset.mem_compl.mp j.property (h ▸ hi)
    simp [Pi.single_eq_of_ne hne]
  · rw [dite_eq_right hi]
    let j : (Iᶜ : Finset (Fin n)) := ⟨i,Finset.mem_compl.mpr hi⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro l _ hlj
      have hne : i ≠ l.val := fun h => hlj (Subtype.ext h.symm)
      simp [Pi.single_eq_of_ne hne]
    · simp

/-- The residue image of the unipotent factor on the standard subspace is
the actual Schubert-cell subspace. -/
theorem map_coordinateResidueSubspace_freeUnipotent (I : Finset (Fin n))
    (c : minusculeFreePositions I → k) :
    (coordinateResidueSubspace k I).map (freeUnipotent I c).val.toLin' = chartSubspace I c := by
  have h (b : (Iᶜ : Finset (Fin n)) → k) :
      (freeUnipotent I c).val.toLin' (coordinateResidueEquiv k I b).val = chartSynthesis I c b := by
    rw [coordinateResidueEquiv_sum_single,map_sum]
    unfold chartSynthesis
    simp only [map_smul,freeUnipotent_column]
    rfl
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨b,hb⟩ := (coordinateResidueEquiv k I).surjective ⟨z,hz⟩
    refine ⟨b,?_⟩
    rw [← h, hb]
  · rintro ⟨b,rfl⟩
    exact ⟨(coordinateResidueEquiv k I b).val,(coordinateResidueEquiv k I b).property,h b⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
