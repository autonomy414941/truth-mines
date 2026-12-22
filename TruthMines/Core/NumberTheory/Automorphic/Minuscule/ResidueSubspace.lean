/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Coordinate residue subspaces and block stabilizers

A minuscule diagonal has residue image the coordinate subspace of vectors
vanishing in its uniformizer indices. The exact stabilizer criterion is
entrywise vanishing of the corresponding off-diagonal block.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open scoped BigOperators Matrix

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

/-- The standard residue subspace of vectors which vanish at the
uniformizer indices. -/
def coordinateResidueSubspace (k : Type*) [Field k] (I : Finset (Fin n)) :
    Submodule k (Fin n → k) :=
  Submodule.pi (I : Set (Fin n)) (fun _ => (⊥ : Submodule k k))

theorem mem_coordinateResidueSubspace (I : Finset (Fin n)) (x : Fin n → k) :
    x ∈ coordinateResidueSubspace k I ↔ ∀ i ∈ I, x i = 0 := by
  simp [coordinateResidueSubspace,Submodule.mem_pi]

/-- Coordinates on the complement give the actual rank of the
standard residue subspace. -/
def coordinateResidueEquiv (k : Type*) [Field k] (I : Finset (Fin n)) :
    ((Iᶜ : Finset (Fin n)) → k) ≃ₗ[k] coordinateResidueSubspace k I where
  toFun x := ⟨fun i => if hi : i ∈ I then 0 else x ⟨i,Finset.mem_compl.mpr hi⟩,
    (mem_coordinateResidueSubspace _ _).mpr (fun i hi => by simp [hi])⟩
  invFun x i := (x : Fin n → k) i.val
  left_inv x := by
    funext i
    have h := Finset.mem_compl.mp i.property
    simp [h]
  right_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · simp [hi,(mem_coordinateResidueSubspace _ _).mp x.property i hi]
    · simp [hi]
  map_add' x y := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I <;> simp [hi]
  map_smul' a x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I <;> simp [hi]

theorem finrank_coordinateResidueSubspace (k : Type*) [Field k] (I : Finset (Fin n)) :
    Module.finrank k (coordinateResidueSubspace k I) = n - I.card := by
  rw [← (coordinateResidueEquiv k I).finrank_eq]
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]

/-- The residue coordinate subspace is preserved precisely when the
indicated block vanishes. No invertibility or algebraic group hypothesis
is required for this entrywise criterion. -/
theorem map_coordinateResidueSubspace_le_iff (I : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) k) :
    (coordinateResidueSubspace k I).map A.toLin' ≤ coordinateResidueSubspace k I ↔
      ∀ i ∈ I, ∀ j ∉ I, A i j = 0 := by
  constructor
  · intro h i hi j hj
    have hx : Pi.single j (1 : k) ∈ coordinateResidueSubspace k I := by
      apply (mem_coordinateResidueSubspace _ _).mpr
      intro a ha
      simp [Pi.single_eq_of_ne (show a ≠ j from fun he => hj (he ▸ ha))]
    have hz := (mem_coordinateResidueSubspace _ _).mp (h ⟨_, hx, rfl⟩) i hi
    change (A *ᵥ Pi.single j (1 : k)) i = 0 at hz
    simpa [Matrix.mulVec_single_one] using hz
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := hy
    apply (mem_coordinateResidueSubspace _ _).mpr
    intro i hi
    change (∑ j, A i j * x j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ I
    · rw [(mem_coordinateResidueSubspace _ _).mp hx j hj,mul_zero]
    · rw [h i hi j hj,zero_mul]

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
