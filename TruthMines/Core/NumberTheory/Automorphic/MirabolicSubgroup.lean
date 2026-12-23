/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular

/-!
# The shared mirabolic subgroup of the matrix general linear group

This is the existing last-row stabilizer, used by both the global
mirabolic-Weyl generation theorem and the local Whittaker model. The
definition over arbitrary commutative rings is unchanged.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear

/-- A matrix is mirabolic if every maximal-index row equals the corresponding
row of the identity matrix (vacuous for `n = 0`, and fixing the bottom row
`Fin.last m` for `n = m + 1`). -/
def IsMirabolicMatrix {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ ⦃i : Fin n⦄, (∀ k : Fin n, k ≤ i) → ∀ j : Fin n, A i j = (1 : Matrix (Fin n) (Fin n) R) i j

theorem isMirabolicMatrix_one (n : ℕ) (R : Type*) [CommRing R] :
    IsMirabolicMatrix (1 : Matrix (Fin n) (Fin n) R) :=
  fun _ _ _ => rfl

theorem IsMirabolicMatrix.mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R}
    (ha : IsMirabolicMatrix A) (hb : IsMirabolicMatrix B) :
    IsMirabolicMatrix (A * B) := by
  intro i hi j
  rw [Matrix.mul_apply]
  have hrow : ∀ k : Fin n, A i k * B k j = (1 : Matrix (Fin n) (Fin n) R) i k * B k j :=
    fun k => by rw [ha hi k]
  simp_rw [hrow, ← Matrix.mul_apply, Matrix.one_mul]
  exact hb hi j

/-- The mirabolic subgroup `P_n(R) ≤ GL_n(R)` of invertible matrices whose
bottom row coincides with the bottom row of `1`. -/
def mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (GeneralLinearGroup (Fin n) R) where
  carrier := {g | IsMirabolicMatrix g.val}
  one_mem' := isMirabolicMatrix_one n R
  mul_mem' := IsMirabolicMatrix.mul
  inv_mem' {g} hg := by
    intro i hi j
    have h1 : ((1 : Matrix (Fin n) (Fin n) R) * (g⁻¹).val) i j = (g⁻¹).val i j := by
      rw [Matrix.one_mul]
    rw [← h1, Matrix.mul_apply]
    have hrow : ∀ k : Fin n,
        (1 : Matrix (Fin n) (Fin n) R) i k * (g⁻¹).val k j = g.val i k * (g⁻¹).val k j :=
      fun k => by rw [hg hi k]
    simp_rw [hrow, ← Matrix.mul_apply]
    exact congrFun (congrFun g.val_inv i) j

theorem mem_mirabolicSubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) :
    g ∈ mirabolicSubgroup n R ↔ IsMirabolicMatrix g.val := Iff.rfl

@[simp] theorem mem_mirabolicSubgroup_succ {m : ℕ} {R : Type*} [CommRing R]
    (g : GeneralLinearGroup (Fin (m + 1)) R) :
    g ∈ mirabolicSubgroup (m + 1) R ↔
      ∀ j : Fin (m + 1), g (Fin.last m) j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) j := by
  rw [mem_mirabolicSubgroup_iff, IsMirabolicMatrix]
  constructor
  · intro h j
    exact h Fin.le_last j
  · intro h i hi j
    have hil : i = Fin.last m := le_antisymm (Fin.le_last i) (hi (Fin.last m))
    subst hil
    exact h j

/-- The maximal upper unipotent subgroup `Gn.N n R` is contained in `mirabolicSubgroup n R`. -/
theorem N_le_mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Gn.N n R ≤ mirabolicSubgroup n R := by
  intro g hg i hi j
  exact (Gn.mem_N g).mp hg (hi j)

theorem diag_mem_mirabolicSubgroup_of_last_eq_one {m : ℕ} {R : Type*} [CommRing R]
    {a : Fin (m + 1) → Rˣ} (ha : a (Fin.last m) = 1) :
    Gn.diag a ∈ mirabolicSubgroup (m + 1) R := by
  rw [mem_mirabolicSubgroup_succ]
  intro j
  rw [Gn.val_diag, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : Fin.last m = j
  · subst h
    simp [ha]
  · simp [h]

theorem perm_mem_mirabolicSubgroup_of_apply_last {m : ℕ} {R : Type*} [CommRing R]
    {w : Equiv.Perm (Fin (m + 1))} (hw : w (Fin.last m) = Fin.last m) :
    Gn.perm R w ∈ mirabolicSubgroup (m + 1) R := by
  rw [mem_mirabolicSubgroup_succ]
  intro j
  rw [Gn.perm_apply, Matrix.one_apply]
  have heq : (Fin.last m = w j) ↔ (Fin.last m = j) := by
    constructor
    · intro h
      exact w.injective (hw.trans h)
    · rintro rfl
      exact hw.symm
  simp [heq]

end TruthMines.Core.NumberTheory.Automorphic
