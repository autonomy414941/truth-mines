/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RationalLattice
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Data.Matrix.Block

/-!
# The leading general-linear block in arbitrary rank

Part of the all-rank adelic cuspidal Whittaker reconstruction.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {m n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def leadingBlockEquiv (h : m ≤ n) : Fin m ⊕ Fin (n-m) ≃ Fin n :=
  (finSumFinEquiv : Fin m ⊕ Fin (n-m) ≃ Fin (m+(n-m))).trans (finCongr (Nat.add_sub_of_le h))

def tailIndex (h : m ≤ n) (i : Fin (n-m)) : Fin n :=
  ⟨m+i.val,by have hi := i.isLt; omega⟩

private theorem leadingBlockEquiv_inl (h : m ≤ n) (i : Fin m) :
    leadingBlockEquiv h (.inl i) = Fin.castLE h i := by
  apply Fin.ext
  rfl

private theorem leadingBlockEquiv_inr (h : m ≤ n) (i : Fin (n-m)) :
    leadingBlockEquiv h (.inr i) = tailIndex h i := by
  apply Fin.ext
  rfl

/-- Genuine inclusion by adjoining the complementary identity
block, defined directly by the common matrix block API. -/
def leadingBlockMatrix (h : m ≤ n) : Matrix (Fin m) (Fin m) R →* Matrix (Fin n) (Fin n) R where
  toFun A := Matrix.reindexRingEquiv R (leadingBlockEquiv h)
    (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (n-m)) (Fin (n-m)) R))
  map_one' := by rw [Matrix.fromBlocks_one,map_one]
  map_mul' A B := by rw [← map_mul,Matrix.fromBlocks_multiply]; simp

def leadingBlockGL (h : m ≤ n) : Gn m R →* Gn n R :=
  Units.map (leadingBlockMatrix h)

@[simp]
theorem leadingBlockGL_inl_inl (h : m ≤ n) (g : Gn m R) (i j : Fin m) :
    leadingBlockGL h g (Fin.castLE h i) (Fin.castLE h j) = g i j := by
  let e := leadingBlockEquiv h
  change Matrix.fromBlocks g.val 0 0 (1 : Matrix (Fin (n-m)) (Fin (n-m)) R)
    (e.symm (Fin.castLE h i)) (e.symm (Fin.castLE h j)) = _
  rw [← leadingBlockEquiv_inl h i,← leadingBlockEquiv_inl h j]
  simp only [e,Equiv.symm_apply_apply,Matrix.fromBlocks_apply₁₁,Matrix.zero_apply]

@[simp]
theorem leadingBlockGL_inl_inr (h : m ≤ n) (g : Gn m R) (i : Fin m) (j : Fin (n-m)) :
    leadingBlockGL h g (Fin.castLE h i) (tailIndex h j) = 0 := by
  let e := leadingBlockEquiv h
  change Matrix.fromBlocks g.val 0 0 (1 : Matrix (Fin (n-m)) (Fin (n-m)) R)
    (e.symm (Fin.castLE h i)) (e.symm (tailIndex h j)) = _
  rw [← leadingBlockEquiv_inl h i,← leadingBlockEquiv_inr h j]
  simp only [e,Equiv.symm_apply_apply,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply]

@[simp]
theorem leadingBlockGL_inr_inl (h : m ≤ n) (g : Gn m R) (i : Fin (n-m)) (j : Fin m) :
    leadingBlockGL h g (tailIndex h i) (Fin.castLE h j) = 0 := by
  let e := leadingBlockEquiv h
  change Matrix.fromBlocks g.val 0 0 (1 : Matrix (Fin (n-m)) (Fin (n-m)) R)
    (e.symm (tailIndex h i)) (e.symm (Fin.castLE h j)) = _
  rw [← leadingBlockEquiv_inr h i,← leadingBlockEquiv_inl h j]
  simp only [e,Equiv.symm_apply_apply,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]

@[simp]
theorem leadingBlockGL_inr_inr (h : m ≤ n) (g : Gn m R) (i j : Fin (n-m)) :
    leadingBlockGL h g (tailIndex h i) (tailIndex h j) = (1 : Matrix (Fin (n-m)) (Fin (n-m)) R) i j := by
  let e := leadingBlockEquiv h
  change Matrix.fromBlocks g.val 0 0 (1 : Matrix (Fin (n-m)) (Fin (n-m)) R)
    (e.symm (tailIndex h i)) (e.symm (tailIndex h j)) = _
  rw [← leadingBlockEquiv_inr h i,← leadingBlockEquiv_inr h j]
  simp only [e,Equiv.symm_apply_apply,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]

theorem leadingBlockGL_map (h : m ≤ n) (f : R →+* S) (g : Gn m R) :
    leadingBlockGL h (Gn.map f g) = Gn.map f (leadingBlockGL h g) := by
  apply GeneralLinearGroup.ext
  intro x y
  obtain ⟨a,rfl⟩ := (leadingBlockEquiv h).surjective x
  obtain ⟨b,rfl⟩ := (leadingBlockEquiv h).surjective y
  cases a <;> cases b <;>
    simp [leadingBlockEquiv_inl,leadingBlockEquiv_inr,GeneralLinearGroup.map,Matrix.one_apply]

/-- A block upper-triangular matrix in the standard finite indexing. -/
def upperBlocks (h : m ≤ n) (A : Matrix (Fin m) (Fin m) R)
    (X : Matrix (Fin m) (Fin (n - m)) R) (D : Matrix (Fin (n - m)) (Fin (n - m)) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.reindexRingEquiv R (leadingBlockEquiv h) (Matrix.fromBlocks A X 0 D)

@[simp] theorem upperBlocks_apply_head_head (h : m ≤ n)
    (A : Matrix (Fin m) (Fin m) R) (X : Matrix (Fin m) (Fin (n - m)) R)
    (D : Matrix (Fin (n - m)) (Fin (n - m)) R) (i j : Fin m) :
    upperBlocks h A X D (Fin.castLE h i) (Fin.castLE h j) = A i j := by
  let e := leadingBlockEquiv h
  change Matrix.fromBlocks A X 0 D (e.symm (Fin.castLE h i)) (e.symm (Fin.castLE h j)) = _
  rw [← leadingBlockEquiv_inl h i, ← leadingBlockEquiv_inl h j]
  simp only [e, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]

@[simp] theorem upperBlocks_apply_head_tail (h : m ≤ n)
    (A : Matrix (Fin m) (Fin m) R) (X : Matrix (Fin m) (Fin (n - m)) R)
    (D : Matrix (Fin (n - m)) (Fin (n - m)) R) (i : Fin m) (j : Fin (n - m)) :
    upperBlocks h A X D (Fin.castLE h i) (tailIndex h j) = X i j := by
  let e := leadingBlockEquiv h
  change Matrix.fromBlocks A X 0 D (e.symm (Fin.castLE h i)) (e.symm (tailIndex h j)) = _
  rw [← leadingBlockEquiv_inl h i, ← leadingBlockEquiv_inr h j]
  simp only [e, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂]

@[simp] theorem upperBlocks_apply_tail_head (h : m ≤ n)
    (A : Matrix (Fin m) (Fin m) R) (X : Matrix (Fin m) (Fin (n - m)) R)
    (D : Matrix (Fin (n - m)) (Fin (n - m)) R) (i : Fin (n - m)) (j : Fin m) :
    upperBlocks h A X D (tailIndex h i) (Fin.castLE h j) = 0 := by
  let e := leadingBlockEquiv h
  change Matrix.fromBlocks A X 0 D (e.symm (tailIndex h i)) (e.symm (Fin.castLE h j)) = _
  rw [← leadingBlockEquiv_inr h i, ← leadingBlockEquiv_inl h j]
  simp only [e, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

@[simp] theorem upperBlocks_apply_tail_tail (h : m ≤ n)
    (A : Matrix (Fin m) (Fin m) R) (X : Matrix (Fin m) (Fin (n - m)) R)
    (D : Matrix (Fin (n - m)) (Fin (n - m)) R) (i j : Fin (n - m)) :
    upperBlocks h A X D (tailIndex h i) (tailIndex h j) = D i j := by
  let e := leadingBlockEquiv h
  change Matrix.fromBlocks A X 0 D (e.symm (tailIndex h i)) (e.symm (tailIndex h j)) = _
  rw [← leadingBlockEquiv_inr h i, ← leadingBlockEquiv_inr h j]
  simp only [e, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

/-- The block positions cover all actual row/column indices. -/
theorem leadingBlockIndex_cases (h : m ≤ n) (i : Fin n) :
    (∃ j : Fin m, Fin.castLE h j = i) ∨ (∃ j : Fin (n - m), tailIndex h j = i) := by
  obtain ⟨a, ha⟩ := (leadingBlockEquiv h).surjective i
  cases a
  · exact .inl ⟨_, (leadingBlockEquiv_inl h _).symm.trans ha⟩
  · exact .inr ⟨_, (leadingBlockEquiv_inr h _).symm.trans ha⟩

/-- Head-block conjugation of a parabolic radical multiplies its rectangular
cross-block matrix on the left, and leaves the bottom block unchanged. -/
theorem leadingBlockGL_conj_upperBlocks (h : m ≤ n) (g : Gn m R)
    (X : Matrix (Fin m) (Fin (n - m)) R) (D : Matrix (Fin (n - m)) (Fin (n - m)) R) :
    (leadingBlockGL h g).val * upperBlocks h 1 X D * (leadingBlockGL h g)⁻¹.val =
      upperBlocks h 1 (g.val * X) D := by
  let e := Matrix.reindexRingEquiv R (leadingBlockEquiv h)
  let I : Matrix (Fin (n - m)) (Fin (n - m)) R := 1
  rw [← map_inv]
  change e (Matrix.fromBlocks g.val 0 0 I) *
    e (Matrix.fromBlocks 1 X 0 D) * e (Matrix.fromBlocks (g⁻¹).val 0 0 I) = _
  rw [← map_mul, ← map_mul]
  change e (Matrix.fromBlocks g.val 0 0 I * Matrix.fromBlocks 1 X 0 D *
    Matrix.fromBlocks (g⁻¹).val 0 0 I) =
      e (Matrix.fromBlocks 1 (g.val * X) 0 D)
  congr 1
  simp [I, Matrix.fromBlocks_multiply, g.val_inv]


end TruthMines.Core.NumberTheory.Automorphic.Global
