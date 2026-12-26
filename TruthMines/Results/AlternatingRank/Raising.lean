module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Matrices for multiplication by a variable in the commutative square-zero
algebra. Work in the squarefree monomial basis. Lowering is the transpose
and the occupation operator is diagonal.
-/

@[expose] public section

open Matrix

namespace TruthMines.AlternatingRank

variable {ι : Type*} [DecidableEq ι] (K : Type*) [Field K]

def up (i : ι) : Matrix (Finset ι) (Finset ι) K :=
  Matrix.of fun s t => if i ∈ s then if s.erase i = t then 1 else 0 else 0

def down (i : ι) : Matrix (Finset ι) (Finset ι) K :=
  Matrix.of fun s t => if i ∉ s then if insert i s = t then 1 else 0 else 0

def occupied (i : ι) : Matrix (Finset ι) (Finset ι) K :=
  diagonal fun s => if i ∈ s then 1 else 0

variable [Fintype ι]

theorem up_mul {m : Type*} (i : ι) (X : Matrix (Finset ι) m K) (s t) :
    (up K i * X) s t = if i ∈ s then X (s.erase i) t else 0 := by
  by_cases hi : i ∈ s <;> simp [Matrix.mul_apply, up, hi]

theorem down_mul {m : Type*} (i : ι) (X : Matrix (Finset ι) m K) (s t) :
    (down K i * X) s t = if i ∉ s then X (insert i s) t else 0 := by
  by_cases hi : i ∈ s <;> simp [Matrix.mul_apply, down, hi]

@[simp] theorem up_sq (i : ι) : up K i * up K i = 0 := by
  ext s t
  rw [up_mul]
  simp [up]

@[simp] theorem down_sq (i : ι) : down K i * down K i = 0 := by
  ext s t
  rw [down_mul]
  simp [down]

theorem up_comm (i j : ι) : up K i * up K j = up K j * up K i := by
  by_cases hij : i = j
  · rw [hij]
  ext s t
  rw [up_mul, up_mul]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [up, hi, hj, hij, Ne.symm hij, Finset.erase_right_comm (s := s) (a := i) (b := j)]

theorem up_down (i : ι) : up K i * down K i = occupied K i := by
  ext s t
  rw [up_mul]
  by_cases hi : i ∈ s <;> simp [down, occupied, diagonal_apply, hi]

theorem down_up (i : ι) : down K i * up K i + up K i * down K i = 1 := by
  ext s t
  rw [Matrix.add_apply, down_mul, up_mul]
  by_cases hi : i ∈ s <;> simp [up, down, one_apply, hi]

theorem down_up_comm {i j : ι} (h : i ≠ j) :
    down K i * up K j = up K j * down K i := by
  ext s t
  rw [down_mul, up_mul]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [up, down, hi, hj, h, h.symm, Finset.erase_insert_of_ne h]

theorem up_occupied (i : ι) : up K i * occupied K i = 0 := by
  rw [← up_down, ← Matrix.mul_assoc, up_sq, Matrix.zero_mul]

theorem occupied_up (i : ι) : occupied K i * up K i = up K i := by
  ext s t
  rw [occupied, diagonal_mul]
  by_cases hi : i ∈ s <;> simp [hi, up]

theorem up_occupied_comm {i j : ι} (h : i ≠ j) :
    up K i * occupied K j = occupied K j * up K i := by
  rw [← up_down, ← Matrix.mul_assoc, up_comm, Matrix.mul_assoc,
    ← down_up_comm K h.symm, Matrix.mul_assoc]

end TruthMines.AlternatingRank
