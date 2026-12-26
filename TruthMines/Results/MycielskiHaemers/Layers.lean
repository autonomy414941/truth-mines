module

public import TruthMines.Results.MycielskiHaemers.Blocks
public import TruthMines.Results.MycielskiHaemers.Generic

/-! Auxiliary representations and their independent changes of basis.
At the bottom layer no auxiliary edge constraint is needed. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open Matrix

variable {V : Type} (G : SimpleGraph V) (K : Type*) [Field K]
  {r : ℕ} (c : Fin (r+1) → ℕ)

structure Layers where
  X : ∀ i, V → Matrix (Band c i) (Fin (c i)) K
  Y : ∀ i, V → Matrix (Fin (c i)) (Band c i) K
  self : ∀ i v, Y i v * X i v = 1
  edge : ∀ i, i.val < r → ∀ {v w}, G.Adj v w → Y i v * X i w = 0

/-- All entries of all changes of basis as independent parameters. -/
abbrev Param := Σ i, Band c i × Band c i

def change (z : Param c → K) (i : Fin (r+1)) : Matrix (Band c i) (Band c i) K :=
  Matrix.of fun u v => z ⟨i,u,v⟩

namespace Layers
variable {G K c} (L : Layers G K c) (z : Param c → K)

def col (i : Fin (r+1)) (v : V) : Matrix (Slot c) (Fin (c i)) K :=
  (pick K (cover c i))ᵀ * (change K c z i * L.X i v)

def row (i : Fin (r+1)) (v : V) : Matrix (Fin (c i)) (Slot c) K :=
  (L.Y i v * (change K c z i).adjugate) * pick K (cover c i)

theorem row_col_edge (i : Fin (r+1)) (hi : i.val < r) {v w : V} (h : G.Adj v w) :
    L.row z i v * L.col z i w = 0 := by
  unfold row col
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (pick K _), pick_self (cover_inj c i),
    Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (L.X i w),
    adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, L.edge i hi h, smul_zero]

theorem row_col_far {i j : Fin (r+1)} (hne : i ≠ j) (h : i.val+1 ≠ j.val)
    (h' : j.val+1 ≠ i.val) (v w : V) : L.row z i v * L.col z j w = 0 := by
  unfold row col
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (pick K _), pick_disjoint (far c hne h h'),
    Matrix.mul_zero, Matrix.zero_mul]

theorem row_top {i : Fin (r+1)} (hi : i.val ≠ 0) (v : V) :
    L.row z i v * (pick K (slot c 0))ᵀ = 0 := by
  unfold row
  rw [Matrix.mul_assoc, pick_disjoint (off_top c hi), Matrix.mul_zero]

/-- At any *one* vertex we can arrange complete separation of the
layers. This is a witness for the corresponding determinant test. -/
theorem aligned (v : V) :
    ∃ (z : Param c → K) (a : Fin (r+1) → K), ∀ i, a i ≠ 0 ∧
      L.col z i v = (pick K (slot c i))ᵀ ∧ L.row z i v = a i • pick K (slot c i) := by
  choose M hM hx hy using
    fun i => align (L.X i v) (L.Y i v) (L.self i v)
      (pick K (home c i))ᵀ (pick K (home c i)) (pick_self (home_inj c i))
  let z : Param c → K := fun p => M p.1 p.2.1 p.2.2
  have hm (i) : change K c z i = M i := rfl
  refine ⟨z, fun i => (M i).det, fun i => ⟨hM i, ?_, ?_⟩⟩
  · rw [col, hm, hx, ← transpose_mul, pick_comp]
    rfl
  · rw [row, hm, hy, Matrix.smul_mul, pick_comp]
    rfl

theorem regular_change (i : Fin (r+1)) :
    RegularM fun z => change K c z i :=
  fun u v => regular_var (σ := Param c) (K := K) ⟨i,u,v⟩

theorem regular_col (i : Fin (r+1)) (v : V) :
    RegularM fun z => L.col z i v :=
  (regular_matrix _).mul ((regular_change i).mul (regular_matrix _))

theorem regular_row (i : Fin (r+1)) (v : V) :
    RegularM fun z => L.row z i v :=
  ((regular_matrix _).mul (regular_change i).adj).mul (regular_matrix _)

end Layers
end TruthMines.Results.MycielskiHaemers
