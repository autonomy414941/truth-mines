module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TruthMines.Core.LinearAlgebra.Matrix.SplitPair
public import TruthMines.Core.LinearAlgebra.Matrix.PolynomialFamilies

/-! Auxiliary blocks, their representations and independent changes of basis.
At the bottom layer no auxiliary edge constraint is needed. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open TruthMines.Core.LinearAlgebra.SplitPair TruthMines.Core.LinearAlgebra.PolynomialFamilies Matrix

section Blocks

variable {r : ℕ} (c : Fin (r+1) → ℕ)

abbrev Slot := Σ i, Fin (c i)
abbrev Band (i : Fin (r+1)) :=
  {s : Slot c // s.1 = i ∨ s.1.val = i.val + 1}

def slot (i : Fin (r+1)) (a : Fin (c i)) : Slot c := ⟨i, a⟩
def cover (i : Fin (r+1)) (u : Band c i) : Slot c := u.val
def home (i : Fin (r+1)) (a : Fin (c i)) : Band c i := ⟨slot c i a, .inl rfl⟩

theorem slot_inj (i) : Function.Injective (slot c i) :=
  fun _ _ e => eq_of_heq (Sigma.mk.inj e).2

theorem home_inj (i) : Function.Injective (home c i) :=
  fun _ _ e => slot_inj c i (congrArg Subtype.val e)

theorem cover_inj (i) : Function.Injective (cover c i) := fun _ _ e => Subtype.ext e

theorem far {i j : Fin (r+1)} (hne : i ≠ j) (h : i.val + 1 ≠ j.val)
    (h' : j.val + 1 ≠ i.val) (u : Band c i) (v : Band c j) :
    cover c i u ≠ cover c j v := by
  intro e
  have he : u.val.1 = v.val.1 := congrArg Sigma.fst e
  have hu := u.property
  have hv := v.property
  omega

theorem off_top {i : Fin (r+1)} (hi : i.val ≠ 0) (u : Band c i) (a : Fin (c 0)) :
    cover c i u ≠ slot c 0 a := by
  intro e
  have he : u.val.1 = 0 := congrArg Sigma.fst e
  have h0 : u.val.1.val = 0 := congrArg Fin.val he
  have hu := u.property
  omega

theorem card_slot : Fintype.card (Slot c) = ∑ i, c i := by
  simp [Slot, Fintype.card_sigma]

theorem card_band (i j : Fin (r+1)) (he : j.val = i.val + 1) :
    Fintype.card (Band c i) = c i + c j := by
  unfold Band
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  have term (k : Fin (r+1)) :
      (∑ _ : Fin (c k), if k = i ∨ k.val = i.val+1 then 1 else 0 : ℕ) =
        (if k = i then c k else 0) + (if k = j then c k else 0) := by
    have h : k.val = i.val+1 ↔ k = j := by omega
    by_cases hki : k = i
    · subst k
      simp [show i ≠ j by omega]
    · by_cases hkj : k = j
      · subst k
        simp [he, hki]
      · simp [h, hki, hkj]
  simp_rw [term]
  rw [sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']

end Blocks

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
  ((1 : Matrix (Slot c) (Slot c) K).submatrix (cover c i) id)ᵀ * (change K c z i * L.X i v)

def row (i : Fin (r+1)) (v : V) : Matrix (Fin (c i)) (Slot c) K :=
  (L.Y i v * (change K c z i).adjugate) * ((1 : Matrix (Slot c) (Slot c) K).submatrix (cover c i) id)

theorem row_col_edge (i : Fin (r+1)) (hi : i.val < r) {v w : V} (h : G.Adj v w) :
    L.row z i v * L.col z i w = 0 := by
  unfold row col
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ ((1 : Matrix (Slot c) (Slot c) K).submatrix (cover c i) id), identitySubmatrix_mul_transpose, Matrix.submatrix_one _ (cover_inj c i),
    Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (L.X i w),
    adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, L.edge i hi h, smul_zero]

theorem row_col_far {i j : Fin (r+1)} (hne : i ≠ j) (h : i.val+1 ≠ j.val)
    (h' : j.val+1 ≠ i.val) (v w : V) : L.row z i v * L.col z j w = 0 := by
  unfold row col
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ ((1 : Matrix (Slot c) (Slot c) K).submatrix (cover c i) id), identitySubmatrix_disjoint (far c hne h h'),
    Matrix.mul_zero, Matrix.zero_mul]

theorem row_top {i : Fin (r+1)} (hi : i.val ≠ 0) (v : V) :
    L.row z i v * ((1 : Matrix (Slot c) (Slot c) K).submatrix (slot c 0) id)ᵀ = 0 := by
  unfold row
  rw [Matrix.mul_assoc, identitySubmatrix_disjoint (off_top c hi), Matrix.mul_zero]

/-- At any *one* vertex we can arrange complete separation of the
layers. This is a witness for the corresponding determinant test. -/
theorem aligned (v : V) :
    ∃ (z : Param c → K) (a : Fin (r+1) → K), ∀ i, a i ≠ 0 ∧
      L.col z i v = ((1 : Matrix (Slot c) (Slot c) K).submatrix (slot c i) id)ᵀ ∧ L.row z i v = a i • ((1 : Matrix (Slot c) (Slot c) K).submatrix (slot c i) id) := by
  choose M hM hx hy using
    fun i => align (L.X i v) (L.Y i v) (L.self i v)
      ((1 : Matrix (Band c i) (Band c i) K).submatrix (home c i) id)ᵀ ((1 : Matrix (Band c i) (Band c i) K).submatrix (home c i) id) (by rw [identitySubmatrix_mul_transpose, Matrix.submatrix_one _ (home_inj c i)])
  let z : Param c → K := fun p => M p.1 p.2.1 p.2.2
  have hm (i) : change K c z i = M i := rfl
  refine ⟨z, fun i => (M i).det, fun i => ⟨hM i, ?_, ?_⟩⟩
  · rw [col, hm, hx, ← transpose_mul, identitySubmatrix_comp]
    rfl
  · rw [row, hm, hy, Matrix.smul_mul, identitySubmatrix_comp]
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
