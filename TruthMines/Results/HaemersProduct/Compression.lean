module

public import TruthMines.Results.HaemersProduct.Statement
public import TruthMines.Core.Combinatorics.FractionalHaemers.Basic
public import TruthMines.Core.LinearAlgebra.Matrix.SplitPair
public import TruthMines.Core.LinearAlgebra.Matrix.PolynomialFamilies

/-!
For each label of the complete factor take an independent change of
basis on an auxiliary representation of G. All the labels share one
ambient space, and the demands are added.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.HaemersProduct

open TruthMines.Core.LinearAlgebra.PolynomialFamilies TruthMines.Core.LinearAlgebra.SplitPair
open TruthMines.Core.Combinatorics.FractionalHaemers Matrix
open scoped Kronecker

section Family

variable {V A B D N : Type} {K : Type*} [Field K] {G : SimpleGraph V} {m : ℕ}

variable [Fintype B] [DecidableEq B] [DecidableEq A] [Fintype N] [DecidableEq D]
  (R : Rep G K A B) (P : Rep (withClique G m) K D N)

abbrev Vars (m : ℕ) (B : Type) := Fin m × B × B

def basis (z : Vars m B → K) (i : Fin m) : Matrix B B K :=
  Matrix.of fun u v => z (i,u,v)

def cols (z : Vars m B → K) (v : V) : Matrix (B × N) (Fin m × A × D) K :=
  Matrix.of fun a b => (basis z b.1 * R.X v) a.1 b.2.1 * P.X (v,b.1) a.2 b.2.2

def rows (z : Vars m B → K) (v : V) : Matrix (Fin m × A × D) (B × N) K :=
  Matrix.of fun a b => (R.Y v * (basis z a.1).adjugate) a.2.1 b.1 * P.Y (v,a.1) a.2.2 b.2

variable (z : Vars m B → K)

theorem entry (v w : V) (i j : Fin m) (a b : A) (u t : D) :
    (rows R P z v * cols R P z w) (i,a,u) (j,b,t) =
    ((R.Y v * (basis z i).adjugate) * (basis z j * R.X w)) a b *
      (P.Y (v,i) * P.X (w,j)) u t := by
  change (((R.Y v * (basis z i).adjugate) ⊗ₖ P.Y (v,i)) *
    ((basis z j * R.X w) ⊗ₖ P.X (w,j))) (a,u) (b,t) = _
  rw [← mul_kronecker_mul]
  rfl

theorem edges {v w : V} (h : G.Adj v w) : rows R P z v * cols R P z w = 0 := by
  ext ⟨i,a,u⟩ ⟨j,b,t⟩
  rw [entry]
  by_cases e : i = j
  · subst j
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (R.X w), adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, R.edge h, smul_zero, Matrix.zero_apply, zero_mul,
      Matrix.zero_apply]
  · have he : (withClique G m).Adj (v,i) (w,j) := ⟨h, e⟩
    rw [P.edge he, Matrix.zero_apply, mul_zero, Matrix.zero_apply]

theorem test [Fintype A] [Fintype D] (v : V) :
    Regular fun z => (rows R P z v * cols R P z v).det := by
  have hb (i : Fin m) : RegularM fun z : Vars m B → K => basis z i :=
    fun u w => regular_var (σ := Vars m B) (i,u,w)
  have hy : RegularM fun z => rows R P z v :=
    fun a b => (((regular_matrix (R.Y v)).mul (hb a.1).adj) a.2.1 b.1).mul (regular_const _)
  have hx : RegularM fun z => cols R P z v :=
    fun a b => (((hb b.1).mul (regular_matrix (R.X v))) a.1 b.2.1).mul (regular_const _)
  exact (hy.mul hx).det

end Family

section Disjoint

variable {V A B D N : Type} {K : Type*} [Field K] {G : SimpleGraph V} {m : ℕ}
  [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype N]
  [DecidableEq D] [Fintype D]
  (R : Rep G K A B) (P : Rep (withClique G m) K D N)

theorem disjoint_test (e : Fin m × A ↪ B) (v : V) :
    ∃ z, (rows R P z v * cols R P z v).det ≠ 0 := by
  let f (i : Fin m) (a : A) := e (i,a)
  have hf (i) : Function.Injective (f i) :=
    fun _ _ h => (Prod.mk.inj (e.injective h)).2
  choose M hM hx hy using fun i =>
    align (R.X v) (R.Y v) (R.self v) ((1 : Matrix B B K).submatrix (f i) id)ᵀ ((1 : Matrix B B K).submatrix (f i) id) (by rw [identitySubmatrix_mul_transpose, Matrix.submatrix_one _ (hf i)])
  let z : Vars m B → K := fun p => M p.1 p.2.1 p.2.2
  have hm (i) : basis z i = M i := rfl
  have eq : rows R P z v * cols R P z v =
      diagonal (fun s : Fin m × A × D => (M s.1).det) := by
    ext ⟨i,a,u⟩ ⟨j,b,t⟩
    rw [entry, hm, hm, hy, hx,
      selectedTensorEntry (D := fun _ : Fin m => A) (fun s => e (s.1,s.2))
        (fun x y h => by cases x; cases y; simpa using e.injective h)
        (fun i j => P.Y (v,i) * P.X (v,j)) (fun i => P.self _) (fun i => (M i).det)]
    simp [Matrix.diagonal_apply,Prod.mk.injEq,and_assoc]
  refine ⟨z, ?_⟩
  rw [eq, Matrix.det_diagonal]
  exact prod_ne_zero_iff.mpr fun s _ => hM s.1

include R P in
theorem combine [Infinite K] [Fintype V] (h : m * Fintype.card A ≤ Fintype.card B) :
    Nonempty (Rep G K (Fin m × A × D) (B × N)) := by
  obtain ⟨e⟩ : Nonempty (Fin m × A ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod, Fintype.card_fin]; exact h)
  obtain ⟨z, hz⟩ := simultaneous _ (test R P) (disjoint_test R P e)
  exact ⟨normalize (cols R P z) (rows R P z) hz (edges R P z)⟩

end Disjoint

end TruthMines.Results.HaemersProduct
