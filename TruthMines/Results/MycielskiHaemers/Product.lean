module

public import TruthMines.Core.Combinatorics.GraphConstructions
public import TruthMines.Core.Combinatorics.FractionalHaemers.Basic
public import TruthMines.Results.MycielskiHaemers.Layers

/-!
Tensor each layer of the Mycielskian with its auxiliary representation.
The resulting rectangular factors give zero on edges of the original
graph. The top block also contains a common unused copy of the apex.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open TruthMines.Core.Combinatorics.FractionalHaemers TruthMines.Core.Combinatorics TruthMines.Core.LinearAlgebra.SplitPair Matrix
open scoped Kronecker
namespace Layers

variable {V A B : Type} [Fintype B] [DecidableEq A] {G : SimpleGraph V}
  {K : Type*} [Field K] {r : ℕ} {c : Fin (r+1) → ℕ}
  (L : Layers G K c) (P : Rep (mycielski G r) K A B) (z : Param c → K)

def columns (v : V) : Matrix (Slot c × B) (Slot c × A) K :=
  Matrix.of fun s t => L.col z t.1.1 v s.1 t.1.2 * P.X (some (t.1.1, v)) s.2 t.2

def rows (v : V) : Matrix (Slot c × A) (Slot c × B) K :=
  Matrix.of fun s t => L.row z s.1.1 v s.1.2 t.1 * P.Y (some (s.1.1, v)) s.2 t.2

theorem entry (v w : V) (i j : Fin (r+1)) (a : Fin (c i)) (b : Fin (c j)) (u t : A) :
    (L.rows P z v * L.columns P z w) (slot c i a, u) (slot c j b, t) =
      (L.row z i v * L.col z j w) a b * (P.Y (some (i,v)) * P.X (some (j,w))) u t := by
  change ((L.row z i v ⊗ₖ P.Y (some (i,v))) * (L.col z j w ⊗ₖ P.X (some (j,w))))
    (a, u) (b, t) = _
  rw [← mul_kronecker_mul]
  rfl

theorem zero_on_edges {v w : V} (h : G.Adj v w) :
    L.rows P z v * L.columns P z w = 0 := by
  ext ⟨⟨i,a⟩,u⟩ ⟨⟨j,b⟩,t⟩
  rw [show (⟨i, a⟩ : Slot c) = slot c i a from rfl,
    show (⟨j, b⟩ : Slot c) = slot c j b from rfl, entry]
  by_cases e : (mycielski G r).Adj (some (i,v)) (some (j,w))
  · rw [P.edge e, Matrix.zero_apply, mul_zero, Matrix.zero_apply]
  have hn : ¬ (i.val+1 = j.val ∨ j.val+1 = i.val ∨ i.val = r ∧ j.val = r) :=
    fun p => e ⟨h, p⟩
  by_cases he : i = j
  · subst j
    rw [row_col_edge _ _ _ (by omega) h, Matrix.zero_apply, zero_mul, Matrix.zero_apply]
  · rw [row_col_far _ _ he (by omega) (by omega), Matrix.zero_apply, zero_mul,
      Matrix.zero_apply]

variable (c) in
def apexX : Matrix (Slot c × B) (Fin (c 0) × A) K :=
  ((1 : Matrix (Slot c) (Slot c) K).submatrix (slot c 0) id)ᵀ ⊗ₖ P.X none

variable (c) in
def apexY : Matrix (Fin (c 0) × A) (Slot c × B) K :=
  ((1 : Matrix (Slot c) (Slot c) K).submatrix (slot c 0) id) ⊗ₖ P.Y none

theorem apex_self (c : Fin (r+1) → ℕ) : apexY c P * apexX c P = 1 := by
  rw [apexY, apexX, ← mul_kronecker_mul, identitySubmatrix_mul_transpose, Matrix.submatrix_one _ (slot_inj c 0), P.self, one_kronecker_one]

theorem unused (v : V) : L.rows P z v * apexX c P = 0 := by
  ext ⟨⟨i,a⟩,u⟩ ⟨b,t⟩
  change ((L.row z i v ⊗ₖ P.Y (some (i,v))) * (((1 : Matrix (Slot c) (Slot c) K).submatrix (slot c 0) id)ᵀ ⊗ₖ P.X none))
    (a,u) (b,t) = 0
  rw [← mul_kronecker_mul]
  by_cases hi : i.val = 0
  · have e : (mycielski G r).Adj (some (i,v)) none := hi
    rw [P.edge e, kronecker_zero, Matrix.zero_apply]
  · rw [row_top _ _ hi, zero_kronecker, Matrix.zero_apply]

end Layers
end TruthMines.Results.MycielskiHaemers
