module

public import TruthMines.MycielskiHaemers.Blocks
public import TruthMines.MycielskiHaemers.Generic

/-!
For each label of the complete factor take an independent change of
basis on an auxiliary representation of G. All the labels share one
ambient space, and the demands are added.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.HaemersProduct

open MycielskiHaemers Matrix
open scoped Kronecker

variable {V A B D N : Type} {K : Type*} [Field K] {G : SimpleGraph V} {m : ℕ}

/-- The categorical product with the complete graph on m labels. -/
def withClique (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V × Fin m) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2 ≠ y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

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

end TruthMines.HaemersProduct
