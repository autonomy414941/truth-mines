module

public import TruthMines.Results.MycielskiHaemers.Basic

/-! Operations on rectangular factorizations. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open Matrix
open scoped Kronecker

variable {V A B C D : Type} {G : SimpleGraph V} {K L : Type*} [Field K] [Field L]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq C]

def Rep.relabel (R : Rep G K A B) (e : C ≃ A) (f : D ≃ B) : Rep G K C D where
  X v := (R.X v).submatrix f e
  Y v := (R.Y v).submatrix e f
  self v := by rw [submatrix_mul_equiv, R.self, submatrix_one e e.injective]
  edge h := by rw [submatrix_mul_equiv, R.edge h]; rfl

def Rep.copies (R : Rep G K A B) (E : Type) [Fintype E] [DecidableEq E] :
    Rep G K (A × E) (B × E) where
  X v := R.X v ⊗ₖ (1 : Matrix E E K)
  Y v := R.Y v ⊗ₖ (1 : Matrix E E K)
  self v := by rw [← mul_kronecker_mul, R.self, Matrix.mul_one, one_kronecker_one]
  edge h := by rw [← mul_kronecker_mul, R.edge h, zero_kronecker]

def Rep.map (R : Rep G K A B) (f : K →+* L) : Rep G L A B where
  X v := (R.X v).map f
  Y v := (R.Y v).map f
  self v := by rw [← Matrix.map_mul, R.self]; simp
  edge h := by rw [← Matrix.map_mul, R.edge h]; simp

/-- Nonsingularity on the diagonal suffices since the rows at each
vertex can be normalized independently. -/
def normalize (X : V → Matrix B A K) (Y : V → Matrix A B K)
    (diag : ∀ v, (Y v * X v).det ≠ 0)
    (edge : ∀ {v w}, G.Adj v w → Y v * X w = 0) : Rep G K A B where
  X := X
  Y v := (Y v * X v)⁻¹ * Y v
  self v := by rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (diag v))]
  edge h := by rw [Matrix.mul_assoc, edge h, Matrix.mul_zero]

/-- Delete a common summand annihilated by every decoder. -/
def Rep.trim [DecidableEq B] (R : Rep G K A B)
    (Z : Matrix B C K) (P : Matrix C B K) (inv : P * Z = 1)
    (unused : ∀ v, R.Y v * Z = 0) :
    Rep G K A (Fin (Fintype.card B - Fintype.card C)) := by
  obtain ⟨U, h⟩ := Classical.indefiniteDescription _ (complete_pair Z P inv)
  obtain ⟨W, _, _, _, split⟩ := Classical.indefiniteDescription _ h
  have cut (v : V) : R.Y v * U * W = R.Y v := by
    have e := congrArg (R.Y v * ·) split
    rwa [Matrix.mul_add, ← Matrix.mul_assoc, unused, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc, Matrix.mul_one] at e
  exact {
    X := fun v => W * R.X v
    Y := fun v => R.Y v * U
    self := fun v => by rw [← Matrix.mul_assoc, cut, R.self]
    edge := fun h => by rw [← Matrix.mul_assoc, cut, R.edge h] }

end TruthMines.Results.MycielskiHaemers
