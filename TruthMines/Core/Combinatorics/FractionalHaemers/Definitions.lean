module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-! Exact split representations and the complementary fractional Haemers parameter. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Core.Combinatorics.FractionalHaemers

section

variable {V : Type} (G : SimpleGraph V)

variable (K : Type*) [Field K]

/-- A representation with demand indexed by A and ambient coordinates B. -/
structure Rep (A B : Type) [DecidableEq A] [Fintype B] where
  X : V → Matrix B A K
  Y : V → Matrix A B K
  self : ∀ v, Y v * X v = 1
  edge : ∀ {v w}, G.Adj v w → Y v * X w = 0

def costs : Set ℝ :=
  {z | ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A),
    0 < Fintype.card A ∧ Nonempty (Rep G K A B) ∧ z = (Fintype.card B : ℝ) / Fintype.card A}

/-- The complementary fractional Haemers bound, over the given field. -/
def bound : ℝ := sInf (costs G K)

end

end TruthMines.Core.Combinatorics.FractionalHaemers
