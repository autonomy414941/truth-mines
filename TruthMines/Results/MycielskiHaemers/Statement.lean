module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Statements for the fractional Haemers bound of a generalized Mycielskian

Declares `mycielski`, `Rep`, `costs`, `bound`, and the headline theorem
`Claim.csonka`, proving Csonka's conjecture (arXiv:2507.09811, p. 6).
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.MycielskiHaemers

section

variable {V : Type} (G : SimpleGraph V)

def mycielski (r : ℕ) : SimpleGraph (Option (Fin (r + 1) × V)) where
  Adj
    | none, none => False
    | none, some (i, _) | some (i, _), none => i.val = 0
    | some (i, v), some (j, w) => G.Adj v w ∧
        (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = r ∧ j.val = r))
  symm.symm a b := by
    rcases a with _ | ⟨i, v⟩ <;> rcases b with _ | ⟨j, w⟩ <;> try exact id
    rintro ⟨e, h⟩
    exact ⟨e.symm, by omega⟩
  loopless.irrefl a := by
    rcases a with _ | ⟨i, v⟩
    · exact id
    · exact fun h => G.loopless.irrefl _ h.1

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

/-- Csonka's conjecture for every nonempty finite graph, every field,
and every positive number of layers. Here the number of layers is r+1. -/
def Claim.csonka.{u_1} : Prop :=
  ∀ {V : Type} [Nonempty V] [Fintype V] (G : SimpleGraph V) (K : Type u_1) [Field K] (r : ℕ),
    bound (mycielski G r) K =
      bound G K + 1 / ∑ i ∈ range (r + 1), (bound G K - 1) ^ i

end TruthMines.Results.MycielskiHaemers
