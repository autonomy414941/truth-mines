module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Order.Interval.Set.Basic

/-!
# Statements for Unbounded Separation from Full Sandglasses in Finite Lattices

Declares the Ahlswede–Simonyi recovering-pair predicate (`Recovers`), the full
sandglass size (`sand`), and the unbounded separation theorem (`Claim.unbounded_gap`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Order.LatticeSandglassSeparation

open scoped Classical

/-- The two recovery conditions for lattices in Ahlswede and Simonyi. -/
def Recovers {L : Type*} [Lattice L] (A B : Finset L) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B,
    (a ⊔ b = a' ⊔ b' → a = a') ∧ (a ⊓ b = a' ⊓ b' → b = b')

/-- Size of the full sandglass with center c. -/
def sand {L : Type*} [Lattice L] [Fintype L] (c : L) : ℕ :=
  Fintype.card (Set.Iic c) * Fintype.card (Set.Ici c)

/-- Recovering pairs can exceed the largest full sandglass by an arbitrarily large
factor on finite lattices. -/
def Claim.unbounded_gap : Prop :=
  ∀ (k : ℕ),
    ∃ (L : Type) (_ : Lattice L) (_ : Fintype L) (_ : Nonempty L) (A B : Finset L),
      A.Nonempty ∧ B.Nonempty ∧ Recovers A B ∧ ∀ c : L, k * sand c < A.card * B.card

end TruthMines.Order.LatticeSandglassSeparation

end
