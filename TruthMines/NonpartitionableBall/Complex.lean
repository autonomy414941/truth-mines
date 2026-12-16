module

public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Finite pure complexes and partitions by intervals

We include the empty face. Rank is dimension plus one, including rank
zero for the simplex on no vertices. Constructibility follows Definition
2.2 in Frohmader, *The Charney-Davis conjecture for certain subdivisions
of spheres*. For partitions we use the definition in Duval, Goeckner,
Klivans and Martin, *A non-partitionable Cohen-Macaulay simplicial complex*.
-/

@[expose] public section

namespace TruthMines.NonpartitionableBall

open Finset

variable {V : Type}

/-- An abstract complex, including the empty face. -/
def Complex (K : Set (Finset V)) : Prop :=
  ∅ ∈ K ∧ ∀ s ∈ K, ∀ t ⊆ s, t ∈ K

/-- A maximal face, with no rank condition in its definition. -/
def Facet (K : Set (Finset V)) (f : Finset V) : Prop :=
  f ∈ K ∧ ∀ g ∈ K, f ⊆ g → g = f

/-- Glue two constructible complexes of equal rank along a constructible
intersection of rank one less. -/
inductive Constructible : ℕ → Set (Finset V) → Prop where
  | simplex (s : Finset V) : Constructible s.card {t | t ⊆ s}
  | glue {n : ℕ} {K L : Set (Finset V)} :
      Constructible (n + 1) K → Constructible (n + 1) L →
      Constructible n (K ∩ L) → Constructible (n + 1) (K ∪ L)

/-- Give one lower endpoint per facet. Every face must lie in exactly
one of the resulting intervals, with the original facet as upper endpoint. -/
def Partitionable (K : Set (Finset V)) : Prop :=
  ∃ b : Finset V → Finset V, (∀ f, Facet K f → b f ⊆ f) ∧
    ∀ s ∈ K, ∃! f, Facet K f ∧ b f ⊆ s ∧ s ⊆ f

/-- The ridge incidence conditions on a rank `d + 1` complex. -/
def BoundaryIncidence (d : ℕ) (K : Set (Finset V)) : Prop :=
  (∀ r ∈ K, r.card = d → ∀ f g h, Facet K f → Facet K g → Facet K h →
    r ⊆ f → r ⊆ g → r ⊆ h → f = g ∨ f = h ∨ g = h) ∧
  ∃ r ∈ K, r.card = d ∧ ∃! f, Facet K f ∧ r ⊆ f

end TruthMines.NonpartitionableBall
