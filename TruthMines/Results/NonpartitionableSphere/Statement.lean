module

public import TruthMines.Core.Combinatorics.SimplicialComplex

/-!
# Statement: Nonpartitionable simplicial spheres

Specification for `exists_sphere_obstruction`.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableSphere

open Core.Combinatorics

def SingleRidge {V : Type} (K : Set (Finset V)) (d : ℕ) (s : Finset V) :=
  s ∈ K ∧ s.card = d ∧ ∃! f, Facet K f ∧ s ⊆ f

def boundary {V : Type} (K : Set (Finset V)) (d : ℕ) :=
  {u | ∃ s, SingleRidge K d s ∧ u ⊆ s}

/-- B has the constructible ball certificate. Its boundary is pure
of positive rank r and has an arbitrarily large partition deficit. -/
def Claim.exists_sphere_obstruction : Prop :=
  ∀ k : ℕ,
    ∃ (W : Type) (_ : Fintype W) (B : Set (Finset W)) (r : ℕ),
      0 < r ∧ Complex B ∧ Constructible (r + 1) B ∧
      (∀ f, Facet B f → f.card = r + 1) ∧ BoundaryIncidence r B ∧
      Complex (boundary B r) ∧ (∀ f, Facet (boundary B r) f → f.card = r) ∧
      ¬Partitionable (boundary B r) ∧ (∃ P, Partitions (boundary B r) P) ∧
      ∀ P, Partitions (boundary B r) P → ∃ p ∈ P, p.2.card + k < r

end TruthMines.Results.NonpartitionableSphere
