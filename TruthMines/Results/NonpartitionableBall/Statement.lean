module

public import TruthMines.Core.Combinatorics.SimplicialComplex

/-!
# Statement: A nonpartitionable constructible complex satisfying the ball criterion

Specification for `exists_nonpartitionable`, answering Duval, Goeckner,
Klivans and Martin, Question 4.1.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableBall

export TruthMines.Core.Combinatorics
  (Complex Facet Constructible Partitionable BoundaryIncidence)

namespace Constructible

export TruthMines.Core.Combinatorics.Constructible (simplex glue)

end Constructible

/-- A finite pure constructible complex in which every ridge has
degree at most two and some ridge has degree one, with no partition
of its face poset into intervals topped by facets. -/
def Claim.exists_nonpartitionable : Prop :=
  ∃ (V : Type) (_ : Fintype V) (K : Set (Finset V)) (d : ℕ),
    Complex K ∧ (∀ f, Facet K f → f.card = d + 1) ∧ Constructible (d + 1) K ∧
    BoundaryIncidence d K ∧ ¬Partitionable K

end TruthMines.Results.NonpartitionableBall
