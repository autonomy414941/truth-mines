module

public import TruthMines.Results.CaccettaHaggkvistGirth.Statement

/-!
# Open Questions for Feedback Arc Sets and Directed Triangle Thresholds

The settled `2063 / 2500` bounds live in `Statement.lean` and `Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth

/-- **Chudnovsky–Seymour–Sullivan Feedback Arc Conjecture (2008)**:
Does every finite `3`-free digraph `D` admit a feedback arc set `X` of size at most
`(1 / 2) γ(D)` (`2 |X| ≤ γ(D)`)? -/
def ChudnovskySeymourSullivanHalfNonedgeConjecture : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    D.Is3Free →
    ∃ X : Finset (V × V),
      (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧
      2 * X.card ≤ D.nonedgeCount

/-- **Caccetta–Häggkvist Directed-Triangle Conjecture (1978)**:
Does every nonempty finite `3`-free digraph `D` have a vertex of out-degree strictly less than
`|V(D)| / 3`? -/
def CaccettaHaggkvistDirectedTriangleConjecture : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj],
    D.Is3Free →
    ∃ u : V, 3 * D.outDegree u < Fintype.card V

end TruthMines.Results.CaccettaHaggkvistGirth
