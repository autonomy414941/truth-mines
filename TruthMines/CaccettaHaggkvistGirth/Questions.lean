import TruthMines.Frontier
import TruthMines.CaccettaHaggkvistGirth.HarmonicFeedbackArcBound
import TruthMines.CaccettaHaggkvistGirth.DirectedTriangleThreshold

/-!
# Named Questions and Frontier for Feedback Arc Sets and Directed Triangle Thresholds

For a finite `3`-free digraph `D` (no digons and no directed triangles), let `β(D)` denote the
minimum cardinality of a feedback arc set `X` making `D \ X` acyclic, and let `γ(D)` denote the
number of unordered non-adjacent vertex pairs `D.nonedgeCount`.

Chudnovsky, Seymour, and Sullivan (*Combinatorica* 28 (2008), 147–163) proved `β(D) ≤ γ(D)` and
conjectured `β(D) ≤ (1 / 2) γ(D)` (which directly implies the Caccetta–Häggkvist `1 / 3`
directed-triangle threshold). Chen, Karson, Liu, and Shen (*Electronic Journal of Linear Algebra*
28/29 (2015), 117–123) lowered the constant to `0.8616 γ(D)`, and a recent two-bin threshold
partition (`doi:10.5281/zenodo.24853002`) established `β(D) ≤ (1037 / 1250) γ(D) = 0.8296 γ(D)`.

This module registers our formally verified bound `β(D) ≤ (2063 / 2500) γ(D) = 0.8252 γ(D)` (with
strict inequality whenever `γ(D) > 0`), together with the open Chudnovsky–Seymour–Sullivan and
Caccetta–Häggkvist conjectures for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.CaccettaHaggkvistGirth

/-! ## Settled questions -/

/-- **Harmonic Feedback Arc Bound for `3`-Free Digraphs (`β(D) ≤ (2063 / 2500) γ(D)`)**:
Every finite `3`-free digraph `D` admits a finite arc set `X` making `D \ X` acyclic with
`2500 |X| ≤ 2063 γ(D)` (`0.8252 γ(D)`), and `2500 |X| < 2063 γ(D)` whenever `γ(D) > 0`. -/
@[open_question, search_keys "Chudnovsky Seymour Sullivan" "feedback arc set" "2063/2500" "nonedges 3-free digraph" "Chen Karson Liu Shen"]
def HarmonicFeedbackArcNonedgeBound : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    D.IsThreeFree →
    (∃ X : Finset (V × V),
      (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧
      2500 * X.card ≤ 2063 * D.nonedgeCount) ∧
    (0 < D.nonedgeCount →
      ∃ X : Finset (V × V),
        (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧
        2500 * X.card < 2063 * D.nonedgeCount)

/-- Proof of `HarmonicFeedbackArcNonedgeBound` from
`Digraph.exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_le_twoThousandSixtyThree_mul_nonedgeCount`
and its strict counterpart. -/
theorem harmonicFeedbackArcNonedgeBound_proved :
    HarmonicFeedbackArcNonedgeBound := by
  intro V _ _ D _ h3f
  exact
    ⟨D.exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_le_twoThousandSixtyThree_mul_nonedgeCount h3f,
     D.exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_lt_twoThousandSixtyThree_mul_nonedgeCount h3f⟩

/-- **Minimum Out-Degree Nonedge Bound for `3`-Free Digraphs (`1250 δ (δ + 1) ≤ 2063 γ(D)`)**:
Every nonempty finite `3`-free digraph `D` with minimum out-degree at least `δ` satisfies
`2500 δ (δ + 1) ≤ 2063 · orderedNonedges(D)`. -/
@[open_question, search_keys "minimum out-degree nonedges" "3-free oriented graph" "2500/2063" "orderedNonedges" "Caccetta Haggkvist"]
def HarmonicMinOutDegreeNonedgeBound : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {δ : ℕ},
    D.IsThreeFree → D.HasMinOutDegree δ →
    2500 * (δ * (δ + 1)) ≤ 2063 * D.orderedNonedges

/-- Proof of `HarmonicMinOutDegreeNonedgeBound`. -/
theorem harmonicMinOutDegreeNonedgeBound_proved :
    HarmonicMinOutDegreeNonedgeBound := by
  intro V _ _ _ D _ _ h3f hmin
  exact
    D.twoThousandFiveHundred_mul_minOutDegree_mul_succ_le_twoThousandSixtyThree_mul_orderedNonedges h3f hmin

/-! ## Open next questions in the vein -/

/-- **Chudnovsky–Seymour–Sullivan Feedback Arc Conjecture (2008)**:
Does every finite `3`-free digraph `D` admit a feedback arc set `X` of size at most
`(1 / 2) γ(D)` (`2 |X| ≤ γ(D)`)? -/
@[open_question, search_keys "Chudnovsky Seymour Sullivan conjecture" "beta <= gamma / 2" "feedback arc set missing edges" "triangle-free oriented graph"]
def ChudnovskySeymourSullivanHalfNonedgeConjecture : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    D.IsThreeFree →
    ∃ X : Finset (V × V),
      (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧
      2 * X.card ≤ D.nonedgeCount

/-- **Caccetta–Häggkvist Directed-Triangle Conjecture (1978)**:
Does every nonempty finite `3`-free digraph `D` have a vertex of out-degree strictly less than
`|V(D)| / 3`? -/
@[open_question, search_keys "Caccetta Haggkvist conjecture" "directed triangle out-degree n/3" "directed girth 3" "3-free digraph minimum out-degree"]
def CaccettaHaggkvistDirectedTriangleConjecture : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj],
    D.IsThreeFree →
    ∃ u : V, 3 * D.outDegree u < Fintype.card V

end TruthMines.CaccettaHaggkvistGirth
