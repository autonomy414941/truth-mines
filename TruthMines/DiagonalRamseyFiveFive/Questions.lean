import TruthMines.Frontier
import TruthMines.DiagonalRamseyFiveFive.FoundationsAndSmallExactValues
import TruthMines.DiagonalRamseyFiveFive.ExooFortyTwoLowerBoundAndExtensionBarrier
import TruthMines.DiagonalRamseyFiveFive.CirculantAndPaleyBarriers
import TruthMines.DiagonalRamseyFiveFive.McKayRadziszowskiAndAngeltveitExcess

/-!
# Named Questions and Frontier for Diagonal Ramsey Number $R(5, 5)$

This module registers the pure-kernel lower bounds, extension and symmetry obstructions, and
neighborhood-excess upper-bound reductions for **Diagonal Ramsey Number $R(5, 5)$**
(`ramsey-diagonal-r55`, open interval $R(5, 5) \in \{43, 44, 45, 46\}$):

## Settled bounds, obstructions, and structural reductions

* `ExooFortyTwoLowerBoundAndExtensionBarrier`:
  Exoo's $42$-vertex graph (`exooFortyTwoGraph`) is $(5, 5)$-Ramsey-free, certifying
  $43 \le R(5, 5)$, and no $(5, 5)$-Ramsey-free simple graph on $n \ge 43$ vertices can contain
  `exooFortyTwoGraph` as an induced subgraph (refuting all $2^{42}$ one-vertex extensions).
* `DiagonalRamseyFiveFiveCirculantSharpCeilingBarrier`:
  The $41$-vertex quadratic-residue Paley graph $P(41)$ fails to be $(5, 5)$-Ramsey-free, whereas
  $C_{41}(\{1, 2, 3, 5, 8, 12, 13, 16, 17, 19\})$ is $(5, 5)$-Ramsey-free, and exhaustive height-$21$
  certificates refute every circulant graph on $N = 42$ and every circulant graph on $N = 43$.
* `McKayRadziszowskiAndAngeltveitExcessBarrier`:
  The unconditional neighborhood excess identity
  $\sum_v (2 e(F_v^-) - 2 e(F_v^+) - d(v)(n - 2 d(v))) = 0$, the McKay–Radziszowski $N = 49$
  extremal pinning $(d(v), e(F_v^+), e(F_v^-)) = (24, 132, 144)$, and Angeltveit–McKay Equation (5.3)
  together with the adjacent-excess-pair existence theorem on $N = 46$.

## Open frontier questions

* `DiagonalRamseyFiveFiveEqualsFortyThreeConjecture`:
  McKay and Radziszowski's conjecture $R(5, 5) = 43$.
* `DiagonalRamseyFiveFiveAtMostFortyFiveQuestion`:
  Improving Angeltveit and McKay's $2026$ upper bound $R(5, 5) \le 46$ to $R(5, 5) \le 45$.
* `DiagonalRamseyFiveFiveExceedsFortyThreeQuestion`:
  Existence of a $43$-vertex $(5, 5)$-Ramsey-free simple graph ($R(5, 5) \ge 44$), which must be
  non-circulant and avoid `exooFortyTwoGraph` as an induced subgraph.
-/

set_option autoImplicit false

namespace TruthMines.DiagonalRamseyFiveFive

/-! ## Settled bounds, obstructions, and structural reductions -/

/-- **Exoo's $42$-Vertex Lower Bound ($43 \le R(5, 5)$) and Induced Non-Extendability Barrier**:
`exooFortyTwoGraph` is $(5, 5)$-Ramsey-free, establishing $43 \le R(5, 5)$, while no
$(5, 5)$-Ramsey-free simple graph on $n \ge 43$ vertices contains `exooFortyTwoGraph` as an induced
subgraph. -/
@[open_question, search_keys "Ramsey number R(5, 5)" "Exoo 1989" "42-vertex Ramsey graph" "one-vertex extension barrier"]
def ExooFortyTwoLowerBoundAndExtensionBarrier : Prop :=
  IsRamseyFree exooFortyTwoGraph 5 5 ∧
    43 ≤ ramseyNumber 5 5 ∧
    ∀ (n : ℕ), 43 ≤ n →
      ∀ (G : SymGraph n) (emb : Fin 42 ↪ Fin n),
        G.induce emb = exooFortyTwoGraph → ¬ IsRamseyFree G 5 5

theorem exooFortyTwoLowerBoundAndExtensionBarrier_proved :
    ExooFortyTwoLowerBoundAndExtensionBarrier :=
  ⟨isRamseyFree_exooFortyTwoGraph,
   fortyThree_le_ramseyNumber_five_five,
   fun _ hn G emb hInd => no_ramseyFree_contains_exooFortyTwoGraph hn G emb hInd⟩

/-- **Sharp Circulant Ceiling at $N = 41$ and Complete $N \in \{42, 43\}$ Circulant Impossibility**:
$P(41)$ contains both $5$-cliques and $5$-independent sets, $C_{41}(\{1, 2, 3, 5, 8, 12, 13, 16, 17, 19\})$
is $(5, 5)$-Ramsey-free, and no circulant graph on $42$ or $43$ vertices is $(5, 5)$-Ramsey-free. -/
@[open_question, search_keys "Ramsey number R(5, 5)" "circulant Ramsey graph" "Paley graph P(41)" "cyclic coloring"]
def DiagonalRamseyFiveFiveCirculantSharpCeilingBarrier : Prop :=
  HasClique paleyFortyOneGraph 5 ∧
    HasIndep paleyFortyOneGraph 5 ∧
    IsRamseyFree (circulantGraph 41 circulantFortyOneChords) 5 5 ∧
    (∀ chords : List ℕ, ¬ IsRamseyFree (circulantGraph 42 chords) 5 5) ∧
    (∀ chords : List ℕ, ¬ IsRamseyFree (circulantGraph 43 chords) 5 5)

theorem diagonalRamseyFiveFiveCirculantSharpCeilingBarrier_proved :
    DiagonalRamseyFiveFiveCirculantSharpCeilingBarrier :=
  ⟨paleyFortyOne_has_five_clique_and_not_ramseyFree.1,
   paleyFortyOne_has_five_clique_and_not_ramseyFree.2.1,
   isRamseyFree_circulantFortyOne,
   no_ramseyFree_circulantGraph_fortyTwo,
   no_ramseyFree_circulantGraph_fortyThree⟩

/-- **McKay–Radziszowski Excess Identity, $N = 49$ Extremal Pinning, and Angeltveit–McKay $N = 46$
Excess-Partition Theorem**:
Unconditional neighborhood excess identity across all finite simple graphs, unique $(24, 132, 144)$
pinning at $N = 49$, and Angeltveit–McKay Equation (5.3) forcing an adjacent excess pair at $N = 46$. -/
@[open_question, search_keys "Ramsey number R(5, 5)" "Angeltveit McKay" "McKay Radziszowski" "subgraph excess identity"]
def McKayRadziszowskiAndAngeltveitExcessBarrier : Prop :=
  (∀ (n : ℕ) (F : SymGraph n),
    ∑ v : Fin n,
      (2 * (nonNeighborEdges F v : ℤ) -
       2 * (neighborEdges F v : ℤ) -
       ((F.neighbors v).card : ℤ) * ((n : ℤ) - 2 * ((F.neighbors v).card : ℤ))) = 0) ∧
  (RamseyHolds 4 5 25 →
    (∀ H : SymGraph 24, IsRamseyFree H 4 5 → H.edgeCount ≤ 132) →
    ∀ (F : SymGraph 49), IsRamseyFree F 5 5 →
      ∀ v : Fin 49,
        (F.neighbors v).card = 24 ∧ neighborEdges F v = 132 ∧ nonNeighborEdges F v = 144) ∧
  (RamseyHolds 4 5 25 →
    ∀ (F : SymGraph 46), IsRamseyFree F 5 5 →
      SatisfiesAngeltveitMcKayLocalCaps F →
      SatisfiesAngeltveitMcKayLocalCaps F.compl →
      46 + ((degreeTwentyOneVertices F).card - (excessTierHeavy F.compl).card) +
        ((degreeTwentyOneVertices F.compl).card - (excessTierHeavy F).card) ≤
        excessWeightAlpha F + excessWeightAlpha F.compl ∧
      ((∃ u ∈ excessVertices F, ∃ v ∈ excessVertices F, u ≠ v ∧ F.adj u v = true) ∨
       (∃ u ∈ excessVertices F.compl, ∃ v ∈ excessVertices F.compl,
          u ≠ v ∧ F.compl.adj u v = true)))

theorem mcKayRadziszowskiAndAngeltveitExcessBarrier_proved :
    McKayRadziszowskiAndAngeltveitExcessBarrier := by
  refine ⟨fun _ F => twice_neighborhood_excess_sum_eq_zero F, ?_, ?_⟩
  · intro hFF hCap F hFree v
    obtain ⟨hD, _, hPos, hNeg, _⟩ :=
      mckay_radziszowski_fortyNine_extremal_pinning hFF hCap hFree v
    exact ⟨hD, hPos, hNeg⟩
  · intro hFF F hFree hPos hNeg
    exact ⟨angeltveit_mckay_alpha_add_beta_bound hFF hFree hPos hNeg,
           exists_adjacent_excess_pair_fortySix hFF hFree hPos hNeg⟩

/-! ## Open frontier questions -/

/-- **McKay–Radziszowski Conjecture ($R(5, 5) = 43$)**:
Does every $43$-vertex simple graph contain either a $5$-clique or a $5$-independent set (so that,
combined with `fortyThree_le_ramseyNumber_five_five`, $R(5, 5) = 43$)? -/
@[open_question, search_keys "Ramsey number R(5, 5)" "R(5,5) = 43" "McKay Radziszowski conjecture"]
def DiagonalRamseyFiveFiveEqualsFortyThreeConjecture : Prop :=
  ramseyNumber 5 5 = 43

/-- **Next Upper-Bound Frontier ($R(5, 5) \le 45$)**:
Can Angeltveit and McKay's $2026$ bound $R(5, 5) \le 46$ (`arXiv:2409.15709v2`) be tightened to
$R(5, 5) \le 45$? -/
@[open_question, search_keys "Ramsey number R(5, 5)" "R(5,5) <= 45" "Angeltveit McKay"]
def DiagonalRamseyFiveFiveAtMostFortyFiveQuestion : Prop :=
  ramseyNumber 5 5 ≤ 45

/-- **Forty-Three-Vertex Lower-Bound Witness Question ($R(5, 5) \ge 44$)**:
Does there exist a $(5, 5)$-Ramsey-free simple graph on $43$ vertices? By
`no_ramseyFree_circulantGraph_fortyThree` and `no_ramseyFree_contains_exooFortyTwoGraph`, any such
graph cannot be circulant and cannot contain Exoo's $42$-vertex graph as an induced subgraph. -/
@[open_question, search_keys "Ramsey number R(5, 5)" "R(5,5) >= 44" "(5, 5, 43) Ramsey graph"]
def DiagonalRamseyFiveFiveExceedsFortyThreeQuestion : Prop :=
  ∃ G : SymGraph 43, IsRamseyFree G 5 5

end TruthMines.DiagonalRamseyFiveFive
