import TruthMines.Frontier
import TruthMines.VizingEdgeCriticalGraphs.MeredithEquivalenceReduction

/-!
# Open Frontier Conjectures, Non-Weakening Equivalence Reduction, and Sharp VAL Obstructions for Vizing's Edge-Critical Graphs

This module registers for `#frontier` Vizing's two classic conjectures on edge-`Δ`-critical simple
graphs (1965 and 1968), together with our pure-kernel obstructions ruling out proofs from Vizing's
Adjacency Lemma and non-bipartiteness alone and our sharpened formalization of Steffen's
non-weakening `(1 / 2 + ε)` equivalence reduction via Meredith `K_{Δ, Δ - 1}` extensions:

* `VizingIndependenceConjecture` (**open**): Vizing's 1965 conjecture that `2 |I| ≤ |V|` for every
  edge-`Δ`-critical simple graph `G` (`Δ ≥ 2`) and every independent set `I`.
* `VizingAverageDegreeConjecture` (**open**): Vizing's 1968 conjecture that
  `∑ v, deg v ≥ (Δ - 1) |V| + 3` (`2 |E| ≥ (Δ - 1) |V| + 3`) for every edge-`Δ`-critical simple
  graph `G` (`Δ ≥ 3`).
* `WoodallAverageDegreeVALObstruction` (**settled**): for every `Δ ≥ 7` and scale `m ≥ 1`, there
  exists a nonempty finite simple graph of maximum degree `Δ` satisfying Vizing's Adjacency Lemma on
  every edge with exact average degree `2 (Δ + 2) / 3`, strictly violating Vizing's Average Degree
  Conjecture `∑ v, deg v ≥ (Δ - 1) |V| + 3` (formalizing Woodall's 2007 `2 (Δ + 2) / 3` VAL
  barrier).
* `SharpNonBipartiteIndependenceVALThreshold` (**settled**): every edge-`Δ`-critical simple graph
  (`3 ≤ Δ ≤ 12`) satisfies Woodall's `5 |I| < 3 |V|` bound from Vizing's Adjacency Lemma and
  König non-bipartiteness alone, whereas for every `Δ ≥ 3` (resp. `Δ ≥ 13`) there exists a finite
  simple graph containing triangles in `V \ I` that satisfies Vizing's Adjacency Lemma on every
  edge and achieves `2 |I| > |V|` (resp. `5 |I| > 3 |V|`).
* `SteffenAlmostHalfIndependenceEquivalence` (**settled**): for every `ε > 0`,
  `VizingIndependenceConjecture` across all `Δ ≥ 2` is logically equivalent (`↔`, without weakening
  any hypothesis) to `2 |J| ≤ |W|` holding on edge-`Δ`-critical simple graphs (`Δ ≥ 3`) in
  `IsAlmostRegularAlmostHalfCritical H Δ ε` — i.e., minimum degree `≥ Δ - 1`, satisfying Vizing's
  Average Degree Conjecture `(Δ - 1) |W| + 3 ≤ ∑ u, deg u`, average degree strictly exceeding
  `Δ - ε`, and every independent set already satisfying `|J| / |W| < 1 / 2 + ε` (formalizing and
  sharpening Steffen, *Australas. J. Combin.* 71, 2018, 153–160; `arXiv:1609.00808v2`, 2019, via
  Grünewald–Steffen's 1999 Meredith criticality invariance theorem and unconditional resolution at
  `Δ = 2`).
-/

set_option autoImplicit false

namespace TruthMines.VizingEdgeCriticalGraphs

/-! ## Open Vizing edge-critical conjectures -/

/-- **Vizing's Independence Number Conjecture (1965)**:
every independent vertex set `I` in an edge-`Δ`-critical finite simple graph `G` (`Δ ≥ 2`) satisfies
`2 |I| ≤ |V(G)|` (`α(G) ≤ |V(G)| / 2`). -/
@[open_question, search_keys "Vizing's independence number conjecture" "edge-chromatic critical graph" "independence ratio 1/2"]
def VizingIndependenceConjecture : Prop :=
  ∀ ⦃Δ : ℕ⦄, 2 ≤ Δ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsEdgeCritical G Δ → ∀ I : Finset V, IsIndepFinset G I →
        2 * I.card ≤ Fintype.card V

/-- **Vizing's Average Degree Conjecture (1968)**:
every edge-`Δ`-critical finite simple graph `G` (`Δ ≥ 3`) satisfies
`∑ v, G.degree v ≥ (Δ - 1) |V(G)| + 3` (`2 |E(G)| ≥ (Δ - 1) |V(G)| + 3`). -/
@[open_question, search_keys "Vizing's average degree conjecture" "edge-Delta-critical graph" "Delta - 1 + 3/n"]
def VizingAverageDegreeConjecture : Prop :=
  ∀ ⦃Δ : ℕ⦄, 3 ≤ Δ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsEdgeCritical G Δ →
        (Δ - 1) * Fintype.card V + 3 ≤ ∑ v : V, G.degree v

/-! ## Settled obstruction, threshold, and equivalence-reduction theorems -/

/-- **Woodall's `2 (Δ + 2) / 3` VAL Barrier to Vizing's Average Degree Conjecture**:
for every `Δ ≥ 7` and `m ≥ 1`, there exists a nonempty finite simple graph satisfying Vizing's
Adjacency Lemma at maximum degree `Δ` with exact average degree `2 (Δ + 2) / 3`, strictly below
Vizing's conjectured `(Δ - 1) |V| + 3` degree-sum threshold (Woodall, *J. Graph Theory* 56, 2007,
pp. 194–218). -/
@[open_question, search_keys "Vizing's average degree conjecture" "Woodall 2/3(Delta+2)" "Vizing's Adjacency Lemma barrier"]
def WoodallAverageDegreeVALObstruction : Prop :=
  ∀ ⦃Δ m : ℕ⦄, 7 ≤ Δ → 1 ≤ m →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      1 ≤ Fintype.card V ∧
      SatisfiesVAL G Δ ∧
      3 * (∑ v : V, G.degree v) = 2 * (Δ + 2) * Fintype.card V ∧
      (∑ v : V, G.degree v) < (Δ - 1) * Fintype.card V + 3

theorem woodallAverageDegreeVALObstruction_proved :
    WoodallAverageDegreeVALObstruction := by
  intro Δ m hΔ hm
  have hΔFour : 4 ≤ Δ := by omega
  obtain ⟨hcard, hval, havg, hlt⟩ := woodallBarrierGraph_violates_vizing_average_degree hΔ hm
  exact ⟨WoodallBarrierVert Δ m, inferInstance, inferInstance,
    woodallBarrierGraph Δ m hΔFour, inferInstance, hcard, hval, havg, hlt⟩

/-- **Exact `Δ = 12` Transition and Non-Bipartite VAL Obstruction for Vizing's Independence
Conjecture**:
Vizing's Adjacency Lemma and König non-bipartiteness imply `5 |I| < 3 |V|` for all edge-`Δ`-critical
simple graphs with `3 ≤ Δ ≤ 12`, yet admit triangle-containing VAL-compliant simple graphs with
`2 |I| > |V|` for every `Δ ≥ 3` and `5 |I| > 3 |V|` for every `Δ ≥ 13`. -/
@[open_question, search_keys "Vizing's independence number conjecture" "Vizing's Adjacency Lemma" "3/5 independence ratio"]
def SharpNonBipartiteIndependenceVALThreshold : Prop :=
  (∀ ⦃Δ : ℕ⦄, 3 ≤ Δ → Δ ≤ 12 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsEdgeCritical G Δ → ∀ I : Finset V, IsIndepFinset G I →
        5 * I.card < 3 * Fintype.card V) ∧
  (∀ ⦃Δ : ℕ⦄, 3 ≤ Δ →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (I : Finset V),
      SatisfiesVAL G Δ ∧ IsIndepFinset G I ∧ Fintype.card V < 2 * I.card) ∧
  (∀ ⦃Δ : ℕ⦄, 13 ≤ Δ →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (I : Finset V),
      SatisfiesVAL G Δ ∧ IsIndepFinset G I ∧ 3 * Fintype.card V < 5 * I.card)

theorem sharpNonBipartiteIndependenceVALThreshold_proved :
    SharpNonBipartiteIndependenceVALThreshold := by
  refine ⟨?_, ?_, ?_⟩
  · intro Δ hlo hhi V _ _ G _ hcrit I hI
    exact edgeCritical_le_twelve_five_mul_indep_lt_three_mul_card hlo hhi hcrit hI
  · intro Δ hΔ
    obtain ⟨m, hval, hind, hgt⟩ := exists_satisfiesVAL_triangle_violating_vizing_indep hΔ
    exact ⟨ValIndepBarrierVert Δ 2 m, inferInstance, inferInstance,
      valIndepBarrierGraph Δ 2 m, inferInstance, valIndepBarrierSet Δ 2 m, hval, hind, hgt⟩
  · intro Δ hΔ
    obtain ⟨m, hval, hind, hgt⟩ := exists_satisfiesVAL_triangle_exceeding_three_fifths hΔ
    exact ⟨ValIndepBarrierVert Δ 4 m, inferInstance, inferInstance,
      valIndepBarrierGraph Δ 4 m, inferInstance, valIndepBarrierSet Δ 4 m, hval, hind, hgt⟩

/-- **Sharpened Steffen `(1 / 2 + ε)` Equivalence Reduction for Vizing's Independence Conjecture**:
for every `ε > 0`, `VizingIndependenceConjecture` across all `Δ ≥ 2` holds if and only if
`2 |J| ≤ |W|` holds for all edge-`Δ`-critical simple graphs (`Δ ≥ 3`) in
`IsAlmostRegularAlmostHalfCritical H Δ ε` (minimum degree `≥ Δ - 1`, satisfying Vizing's Average
Degree Conjecture `(Δ - 1) |W| + 3 ≤ ∑ u, deg u`, average degree `> Δ - ε`, and every independent
set already having ratio `< 1 / 2 + ε`; Steffen 2018/2019, sharpened with simultaneous
almost-`Δ`-regularity). -/
@[open_question, search_keys "Vizing's independence number conjecture" "Meredith extension" "Steffen 1/2 + epsilon equivalence"]
def SteffenAlmostHalfIndependenceEquivalence : Prop :=
  ∀ ⦃ε : ℚ⦄, 0 < ε →
    (VizingIndependenceConjecture ↔
      ∀ ⦃Δ : ℕ⦄, 3 ≤ Δ →
        ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
          IsAlmostRegularAlmostHalfCritical H Δ ε → ∀ J : Finset W, IsIndepFinset H J →
            2 * J.card ≤ Fintype.card W)

theorem steffenAlmostHalfIndependenceEquivalence_proved :
    SteffenAlmostHalfIndependenceEquivalence :=
  fun _ hε => vizingIndependenceConjecture_iff_almostHalf hε

end TruthMines.VizingEdgeCriticalGraphs
