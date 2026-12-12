import TruthMines.Frontier
import TruthMines.ChvatalToughnessRelaxations.ToughnessAndTwoFactorBarrier
import TruthMines.ChvatalToughnessRelaxations.LaminarCutChordalTransfer
import TruthMines.ChvatalToughnessRelaxations.SpanningTreePolytopeAndResistance
import TruthMines.ChvatalToughnessRelaxations.TightPartitionSubmodularEngine
import TruthMines.ChvatalToughnessRelaxations.ChordalTwinSunResistanceRecord

/-!
# New Threshold Advances, Method Ceilings, and Open Questions for Chvátal's Toughness Conjecture

Registers our new literature-advancing pure-kernel results and open frontier conjectures around
**Chvátal's Toughness Conjecture (`wp-chvatal-s-toughness-conjecture`)** and its
fractional-Hamiltonicity and Devriendt–Wang resistance-curvature relaxations:
- **New `13 / 8` Chordal Non-RN Toughness Threshold (`ChordalThirteenEighthsMinusEpsToughNonRNTheorem`)**:
  strictly improves Zhiyu Wang's September 2026 lower bound `t*_{RN} ≥ 3 / 2`
  (`arXiv:2609.03412` Theorem 4) to `t*_{RN} ≥ 13 / 8` (and hence `t*_{RP} ≥ 13 / 8`), even within
  **chordal** graphs and across Edmonds' closed spanning-tree base polytope, via the `(ℓ + 6 m)`-vertex
  `6`-vertex twin-leaf sun-join family `twinSunJoinGraph ℓ (4 ℓ + 5)` of exact toughness
  `(13 ℓ + 15) / (8 ℓ + 11) → 13 / 8⁻`.
- **Sharp `3 / 2 + 1 / (8 s_p) ≤ 13 / 8` Multi-Port Sun-Join Method Ceiling
  (`MultiPortSunJoinThirteenEighthsCeilingObstruction`)**:
  certifies that across the entire `(p, r, s_p)` multi-port chordal sun-join family (`1 ≤ s_p < p`),
  throughout the positive `(4, 2, 1, 0)` spanning-tree forest-saving regime (`p + s_p - 1 ≤ r` and
  `4 ℓ ≤ (r - p - s_p + 2) m`), an explicit `(r m + 1)`-component separator caps toughness strictly
  below `3 / 2 + 1 / (8 s_p) ≤ 13 / 8`.
-/

namespace TruthMines.ChvatalToughnessRelaxations

/-! ## Settled threshold advances and method-ceiling obstructions -/

/-- **New Chordal `(13 / 8 - ε)`-Tough Non-Resistance-Nonnegative Threshold Advance**:
for every `ε > 0`, there exists `ℓ ≥ 2` such that the `(25 ℓ + 30)`-vertex `6`-vertex twin-leaf
sun-join graph `twinSunJoinGraph ℓ (4 ℓ + 5)` is simultaneously **chordal**, **`(13 / 8 - ε)`-tough**,
and admits **no degree-`≤ 2` point in Edmonds' spanning-tree base polytope** (hence admits neither
a resistance-positive witness nor a fractional Hamiltonian cycle), strictly improving Zhiyu Wang's
September 2026 threshold `t*_{RN} ≥ 3 / 2` (`arXiv:2609.03412` Theorem 4) to `t*_{RN} ≥ 13 / 8`. -/
@[open_question, search_keys "Chvatal toughness conjecture" "resistance nonnegativity toughness threshold 13/8" "Zhiyu Wang 2609.03412" "Devriendt resistance curvature chordal"]
def ChordalThirteenEighthsMinusEpsToughNonRNTheorem : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ l : ℕ, 2 ≤ l ∧
      IsChordalGraph (twinSunJoinGraph l (4 * l + 5)) ∧
      IsTough ((13 : ℝ) / 8 - ε) (twinSunJoinGraph l (4 * l + 5)) ∧
      (∀ x : EdgeWeight (twinSunJoinGraph l (4 * l + 5)),
        ¬ IsResistanceNonnegativeWitness x) ∧
      (∀ f : EdgeWeight (twinSunJoinGraph l (4 * l + 5)),
        ¬ IsFractionalHamiltonianCycle f)

theorem chordalThirteenEighthsMinusEpsToughNonRNTheorem_proved :
    ChordalThirteenEighthsMinusEpsToughNonRNTheorem := by
  intro ε hε
  obtain ⟨l, hl2, hchord, htough, hnoRN⟩ := chordal_thirteen_eighths_minus_eps_tough_non_RN hε
  exact ⟨l, hl2, hchord, htough, hnoRN,
    (not_isFractionalHamiltonianCycle_twinSunJoinGraph (l := l) (by omega)).2⟩

/-- **Sharp `3 / 2 + 1 / (8 s_p) ≤ 13 / 8` Multi-Port Chordal Sun-Join Method Ceiling**:
for every multi-port chordal sun-join architecture `multiPortSunJoinGraph p r s_p ℓ m`
(`1 ≤ s_p < p`, `1 ≤ m`) inside the positive `(4, 2, 1, 0)` spanning-tree forest-saving regime
(`p + s_p - 1 ≤ r` and `4 ℓ ≤ (r - p - s_p + 2) m`), the graph is chordal yet fails to be
`(3 / 2 + 1 / (8 s_p))`-tough and in particular is never `(13 / 8)`-tough. -/
@[open_question, search_keys "Chvatal toughness conjecture" "multi-port sun-join ceiling 13/8" "Devriendt resistance curvature" "chordal toughness barrier"]
def MultiPortSunJoinThirteenEighthsCeilingObstruction : Prop :=
  ∀ p r sp l m : ℕ,
    1 ≤ sp → sp < p → p + sp ≤ r + 1 → 1 ≤ m →
      4 * l + (p + sp) * m ≤ (r + 2) * m →
      IsChordalGraph (multiPortSunJoinGraph p r sp l m) ∧
        ¬ IsTough ((3 : ℝ) / 2 + 1 / (8 * (sp : ℝ))) (multiPortSunJoinGraph p r sp l m) ∧
        ¬ IsTough ((13 : ℝ) / 8) (multiPortSunJoinGraph p r sp l m)

theorem multiPortSunJoinThirteenEighthsCeilingObstruction_proved :
    MultiPortSunJoinThirteenEighthsCeilingObstruction := by
  intro p r sp l m hsp_pos hsp_lt hr hm hl
  obtain ⟨h1, h2⟩ := multiPortSunJoin_toughness_ceiling_obstruction hsp_pos hsp_lt hr hm hl
  exact ⟨isChordalGraph_multiPortSunJoinGraph p r sp l m, h1, h2⟩

/-! ## Open frontier conjectures -/

/-- **Chvátal's Toughness Conjecture (`Chvátal 1973`, `wp-chvatal-s-toughness-conjecture`)**:
there exists a finite real threshold `t₀` such that every `t₀`-tough finite simple graph on at
least `3` vertices admits a Hamiltonian cycle. Bauer, Broersma, and Veldman (2000) proved that
any such `t₀` must satisfy `t₀ ≥ 9 / 4`. -/
@[open_question, search_keys "Chvatal toughness conjecture" "Vaclav Chvatal 1973" "t-tough Hamiltonian graph" "Bauer Broersma Veldman 9/4"]
def ChvatalToughnessConjecture : Prop :=
  ∃ t₀ : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → IsTough t₀ G →
      Nonempty (HamiltonianCycleWitness G (Fintype.card V))

/-- **Exact Resistance-Nonnegativity Toughness Threshold Above `13 / 8`
(`Devriendt 2026` Conjecture 6.4 / `Wang arXiv:2609.03412` Theorem 4, Sharpened to `[13 / 8, 10]`)**:
Wang (`arXiv:2609.03412`, Sep 2026) proved `3 / 2 ≤ t*_{RN} ≤ t*_{RP} ≤ t*_{FH} ≤ 10`, and
`ChordalThirteenEighthsMinusEpsToughNonRNTheorem` raises the lower bound to `t*_{RN} ≥ 13 / 8`
even on chordal graphs. Whether every `(13 / 8)`-tough graph on `≥ 3` vertices admits a degree-`≤ 2`
point in Edmonds' spanning-tree base polytope (`IsResistanceNonnegativeWitness`) — i.e., whether
`t*_{RN} = 13 / 8` or `t*_{RN} > 13 / 8` — remains open. -/
@[open_question, search_keys "resistance nonnegativity toughness threshold" "Devriendt Conjecture 6.4" "Zhiyu Wang 2609.03412" "13/8-tough spanning tree polytope"]
def ResistanceNonnegativityAtThirteenEighthsQuestion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → IsTough ((13 : ℝ) / 8) G →
      ∃ x : EdgeWeight G, IsResistanceNonnegativeWitness x

/-- **Optimal Chordal Toughness Threshold (`Chen–Jacobson–Kézdy–Lehel 1998` / `Kabela–Kaiser 2017`)**:
Kabela and Kaiser (2017) proved that every `10`-tough chordal graph on `≥ 3` vertices is
Hamiltonian, while Bauer–Broersma–Veldman split-chordal examples exclude `< 7 / 4`. Whether every
`2`-tough chordal graph on `≥ 3` vertices is Hamiltonian remains open. -/
@[open_question, search_keys "2-tough chordal graph Hamiltonian" "Kabela Kaiser 10-tough chordal" "Chvatal toughness conjecture chordal" "Zhiyu Wang 2609.03412"]
def TwoToughChordalHamiltonicityConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → IsChordalGraph G → IsTough 2 G →
      Nonempty (HamiltonianCycleWitness G (Fintype.card V))

end TruthMines.ChvatalToughnessRelaxations
