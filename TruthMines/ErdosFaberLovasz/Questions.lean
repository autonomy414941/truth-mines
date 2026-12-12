import TruthMines.Frontier
import TruthMines.ErdosFaberLovasz.CodimensionThreeColoringAndCoreRemainder

/-!
# Frontier Questions: The Erdős–Faber–Lovász and Berge–Füredi Conjectures

Registers the open frontier questions for the **Erdős–Faber–Lovász Conjecture** (1972, Erdős
Problem #19; settled asymptotically for sufficiently large `n` by Kang, Kelly, Kühn, Methuku, and
Osthus, *Ann. of Math.* 198 (2023), 537–618, and computationally up to `n ≤ 12` by Romero and
Alonso-Pecina (2014) and Kirchweger, Peitl, and Szeider (*SAT 2023*, Theorem 14), leaving the
finite regime `n ≥ 13` open globally), together with the **Berge–Füredi Conjecture** on
neighborhood-span edge-coloring of linear hypergraphs:

1. `ErdosFaberLovaszConjecture`: the full all-order 1972 clique-union conjecture, paired with our
   strictly smaller non-weakening equivalence (`erdosFaberLovaszConjecture_iff_strictlyReducedCore`)
   beyond Kirchweger–Peitl–Szeider (*SAT 2023*, §3.4 & Corollary 10): after our unconditional
   search-free proof for `1 ≤ n ≤ 6` (`cliqueUnionColorableAt_up_to_six`) and codimension-three
   large-edge coloring (`isEdgeColorable_of_exists_edge_card_ge_sub_three`), all orders `n ≥ 1`
   reduce to strictly reduced linear spaces of order `n ≥ 7` with `2 ≤ |e| ≤ n - 4` on **every**
   edge of `H`, core size `|C| ≥ n + 3`, at least one `(≥ 3)`-edge in `C`, small-edge
   equal-cardinality concentration `|e|² ≤ sameCardDegreeIn C e` (`|e|² ≤ n`), and a `2`-edge in
   `C` whenever `n ≤ 8`.
2. `ErdosFaberLovaszOrderThirteenQuestion`: the smallest order (`n = 13`) remaining open in the
   published literature (open for `33 ≤ |E(H)| ≤ 54` after Kirchweger–Peitl–Szeider *SAT 2023*
   Theorem 14), paired with its strictly reduced core equivalence
   (`orderThirteenQuestion_iff_no_strictlyReduced_core`: `16 ≤ |C| ≤ 78`, `2 ≤ |e| ≤ 9` on all
   edges of `H`, `∃ e ∈ C, 3 ≤ |e|`, and small-edge concentration at size `2` or `3`).
3. `BergeFurediLinearHypergraphConjecture`: `χ'(H) ≤ ζ(H) = max_{x ∈ V} |{x} ∪ ⋃_{e ∋ x} e|`,
   paired with the verified implication `bergeFuredi_implies_erdosFaberLovasz`.
-/

namespace TruthMines.ErdosFaberLovasz

/-- **The Erdős–Faber–Lovász Conjecture (1972, Erdős Problem #19)**: for every `n ≥ 1`, the union
of `n` cliques of size at most `n` whose distinct members pairwise share at most one vertex admits
a proper `n`-vertex-coloring (equivalently, every linear hypergraph on `n` vertices is
`n`-edge-colorable). -/
@[open_question, search_keys "Erdős–Faber–Lovász conjecture" "linear hypergraph" "Erdős Problem 19"]
def ErdosFaberLovaszConjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → CliqueUnionColorableAt n

/-- **Smallest Open Order of the Erdős–Faber–Lovász Conjecture (`n = 13`)**: after the asymptotic
proof of Kang–Kelly–Kühn–Methuku–Osthus (*Ann. of Math.* 2023) and the computational verification
of `n ≤ 12` (and `n = 13` outside `33 ≤ |E(H)| ≤ 54`) by Kirchweger–Peitl–Szeider (*SAT 2023*,
Theorem 14), `n = 13` is the smallest order open in the published literature. -/
@[open_question, search_keys "Erdős–Faber–Lovász conjecture" "order 13" "Kirchweger Peitl Szeider"]
def ErdosFaberLovaszOrderThirteenQuestion : Prop :=
  CliqueUnionColorableAt 13

/-- **The Berge–Füredi Conjecture on Linear Hypergraphs** (Füredi 1986; Kahn 1988; Berge 1989;
Kirchweger–Peitl–Szeider *SAT 2023*, Conjecture 3): every linear hypergraph `H` on `Fin n`
(`1 ≤ n`) admits a proper edge-coloring with `ζ(H) = H.maxNeighborhoodSpan` colors. -/
@[open_question, search_keys "Berge–Füredi conjecture" "linear hypergraph" "chromatic index"]
def BergeFurediLinearHypergraphConjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ H : LinearHypergraph n, H.IsEdgeColorable H.maxNeighborhoodSpan

/-- Exact non-weakening equivalence reducing `ErdosFaberLovaszConjecture` across all orders `n ≥ 1`
to critically `n`-reduced linear spaces of order `n ≥ 6` (`IsCriticallyOrderReduced`). -/
theorem erdosFaberLovaszConjecture_iff_criticallyOrderReduced :
    ErdosFaberLovaszConjecture ↔
      ∀ (n : ℕ), 6 ≤ n → ∀ H : LinearHypergraph n,
        H.IsCriticallyOrderReduced → H.IsEdgeColorable n := by
  constructor
  · intro hefl n hn6 H _
    have hn1 : 1 ≤ n := by omega
    exact (cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable hn1).mp (hefl n hn1) H
  · intro hcrit n hn1
    by_cases hn5 : n ≤ 5
    · exact cliqueUnionColorableAt_up_to_five hn1 hn5
    · have hn6 : 6 ≤ n := by omega
      rw [cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable hn1,
        linearHypergraphEdgeColorable_iff_criticallyOrderReduced hn1]
      exact hcrit n hn6

/-- **Strictly Smaller Open Remainder Equivalence Beyond Kirchweger–Peitl–Szeider (§3.4)**:
reduces `ErdosFaberLovaszConjecture` across all orders `n ≥ 1` to `n`-edge-colorability of strictly
reduced linear spaces (`IsStrictlyReducedCore`) of order `n ≥ 7`, where every edge of `H` satisfies
`2 ≤ |e| ≤ n - 4`, `n + 3 ≤ |C|`, `C` contains a `(≥ 3)`-edge, `C` contains a small edge
(`|e|² ≤ n`) with `|e|² ≤ sameCardDegreeIn C e`, and `C` contains a `2`-edge whenever `n ≤ 8`. -/
theorem erdosFaberLovaszConjecture_iff_strictlyReducedCore :
    ErdosFaberLovaszConjecture ↔
      ∀ (n : ℕ), 7 ≤ n → ∀ H : LinearHypergraph n,
        H.IsStrictlyReducedCore → H.IsEdgeColorable n := by
  constructor
  · intro hefl n hn7 H _
    have hn1 : 1 ≤ n := by omega
    exact (cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable hn1).mp (hefl n hn1) H
  · intro hstrict n hn1
    by_cases hn6 : n ≤ 6
    · exact cliqueUnionColorableAt_up_to_six hn1 hn6
    · have hn7 : 7 ≤ n := by omega
      rw [cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable hn1,
        LinearHypergraph.linearHypergraphEdgeColorable_iff_strictlyReducedCore hn7]
      exact hstrict n hn7

/-- **Strictly Reduced Core Equivalence at Order Thirteen (`n = 13`)**: reduces
`ErdosFaberLovaszOrderThirteenQuestion` to ruling out a non-`13`-colorable core `C` inside a linear
space `H` on `Fin 13` where **every** edge of `H` satisfies `2 ≤ |e| ≤ 9` (excluding sizes
`10, 11, 12, 13`), `16 ≤ |C| ≤ 78`, `C` has minimum internal line-degree `≥ 13`, `C` contains a
`(≥ 3)`-edge, and `C` contains either a `2`-edge meeting `≥ 4` other `2`-edges of `C` or a `3`-edge
meeting `≥ 9` other `3`-edges of `C`. -/
theorem orderThirteenQuestion_iff_no_strictlyReduced_core :
    ErdosFaberLovaszOrderThirteenQuestion ↔
      ¬ ∃ (H : LinearHypergraph 13) (C : Finset (Finset (Fin 13))),
          H.IsLinearSpace ∧
          (∀ e ∈ H.edges, 2 ≤ e.card ∧ e.card ≤ 9) ∧
          C ⊆ H.edges ∧
          16 ≤ C.card ∧
          C.card ≤ 78 ∧
          ¬ IsEdgeColorableOn C 13 ∧
          (∀ e ∈ C, 13 ≤ (edgeNeighborsIn C e).card) ∧
          (∃ e ∈ C, 3 ≤ e.card) ∧
          (∃ e ∈ C, e.card * e.card ≤ 13 ∧ e.card * e.card ≤ sameCardDegreeIn C e) ∧
          (∀ e ∈ H.edges, e ∉ C → e.card = 2) := by
  unfold ErdosFaberLovaszOrderThirteenQuestion
  rw [cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable (by decide)]
  constructor
  · intro hall ⟨H, C, _, _, hCH, _, _, hCnot, _⟩
    exact hCnot (isEdgeColorableOn_mono_subset hCH (hall H))
  · intro hno H
    by_contra hnot
    rcases LinearHypergraph.exists_strictlyReduced_nonColorable_core (n := 13) (by decide) hnot with
      ⟨Hcore, C, hls, hbounds, hCH, hge16, hle78, hCnot, hCdeg, hex3, hexSmall, _, hcompl⟩
    have h78 : (13 : ℕ).choose 2 = 78 := by decide
    rw [h78] at hle78
    exact hno ⟨Hcore, C, hls, hbounds, hCH, hge16, hle78, hCnot, hCdeg, hex3, hexSmall, hcompl⟩

/-- The Berge–Füredi Conjecture strictly implies the Erdős–Faber–Lovász Conjecture across all
orders `n ≥ 1`. -/
theorem bergeFuredi_implies_erdosFaberLovasz :
    BergeFurediLinearHypergraphConjecture → ErdosFaberLovaszConjecture := by
  intro hbf n hn1
  rw [cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable hn1]
  intro H
  exact H.isEdgeColorable_mono (hbf n hn1 H) H.maxNeighborhoodSpan_le_order

end TruthMines.ErdosFaberLovasz
