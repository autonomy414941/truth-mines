import TruthMines.Frontier
import TruthMines.ErdosFaberLovasz.ExtremalLinearSpacesAndMethodBarriers

/-!
# Frontier Questions: The Erdős–Faber–Lovász and Berge–Füredi Conjectures

Registers the open frontier questions for the **Erdős–Faber–Lovász Conjecture** (1972, Erdős
Problem #19; settled asymptotically for sufficiently large `n` by Kang, Kelly, Kühn, Methuku, and
Osthus, *Ann. of Math.* 198 (2023), 537–618, and computationally up to `n ≤ 12` by Romero and
Alonso-Pecina (2014) and Kirchweger, Peitl, and Szeider (*SAT 2023*, Theorem 14), leaving the
finite regime `n ≥ 13` open globally and `n ≥ 11` open in formal proof assistants), together with
the **Berge–Füredi Conjecture** on neighborhood-span edge-coloring of linear hypergraphs:

1. `ErdosFaberLovaszConjecture`: the full all-order 1972 clique-union conjecture, paired with our
   pure-kernel non-weakening equivalence (`erdosFaberLovaszConjecture_iff_criticallyOrderReduced`)
   reducing all orders `n ≥ 1` to critically `n`-reduced linear spaces of order `n ≥ 6` whose core
   `C` satisfies `|C| ≥ n + 3` and `2 ≤ |e| ≤ n - 2` for every `e ∈ C`.
2. `ErdosFaberLovaszOrderThirteenQuestion`: the smallest order (`n = 13`) remaining open in the
   published literature (open for `33 ≤ |E(H)| ≤ 54` after Kirchweger–Peitl–Szeider *SAT 2023*
   Theorem 14), paired with its exact critical-core equivalence (`16 ≤ |C| ≤ 78`, `2 ≤ |e| ≤ 11`).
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
to `n`-edge-colorability of critically `n`-reduced linear spaces of order `n ≥ 6` whose core `C`
satisfies `n + 3 ≤ |C|` and `2 ≤ |e| ≤ n - 2` for every core edge `e ∈ C`. -/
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

/-- Exact non-weakening reduction of `ErdosFaberLovaszOrderThirteenQuestion` to ruling out a
non-`13`-colorable core `C` inside a linear space on `Fin 13` with `16 ≤ |C| ≤ 78`, minimum
internal line-degree at least `13`, and `2 ≤ |e| ≤ 11` for every `e ∈ C`. -/
theorem orderThirteenQuestion_iff_no_bounded_core_counterexample :
    ErdosFaberLovaszOrderThirteenQuestion ↔
      ¬ ∃ (H : LinearHypergraph 13) (C : Finset (Finset (Fin 13))),
          H.IsLinearSpace ∧
          C ⊆ H.edges ∧
          16 ≤ C.card ∧
          C.card ≤ 78 ∧
          ¬ IsEdgeColorableOn C 13 ∧
          (∀ e ∈ C, 13 ≤ (edgeNeighborsIn C e).card) ∧
          (∀ e ∈ C, 2 ≤ e.card ∧ e.card ≤ 11) ∧
          (∀ e ∈ H.edges, e ∉ C → e.card = 2) := by
  unfold ErdosFaberLovaszOrderThirteenQuestion
  rw [cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable (by decide)]
  constructor
  · intro hall ⟨H, C, _, hCH, _, _, hCnot, _⟩
    exact hCnot (isEdgeColorableOn_mono_subset hCH (hall H))
  · intro hno H
    by_contra hnot
    rcases exists_minimal_nonColorable_core (by decide) H.edges hnot with
      ⟨C, hCH, _, hCnot, hCdeg⟩
    have hCge : ∀ e ∈ C, 2 ≤ e.card := fun e he => H.card_ge_two e (hCH he)
    have hCinter : ∀ e ∈ C, ∀ f ∈ C, e ≠ f → (e ∩ f).card ≤ 1 :=
      fun e he f hf hef => H.inter_card_le_one e (hCH he) f (hCH hf) hef
    let Hcore := linearSpaceCompletionOfEdges C hCge hCinter
    have hCHcore : C ⊆ Hcore.edges := subset_linearSpaceCompletionOfEdges C hCge hCinter
    have hcard16 : 16 ≤ C.card :=
      critical_core_card_ge_add_three (by decide) Hcore hCHcore hCnot hCdeg
    have hcard78 : C.card ≤ 78 := by
      have h78 : (13 : ℕ).choose 2 = 78 := by decide
      rw [← h78]
      exact le_trans (Finset.card_le_card hCHcore) Hcore.edges_card_le_choose_two
    have hedgeBounds : ∀ e ∈ C, 2 ≤ e.card ∧ e.card ≤ 11 := by
      intro e he
      exact critical_core_edge_card_bounds (by decide) Hcore hCHcore hCdeg he
    exact hno ⟨Hcore, C, isLinearSpace_linearSpaceCompletionOfEdges C hCge hCinter,
      hCHcore, hcard16, hcard78, hCnot, hCdeg, hedgeBounds,
      fun e he hnotC => card_eq_two_of_notMem_linearSpaceCompletionOfEdges C hCge hCinter he hnotC⟩

/-- The Berge–Füredi Conjecture strictly implies the Erdős–Faber–Lovász Conjecture across all
orders `n ≥ 1`. -/
theorem bergeFuredi_implies_erdosFaberLovasz :
    BergeFurediLinearHypergraphConjecture → ErdosFaberLovaszConjecture := by
  intro hbf n hn1
  rw [cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable hn1]
  intro H
  exact H.isEdgeColorable_mono (hbf n hn1 H) H.maxNeighborhoodSpan_le_order

end TruthMines.ErdosFaberLovasz
