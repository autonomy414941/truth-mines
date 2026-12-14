/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6HighDensityTwoK2

/-!
# Non-Edge 4-Way Private Fiber Splits, Dual 3-Prism Neighborhoods, Co-Sparse Edge-Density Clique Extraction, and Exact Core Equivalences for Single-Forbidden `C_6`

This module advances the high-density core isolated in `C6HighDensityTwoK2.lean` — `(1 / 8)`-linear
pure-pair-free single-forbidden `C_6`-free graphs `H` with `α(H) ≤ m ^ δ` containing induced copies
of `P_4`, `2K_2`, and `C_4`, together with their dual 3-prism-free complements `F = Hᶜ` with
`ω(F) ≤ m ^ δ`:

1. **Non-Edge 4-Way Private Fiber Decomposition & Dual 3-Prism Edge-Neighborhood Structure**
   (`isCompletePair_crossPrivate_of_two_nonedges_of_inducedFree_cycleGraph_six`,
   `clique_or_four_way_private_split_of_nonedge_of_inducedFree_cycleGraph_six`,
   `isAnticompletePair_crossPrivate_of_two_edges_of_inducedFree_prism`):
   * Drops the global independence hypothesis on private neighborhoods `A, B` of a non-edge `u ≁ v`
     in a single-forbidden `C_6`-free graph `G`: **either** `insert v A` is already a clique of size
     `|A| + 1`, **or** *any single non-edge* `a₁ ≁ a₂` inside `A` partitions **all** of `B` into
     `B₀₀ ⊔ B₁₀ ⊔ B₀₁ ⊔ B₁₁` such that `(B₁₀, B₀₁)` is an **exact complete pair** (`IsCompletePair`),
     `subIndepNum G B₀₀ + 2 ≤ subIndepNum G U`, and `{u, a₁, a₂}` is a 3-element independent set
     complete to `B₁₁`.
   * Dualizes directly to 3-prism-free graphs `F` (`InducedFree (cycleGraph 6)ᶜ F`): around any
     edge `u ~_F v` and any private edge `a₁ ~_F a₂`, `(B₁₀, B₀₁)` is an **exact anticomplete pair**
     in `F` while `subCliqueNum F B₁₁ + 2 ≤ subCliqueNum F U`.
2. **Induced-`P_3` + Non-Neighbor Hub Complete-Pair Theorem**
   (`isCompletePair_p3_nonneighbor_wings_of_inducedFree_cycleGraph_six`):
   * Around any induced `P_3` `(v₀ ~ v₁ ~ v₂, v₀ ≁ v₂)` and any common non-neighbor `y`, the two
     private `y`-neighborhood wings `X₀` (at `v₀`) and `X₂` (at `v₂`) satisfy `IsCompletePair G X₀ X₂`.
3. **Co-Sparse Edge-Density Clique Extraction & High-Non-Degree Pivot Dichotomy**
   (`coSparse_and_clique_of_isEdgeDensityRestricted_of_subIndepNum_le`,
   `exists_clique_of_nonedge_sum_lt`,
   `coSparse_clique_or_high_nondeg_dichotomy`):
   * Connects Bucić–Fox–Pham edge-density restriction (`IsEdgeDensityRestricted`) directly to forced
     `(4 * ε)`-co-sparsity and explicit clique extraction `min (|S| / 2) (1 / (8 * ε)) ≤ |C|` on
     small-independence cores (`8 * ε * a ≤ 1`, `4 * a < |S|`), and proves an unconditional
     co-sparse-clique vs. high-non-degree-pivot dichotomy on arbitrary vertex subsets.
4. **Exact Two-Way (`↔`) Primal Clique & Dual 3-Prism Core Characterizations**
   (`inducedFree_induceFinGraph_univ_iff`,
   `hasErdosHajnalProperty_cycleGraph_six_iff_twoK2_and_c4_clique_core`,
   `hasErdosHajnalProperty_cycleGraph_six_iff_prism_subpolynomialClique_core`):
   * Upgrades the core reduction for `HasErdosHajnalProperty (cycleGraph 6)` to an **if-and-only-if
     (`↔`) equivalence**, both in primal `C_6`-free clique-extraction form (`m ^ c₀ ≤ H.cliqueNum`)
     and in dual 3-prism-free independence-extraction form (`m ^ c₀ ≤ F.indepNum` under
     `F.cliqueNum ≤ m ^ δ` and self-complementary `{P_4, 2K_2, C_4}` coexistence).
5. **Arbitrary-Constant-Scale `(1 / K)` Pure-Pair Elimination & Complete-Pair Tree Engine**
   (`subCliqueNum_rpow_of_completePair_or_clique_dichotomy`,
   `hasErdosHajnalProperty_cycleGraph_six_of_arbitraryScale_purePairFree_core`):
   * Proves a binary complete-pair tree induction engine extracting polynomial cliques from
     `(1 / K)`-linear complete pairs at arbitrary fixed scale `K ≥ 2`, and shows that for **every**
     arbitrarily large `K ≥ 2` and **every** `0 < δ < 1 / 2`, `HasErdosHajnalProperty (cycleGraph 6)`
     reduces to `(1 / K)`-pure-pair-free `P_4 ∧ 2K_2 ∧ C_4` cores with `α(H) ≤ m ^ δ`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Non-Edge 4-Way Private Fiber Decomposition & Dual 3-Prism Edge Neighborhoods -/

/-- **Single-Non-Edge Cross-Private Complete-Pair Theorem in Single-Forbidden `C_6`-Free Graphs**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `u ≁ v` (`u ≠ v`, `¬ G.Adj u v`) be any
non-edge with private neighborhoods
`A = {a ∈ U | a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a}` and
`B = {b ∈ U | b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b}`.
For **any single non-edge** `a₁ ≁ a₂` inside `A` (`a₁ ∈ A`, `a₂ ∈ A`, `a₁ ≠ a₂`, `¬ G.Adj a₁ a₂`)
— with zero independence assumption on `A` or `B` as a whole — the two cross-private fibers
`B₁₀ = B.filter (fun b => ¬ G.Adj b a₁ ∧ G.Adj b a₂)` and
`B₀₁ = B.filter (fun b => G.Adj b a₁ ∧ ¬ G.Adj b a₂)` form an **exact complete pair** in `G`. -/
theorem isCompletePair_crossPrivate_of_two_nonedges_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {u v : V} (hnot_uv : ¬ G.Adj u v)
    (U : Finset V)
    {a₁ a₂ : V}
    (ha₁ : a₁ ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (ha₂ : a₂ ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a))
    (hnot_a12 : ¬ G.Adj a₁ a₂) :
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    let B₁₀ := B.filter (fun b => ¬ G.Adj b a₁ ∧ G.Adj b a₂)
    let B₀₁ := B.filter (fun b => G.Adj b a₁ ∧ ¬ G.Adj b a₂)
    IsCompletePair G B₁₀ B₀₁ := by
  intro B B₁₀ B₀₁
  obtain ⟨_, _, _, hua₁, hva₁⟩ := Finset.mem_filter.mp ha₁
  obtain ⟨_, _, _, hua₂, hva₂⟩ := Finset.mem_filter.mp ha₂
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro b hb₁₀ hb₀₁
    exact (Finset.mem_filter.mp hb₁₀).2.1 (Finset.mem_filter.mp hb₀₁).2.1
  · intro b₁ hb₁ b₂ hb₂
    by_contra hnot_b12
    obtain ⟨hb₁B, hb₁a₁, hb₁a₂⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨hb₂B, hb₂a₁, hb₂a₂⟩ := Finset.mem_filter.mp hb₂
    obtain ⟨_, _, _, hub₁, hvb₁⟩ := Finset.mem_filter.mp hb₁B
    obtain ⟨_, _, _, hub₂, hvb₂⟩ := Finset.mem_filter.mp hb₂B
    let w : Fin 6 → V
      | ⟨0, _⟩ => u
      | ⟨1, _⟩ => b₁
      | ⟨2, _⟩ => a₂
      | ⟨3, _⟩ => v
      | ⟨4, _⟩ => a₁
      | ⟨5, _⟩ => b₂
    have emb : cycleGraph 6 ↪g G := embedding_cycleGraph_six_of_spec w (by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals
        try (exfalso; revert hij; decide)
      · -- (0, 1): u, b₁ -> True
        simpa [w] using hub₁
      · -- (0, 2): u, a₂ -> False
        simpa [w] using hua₂
      · -- (0, 3): u, v -> False
        simpa [w] using hnot_uv
      · -- (0, 4): u, a₁ -> False
        simpa [w] using hua₁
      · -- (0, 5): u, b₂ -> True
        simpa [w] using hub₂
      · -- (1, 2): b₁, a₂ -> True
        simpa [w] using hb₁a₂
      · -- (1, 3): b₁, v -> False
        simpa [w, adj_comm G] using hvb₁
      · -- (1, 4): b₁, a₁ -> False
        simpa [w] using hb₁a₁
      · -- (1, 5): b₁, b₂ -> False
        simpa [w] using hnot_b12
      · -- (2, 3): a₂, v -> True
        simpa [w, adj_comm G] using hva₂
      · -- (2, 4): a₂, a₁ -> False
        simpa [w, adj_comm G] using hnot_a12
      · -- (2, 5): a₂, b₂ -> False
        simpa [w, adj_comm G] using hb₂a₂
      · -- (3, 4): v, a₁ -> True
        simpa [w] using hva₁
      · -- (3, 5): v, b₂ -> False
        simpa [w] using hvb₂
      · -- (4, 5): a₁, b₂ -> True
        simpa [w, adj_comm G] using hb₂a₁)
    exact hfree.false emb

/-- **Clique-or-4-Way Private Split Theorem Across Any Non-Edge in Single-Forbidden `C_6`**:
For any non-edge `u ≁ v` (`u ∈ U`, `v ∈ U`, `u ≠ v`, `¬ G.Adj u v`) in a single-forbidden
`C_6`-free graph `G`, let
`A = U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a)` and
`B = U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)`.
**Either** `insert v A` is already a clique in `G` (so `A.card + 1 ≤ subCliqueNum G U`), **or**
there exists a non-edge `a₁ ≁ a₂` in `A` partitioning `B` into `B₀₀, B₁₀, B₀₁, B₁₁` such that:
1. `{u, a₁, a₂}` is a 3-element independent set in `U` (`3 ≤ subIndepNum G U`),
2. `B.card = B₀₀.card + B₁₀.card + B₀₁.card + B₁₁.card`,
3. `IsCompletePair G B₁₀ B₀₁`,
4. `subIndepNum G B₀₀ + 2 ≤ subIndepNum G U`, and
5. `IsCompletePair G {u, a₁, a₂} B₁₁`. -/
theorem clique_or_four_way_private_split_of_nonedge_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∈ U) (hnot_uv : ¬ G.Adj u v) :
    let A := U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ G.Adj u a ∧ G.Adj v a)
    let B := U.filter (fun b => b ≠ u ∧ b ≠ v ∧ G.Adj u b ∧ ¬ G.Adj v b)
    (G.IsClique ((insert v A : Finset V) : Set V) ∧ A.card + 1 ≤ subCliqueNum G U) ∨
    (∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ ¬ G.Adj a₁ a₂ ∧
      3 ≤ subIndepNum G U ∧
      let B₀₀ := B.filter (fun b => ¬ G.Adj b a₁ ∧ ¬ G.Adj b a₂)
      let B₁₀ := B.filter (fun b => ¬ G.Adj b a₁ ∧ G.Adj b a₂)
      let B₀₁ := B.filter (fun b => G.Adj b a₁ ∧ ¬ G.Adj b a₂)
      let B₁₁ := B.filter (fun b => G.Adj b a₁ ∧ G.Adj b a₂)
      B.card = B₀₀.card + B₁₀.card + B₀₁.card + B₁₁.card ∧
      IsCompletePair G B₁₀ B₀₁ ∧
      subIndepNum G B₀₀ + 2 ≤ subIndepNum G U ∧
      IsCompletePair G ({u, a₁, a₂} : Finset V) B₁₁) := by
  intro A B
  by_cases hclA : G.IsClique (A : Set V)
  · left
    have hv_not_A : v ∉ A := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
    have hins_cl : G.IsClique ((insert v A : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
      · exact (hxy rfl).elim
      · exact (Finset.mem_filter.mp hyA).2.2.2.2
      · exact ((Finset.mem_filter.mp hxA).2.2.2.2).symm
      · exact hclA hxA hyA hxy
    have hle := card_le_subCliqueNum_of_subset
      (Finset.insert_subset_iff.mpr ⟨hv, Finset.filter_subset _ U⟩) hins_cl
    rw [Finset.card_insert_of_notMem hv_not_A] at hle
    exact ⟨hins_cl, hle⟩
  · right
    have hex : ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ ¬ G.Adj a₁ a₂ := by
      by_contra hno
      apply hclA
      intro x hx y hy hxy
      by_contra hnot_xy
      exact hno ⟨x, hx, y, hy, hxy, hnot_xy⟩
    obtain ⟨a₁, ha₁, a₂, ha₂, hne12, hnot_a12⟩ := hex
    obtain ⟨ha₁U, ha₁_ne_u, _, hua₁, _⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨ha₂U, ha₂_ne_u, _, hua₂, _⟩ := Finset.mem_filter.mp ha₂
    -- `{u, a₁, a₂}` is a 3-element independent set in `U`
    have hu_not_pair : u ∉ ({a₁, a₂} : Finset V) := by
      simp [ha₁_ne_u.symm, ha₂_ne_u.symm]
    have hI3_U : ({u, a₁, a₂} : Finset V) ⊆ U :=
      Finset.insert_subset_iff.mpr ⟨hu,
        Finset.insert_subset_iff.mpr ⟨ha₁U, Finset.singleton_subset_iff.mpr ha₂U⟩⟩
    have hI3_ind : G.IsIndepSet (({u, a₁, a₂} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hua₁
      · exact hua₂
      · exact fun h => hua₁ h.symm
      · exact (hxy rfl).elim
      · exact hnot_a12
      · exact fun h => hua₂ h.symm
      · exact fun h => hnot_a12 h.symm
      · exact (hxy rfl).elim
    have h3_le : 3 ≤ subIndepNum G U := by
      have hle := card_le_subIndepNum_of_subset hI3_U hI3_ind
      rw [Finset.card_insert_of_notMem hu_not_pair, Finset.card_pair hne12] at hle
      exact hle
    let B₀₀ := B.filter (fun b => ¬ G.Adj b a₁ ∧ ¬ G.Adj b a₂)
    let B₁₀ := B.filter (fun b => ¬ G.Adj b a₁ ∧ G.Adj b a₂)
    let B₀₁ := B.filter (fun b => G.Adj b a₁ ∧ ¬ G.Adj b a₂)
    let B₁₁ := B.filter (fun b => G.Adj b a₁ ∧ G.Adj b a₂)
    refine ⟨a₁, ha₁, a₂, ha₂, hne12, hnot_a12, h3_le, ?_, ?_, ?_, ?_⟩
    · -- 4-way cardinality identity `B.card = B₀₀.card + B₁₀.card + B₀₁.card + B₁₁.card`
      let B_pos := B.filter (fun b => G.Adj b a₁)
      let B_neg := B.filter (fun b => ¬ G.Adj b a₁)
      have h1 : B_pos.card + B_neg.card = B.card :=
        Finset.card_filter_add_card_filter_not _
      have h_pos : (B_pos.filter (fun b => G.Adj b a₂)).card +
          (B_pos.filter (fun b => ¬ G.Adj b a₂)).card = B_pos.card :=
        Finset.card_filter_add_card_filter_not _
      have h_neg : (B_neg.filter (fun b => G.Adj b a₂)).card +
          (B_neg.filter (fun b => ¬ G.Adj b a₂)).card = B_neg.card :=
        Finset.card_filter_add_card_filter_not _
      simp only [B_pos, B_neg, Finset.filter_filter] at h1 h_pos h_neg
      change B.card = B₀₀.card + B₁₀.card + B₀₁.card + B₁₁.card
      dsimp only [B₀₀, B₁₀, B₀₁, B₁₁]
      omega
    · exact isCompletePair_crossPrivate_of_two_nonedges_of_inducedFree_cycleGraph_six
        hfree hnot_uv U ha₁ ha₂ hnot_a12
    · -- `subIndepNum G B₀₀ + 2 ≤ subIndepNum G U`
      have hsub00 : B₀₀ ⊆ U.filter (fun z => z ≠ a₁ ∧ z ≠ a₂ ∧ ¬ G.Adj a₁ z ∧ ¬ G.Adj a₂ z) := by
        intro z hz
        obtain ⟨hzB, hza₁, hza₂⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzU, _, _, huz, _⟩ := Finset.mem_filter.mp hzB
        exact Finset.mem_filter.mpr
          ⟨hzU, ⟨fun heq => hua₁ (heq ▸ huz), fun heq => hua₂ (heq ▸ huz),
            fun h => hza₁ h.symm, fun h => hza₂ h.symm⟩⟩
      exact (Nat.add_le_add_right (subIndepNum_mono hsub00) 2).trans
        (subIndepNum_add_two_le_of_common_nonneighbors_nonedge G ha₁U ha₂U hne12 hnot_a12)
    · -- `IsCompletePair G {u, a₁, a₂} B₁₁`
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hx hb₁₁
        obtain ⟨hbB, _, _⟩ := Finset.mem_filter.mp hb₁₁
        obtain ⟨_, hne_u, _, hub, _⟩ := Finset.mem_filter.mp hbB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hne_u rfl
        · exact hua₁ hub
        · exact hua₂ hub
      · intro x hx b hb₁₁
        obtain ⟨hbB, hba₁, hba₂⟩ := Finset.mem_filter.mp hb₁₁
        obtain ⟨_, _, _, hub, _⟩ := Finset.mem_filter.mp hbB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hub
        · exact hba₁.symm
        · exact hba₂.symm

/-- **Dual 3-Prism Edge-Neighborhood Anticomplete-Pair & Double-Clique-Drop Theorem**:
In any 3-prism-free graph `F` (`InducedFree (cycleGraph 6)ᶜ F`), around **any** edge `u ~_F v` and
**any** private edge `a₁ ~_F a₂` inside `A_F = U.filter (fun a => a ≠ v ∧ F.Adj u a ∧ ¬ F.Adj v a)`,
the two cross-private fibers inside `B_F = U.filter (fun b => b ≠ u ∧ F.Adj v b ∧ ¬ F.Adj u b)`:
- `B₁₀ = B_F.filter (fun b => F.Adj b a₁ ∧ ¬ F.Adj b a₂)` and
- `B₀₁ = B_F.filter (fun b => ¬ F.Adj b a₁ ∧ F.Adj b a₂)`
are **100% anticomplete in `F`** (`IsAnticompletePair F B₁₀ B₀₁`), while the common-neighbor fiber
`B₁₁ = B_F.filter (fun b => F.Adj b a₁ ∧ F.Adj b a₂)` satisfies
`subCliqueNum F B₁₁ + 2 ≤ subCliqueNum F U`. -/
theorem isAnticompletePair_crossPrivate_of_two_edges_of_inducedFree_prism
    {V : Type*} [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj]
    (hprism : InducedFree (cycleGraph 6)ᶜ F)
    {u v : V} (huv : F.Adj u v)
    (U : Finset V)
    {a₁ a₂ : V}
    (ha₁ : a₁ ∈ U.filter (fun a => a ≠ v ∧ F.Adj u a ∧ ¬ F.Adj v a))
    (ha₂ : a₂ ∈ U.filter (fun a => a ≠ v ∧ F.Adj u a ∧ ¬ F.Adj v a))
    (hadj_a12 : F.Adj a₁ a₂) :
    let B_F := U.filter (fun b => b ≠ u ∧ F.Adj v b ∧ ¬ F.Adj u b)
    let B₁₀ := B_F.filter (fun b => F.Adj b a₁ ∧ ¬ F.Adj b a₂)
    let B₀₁ := B_F.filter (fun b => ¬ F.Adj b a₁ ∧ F.Adj b a₂)
    let B₁₁ := B_F.filter (fun b => F.Adj b a₁ ∧ F.Adj b a₂)
    IsAnticompletePair F B₁₀ B₀₁ ∧ subCliqueNum F B₁₁ + 2 ≤ subCliqueNum F U := by
  classical
  intro B_F B₁₀ B₀₁ B₁₁
  have hfree_c : InducedFree (cycleGraph 6) Fᶜ := by
    have hc := (inducedFree_compl_iff (cycleGraph 6)ᶜ F).mpr hprism
    rwa [compl_compl] at hc
  have hnot_uv_c : ¬ Fᶜ.Adj u v := fun h => h.2 huv
  have hA_eq : U.filter (fun a => a ≠ v ∧ F.Adj u a ∧ ¬ F.Adj v a) =
      U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ Fᶜ.Adj u a ∧ Fᶜ.Adj v a) := by
    ext a
    simp only [Finset.mem_filter, compl_adj]
    constructor
    · rintro ⟨haU, hav, hua, hva⟩
      exact ⟨haU, (F.ne_of_adj hua).symm, hav, fun h => h.2 hua, ⟨hav.symm, hva⟩⟩
    · rintro ⟨haU, hau, hav, hn_ua, _, hva⟩
      have hua : F.Adj u a := by
        by_contra hn
        exact hn_ua ⟨hau.symm, hn⟩
      exact ⟨haU, hav, hua, hva⟩
  have hB_eq : B_F = U.filter (fun b => b ≠ u ∧ b ≠ v ∧ Fᶜ.Adj u b ∧ ¬ Fᶜ.Adj v b) := by
    ext b
    simp only [B_F, Finset.mem_filter, compl_adj]
    constructor
    · rintro ⟨hbU, hbu, hvb, hub⟩
      exact ⟨hbU, hbu, (F.ne_of_adj hvb).symm, ⟨hbu.symm, hub⟩, fun h => h.2 hvb⟩
    · rintro ⟨hbU, hbu, hbv, ⟨_, hub⟩, hn_vb⟩
      have hvb : F.Adj v b := by
        by_contra hn
        exact hn_vb ⟨hbv.symm, hn⟩
      exact ⟨hbU, hbu, hvb, hub⟩
  have ha₁_c : a₁ ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ Fᶜ.Adj u a ∧ Fᶜ.Adj v a) :=
    hA_eq ▸ ha₁
  have ha₂_c : a₂ ∈ U.filter (fun a => a ≠ u ∧ a ≠ v ∧ ¬ Fᶜ.Adj u a ∧ Fᶜ.Adj v a) :=
    hA_eq ▸ ha₂
  have hcomp_c := isCompletePair_crossPrivate_of_two_nonedges_of_inducedFree_cycleGraph_six
    hfree_c hnot_uv_c U ha₁_c ha₂_c (fun h => h.2 hadj_a12)
  dsimp only at hcomp_c
  rw [← hB_eq] at hcomp_c
  obtain ⟨ha₁U, _, _, hva₁⟩ := Finset.mem_filter.mp ha₁
  obtain ⟨ha₂U, _, _, hva₂⟩ := Finset.mem_filter.mp ha₂
  have hB01_eq : B_F.filter (fun b => ¬ Fᶜ.Adj b a₁ ∧ Fᶜ.Adj b a₂) = B₁₀ := by
    ext b
    simp only [B₁₀, Finset.mem_filter, compl_adj]
    constructor
    · rintro ⟨hbB, hn1, _, h2⟩
      have hvb : F.Adj v b := (Finset.mem_filter.mp hbB).2.2.1
      have hne1 : b ≠ a₁ := fun heq => hva₁ (heq ▸ hvb)
      have h1 : F.Adj b a₁ := by by_contra hn; exact hn1 ⟨hne1, hn⟩
      exact ⟨hbB, h1, h2⟩
    · rintro ⟨hbB, h1, h2⟩
      have hvb : F.Adj v b := (Finset.mem_filter.mp hbB).2.2.1
      have hne2 : b ≠ a₂ := fun heq => hva₂ (heq ▸ hvb)
      exact ⟨hbB, fun h => h.2 h1, ⟨hne2, h2⟩⟩
  have hB10_eq : B_F.filter (fun b => Fᶜ.Adj b a₁ ∧ ¬ Fᶜ.Adj b a₂) = B₀₁ := by
    ext b
    simp only [B₀₁, Finset.mem_filter, compl_adj]
    constructor
    · rintro ⟨hbB, ⟨_, h1⟩, hn2⟩
      have hvb : F.Adj v b := (Finset.mem_filter.mp hbB).2.2.1
      have hne2 : b ≠ a₂ := fun heq => hva₂ (heq ▸ hvb)
      have h2 : F.Adj b a₂ := by by_contra hn; exact hn2 ⟨hne2, hn⟩
      exact ⟨hbB, h1, h2⟩
    · rintro ⟨hbB, h1, h2⟩
      have hvb : F.Adj v b := (Finset.mem_filter.mp hbB).2.2.1
      have hne1 : b ≠ a₁ := fun heq => hva₁ (heq ▸ hvb)
      exact ⟨hbB, ⟨hne1, h1⟩, fun h => h.2 h2⟩
  rw [hB01_eq, hB10_eq, isCompletePair_compl_iff] at hcomp_c
  refine ⟨hcomp_c, ?_⟩
  have hsub11 : B₁₁ ⊆ U.filter (fun z => F.Adj z a₁ ∧ F.Adj z a₂) := by
    intro b hb
    obtain ⟨hbB, h1, h2⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.filter_subset _ U hbB, h1, h2⟩
  exact (Nat.add_le_add_right (subCliqueNum_mono hsub11) 2).trans
    (subCliqueNum_add_two_le_of_common_neighbors_edge F ha₁U ha₂U hadj_a12)

/-! ## Part 2: Induced-`P_3` + Non-Neighbor Hub Complete-Pair Theorem -/

/-- Around **any** induced `P_3` `(v₀ ~ v₁ ~ v₂, v₀ ≁ v₂)` and **any** common non-neighbor `y`
(`¬ G.Adj y v₀`, `¬ G.Adj y v₁`, `¬ G.Adj y v₂`) in a single-forbidden `C_6`-free graph `G`, the
two private `y`-neighborhood wings at `v₀` and `v₂` form an exact complete pair. -/
theorem isCompletePair_p3_nonneighbor_wings_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {v₀ v₁ v₂ y : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h02 : ¬ G.Adj v₀ v₂)
    (hy0 : ¬ G.Adj y v₀) (hy1 : ¬ G.Adj y v₁) (hy2 : ¬ G.Adj y v₂)
    (U : Finset V) :
    let Q : Finset V := {v₀, v₁, v₂, y}
    let X₀ := U.filter (fun z =>
      z ∉ Q ∧ G.Adj z v₀ ∧ G.Adj z y ∧ ¬ G.Adj z v₁ ∧ ¬ G.Adj z v₂)
    let X₂ := U.filter (fun x =>
      x ∉ Q ∧ G.Adj x v₂ ∧ G.Adj x y ∧ ¬ G.Adj x v₀ ∧ ¬ G.Adj x v₁)
    IsCompletePair G X₀ X₂ := by
  intro Q X₀ X₂
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz₀ hz₂
    exact (Finset.mem_filter.mp hz₂).2.2.2.2.1 (Finset.mem_filter.mp hz₀).2.2.1
  · intro z hz₀ x hx₂
    by_contra hnot_zx
    obtain ⟨_, _, hzv₀, hzy, hzv₁, hzv₂⟩ := Finset.mem_filter.mp hz₀
    obtain ⟨_, _, hxv₂, hxy, hxv₀, hxv₁⟩ := Finset.mem_filter.mp hx₂
    let w : Fin 6 → V
      | ⟨0, _⟩ => v₀
      | ⟨1, _⟩ => v₁
      | ⟨2, _⟩ => v₂
      | ⟨3, _⟩ => x
      | ⟨4, _⟩ => y
      | ⟨5, _⟩ => z
    have emb : cycleGraph 6 ↪g G := embedding_cycleGraph_six_of_spec w (by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals
        try (exfalso; revert hij; decide)
      · -- (0, 1): v₀, v₁ -> True
        simpa [w] using h01
      · -- (0, 2): v₀, v₂ -> False
        simpa [w] using h02
      · -- (0, 3): v₀, x -> False
        simpa [w, adj_comm G] using hxv₀
      · -- (0, 4): v₀, y -> False
        simpa [w, adj_comm G] using hy0
      · -- (0, 5): v₀, z -> True
        simpa [w, adj_comm G] using hzv₀
      · -- (1, 2): v₁, v₂ -> True
        simpa [w] using h12
      · -- (1, 3): v₁, x -> False
        simpa [w, adj_comm G] using hxv₁
      · -- (1, 4): v₁, y -> False
        simpa [w, adj_comm G] using hy1
      · -- (1, 5): v₁, z -> False
        simpa [w, adj_comm G] using hzv₁
      · -- (2, 3): v₂, x -> True
        simpa [w, adj_comm G] using hxv₂
      · -- (2, 4): v₂, y -> False
        simpa [w, adj_comm G] using hy2
      · -- (2, 5): v₂, z -> False
        simpa [w, adj_comm G] using hzv₂
      · -- (3, 4): x, y -> True
        simpa [w] using hxy
      · -- (3, 5): x, z -> False
        simpa [w, adj_comm G] using hnot_zx
      · -- (4, 5): y, z -> True
        simpa [w, adj_comm G] using hzy)
    exact hfree.false emb

/-! ## Part 3: Co-Sparse Edge-Density Clique Extraction & High-Non-Degree Pivot Dichotomy -/

/-- **Forced `(4 * ε)`-Co-Sparsity & Clique Extraction from Bucić–Fox–Pham Edge-Density Restriction**:
On any core `U` with `subIndepNum G U ≤ a` and any subset `S ⊆ U` satisfying `0 < ε`,
`8 * ε * (a : ℝ) ≤ 1`, `4 * a < S.card`, and `IsEdgeDensityRestricted G ε S`, Markov degree pruning
eliminates the sparse branch, produces a `(4 * ε)`-co-sparse subset `S' ⊆ S` with
`(S.card : ℝ) < 2 * (S'.card : ℝ)`, and extracts an explicit **clique** `C ⊆ S'` of size
`min ((S.card : ℝ) / 2) (1 / (8 * ε)) ≤ (C.card : ℝ)`. -/
theorem coSparse_and_clique_of_isEdgeDensityRestricted_of_subIndepNum_le
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U S : Finset V} (hSU : S ⊆ U) {a : ℕ} (hα : subIndepNum G U ≤ a)
    {ε : ℝ} (hε : 0 < ε) (h8εa : 8 * ε * (a : ℝ) ≤ 1) (h4aS : 4 * a < S.card)
    (hed : IsEdgeDensityRestricted G ε S) :
    ∃ S' ⊆ S,
      (S.card : ℝ) < 2 * (S'.card : ℝ) ∧
      (∀ u ∈ S', ((S'.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ) <
        (4 * ε) * (S'.card : ℝ)) ∧
      ∃ C ⊆ S', G.IsClique (C : Set V) ∧
        min ((S.card : ℝ) / 2) (1 / (8 * ε)) ≤ (C.card : ℝ) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨S', hS'_sub, hS_lt_2S', hrest'⟩ :=
    exists_isRestrictedSubgraph_of_isEdgeDensityRestricted G hε hS_ne hed
  have hS_lt_nat : S.card < 2 * S'.card := by exact_mod_cast hS_lt_2S'
  have h2a_lt_S' : 2 * a < S'.card := by omega
  have h2_4ε_a : 2 * (4 * ε) * (a : ℝ) ≤ 1 := by linarith
  obtain ⟨hco, C, hCS', hC_cl, hmin'⟩ :=
    coSparse_and_clique_of_isRestrictedSubgraph_of_subIndepNum_le G
      (hS'_sub.trans hSU) hα (by positivity : 0 < 4 * ε) h2_4ε_a h2a_lt_S' hrest'
  refine ⟨S', hS'_sub, hS_lt_2S', hco, C, hCS', hC_cl, ?_⟩
  have hmin_le : min ((S.card : ℝ) / 2) (1 / (8 * ε)) ≤
      min (S'.card : ℝ) (1 / (2 * (4 * ε))) := by
    refine min_le_min (by linarith) ?_
    rw [show 2 * (4 * ε) = 8 * ε by ring]
  exact hmin_le.trans hmin'

/-- **Unconditional Co-Sparse Edge-Density Clique Extraction**:
Whenever a nonempty vertex subset `U` has fewer than `ε * |U|²` ordered non-adjacent distinct pairs
(`0 < ε`), Markov degree pruning + greedy co-sparse clique extraction yields a clique `C ⊆ U` of
size `min (|U| / 2) (1 / (8 * ε)) ≤ |C|`. -/
theorem exists_clique_of_nonedge_sum_lt
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hU : U.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hsum : (∑ u ∈ U, ((U.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ)) <
      ε * ((U.card : ℝ) ^ 2)) :
    ∃ C ⊆ U, G.IsClique (C : Set V) ∧
      min ((U.card : ℝ) / 2) (1 / (8 * ε)) ≤ (C.card : ℝ) := by
  obtain ⟨S', hS'_sub, hU_lt_2S', hdeg'⟩ :=
    exists_low_degree_subset_of_sum_lt (fun u v => u ≠ v ∧ ¬ G.Adj u v) hε hU hsum
  have hU_lt_nat : U.card < 2 * S'.card := by exact_mod_cast hU_lt_2S'
  have hU_pos : 0 < U.card := hU.card_pos
  have hS'_pos_nat : 0 < S'.card := by omega
  have hS'_pos : (0 : ℝ) < (S'.card : ℝ) := Nat.cast_pos.mpr hS'_pos_nat
  let D : ℕ := Nat.floor ((4 * ε) * (S'.card : ℝ)) + 1
  have hD_ge1 : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hD_le : (D : ℝ) ≤ (4 * ε) * (S'.card : ℝ) + 1 := by
    dsimp only [D]
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (4 * ε) * (S'.card : ℝ))]
  have hlt_D : ∀ u ∈ S', (S'.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card < D :=
    fun u hu => Nat.lt_succ_of_le (Nat.le_floor (hdeg' u hu).le)
  obtain ⟨C, hCS', hC_cl, hSC⟩ := exists_clique_subset_of_nondeg_lt G S' hD_ge1 hlt_D
  refine ⟨C, hCS'.trans hS'_sub, hC_cl, ?_⟩
  have hSC_r : (S'.card : ℝ) ≤ (C.card : ℝ) * (D : ℝ) := by exact_mod_cast hSC
  have hmin' : min (S'.card : ℝ) (1 / (8 * ε)) ≤ (C.card : ℝ) := by
    by_cases hlt1 : (4 * ε) * (S'.card : ℝ) < 1
    · have hfl0 : Nat.floor ((4 * ε) * (S'.card : ℝ)) = 0 := (Nat.floor_eq_zero).mpr hlt1
      have hD1 : D = 1 := by dsimp only [D]; omega
      rw [hD1, Nat.cast_one, mul_one] at hSC_r
      exact (min_le_left _ _).trans hSC_r
    · have hge1 : 1 ≤ (4 * ε) * (S'.card : ℝ) := not_lt.mp hlt1
      have hD_2 : (D : ℝ) ≤ 2 * ((4 * ε) * (S'.card : ℝ)) := by linarith
      have hmul : (S'.card : ℝ) ≤ (C.card : ℝ) * (2 * ((4 * ε) * (S'.card : ℝ))) :=
        hSC_r.trans (mul_le_mul_of_nonneg_left hD_2 (Nat.cast_nonneg _))
      have hdiv : 1 / (8 * ε) ≤ (C.card : ℝ) := by
        rw [div_le_iff₀ (by positivity : 0 < 8 * ε)]
        nlinarith
      exact (min_le_right _ _).trans hdiv
  exact (min_le_min (by linarith) le_rfl).trans hmin'

/-- **Co-Sparse Clique vs. High-Non-Degree Pivot Dichotomy**:
For every graph `G`, nonempty finite subset `U`, and threshold `0 < ε`:
1. **Either** `U` is `ε`-co-sparse in edge density and contains an explicit clique `C ⊆ U` of size
   `min (|U| / 2) (1 / (8 * ε)) ≤ |C|`,
2. **Or** `U` contains a pivot `u ∈ U` whose non-neighborhood
   `M_u = U.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)` has size `ε * |U| ≤ |M_u|`, and **either** `M_u`
   itself is a clique in `G` (giving `ε * |U| ≤ subCliqueNum G U`) **or** `M_u` contains a non-edge
   `v₁ ≁ v₂` forming a 3-element independent set `{u, v₁, v₂} ⊆ U` (`3 ≤ subIndepNum G U`). -/
theorem coSparse_clique_or_high_nondeg_dichotomy
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hU : U.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (∃ C ⊆ U, G.IsClique (C : Set V) ∧
      min ((U.card : ℝ) / 2) (1 / (8 * ε)) ≤ (C.card : ℝ)) ∨
    (∃ u ∈ U,
      ε * (U.card : ℝ) ≤ ((U.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ) ∧
      ((G.IsClique ((U.filter (fun v => u ≠ v ∧ ¬ G.Adj u v) : Finset V) : Set V) ∧
        ε * (U.card : ℝ) ≤ (subCliqueNum G U : ℝ)) ∨
       (∃ v₁ ∈ U, ∃ v₂ ∈ U,
        u ≠ v₁ ∧ u ≠ v₂ ∧ v₁ ≠ v₂ ∧ ¬ G.Adj u v₁ ∧ ¬ G.Adj u v₂ ∧ ¬ G.Adj v₁ v₂ ∧
        3 ≤ subIndepNum G U))) := by
  by_cases hsum : (∑ u ∈ U, ((U.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ)) <
      ε * ((U.card : ℝ) ^ 2)
  · exact Or.inl (exists_clique_of_nonedge_sum_lt G hU hε hsum)
  · right
    have hex_u : ∃ u ∈ U,
        ε * (U.card : ℝ) ≤ ((U.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ) := by
      by_contra hno
      push Not at hno
      have hlt : (∑ u ∈ U, ((U.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card : ℝ)) <
          ∑ _u ∈ U, (ε * (U.card : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hU hno
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      exact hsum (by linarith)
    obtain ⟨u, huU, hu_deg⟩ := hex_u
    let M_u := U.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)
    refine ⟨u, huU, hu_deg, ?_⟩
    by_cases hclM : G.IsClique (M_u : Set V)
    · left
      have hle : (M_u.card : ℝ) ≤ (subCliqueNum G U : ℝ) := by
        exact_mod_cast card_le_subCliqueNum_of_subset (Finset.filter_subset _ U) hclM
      exact ⟨hclM, hu_deg.trans hle⟩
    · right
      have hex_pair : ∃ v₁ ∈ M_u, ∃ v₂ ∈ M_u, v₁ ≠ v₂ ∧ ¬ G.Adj v₁ v₂ := by
        by_contra hno
        apply hclM
        intro x hx y hy hxy
        by_contra hnot_xy
        exact hno ⟨x, hx, y, hy, hxy, hnot_xy⟩
      obtain ⟨v₁, hv₁M, v₂, hv₂M, hne12, hnot12⟩ := hex_pair
      obtain ⟨hv₁U, huv₁, hnot_uv₁⟩ := Finset.mem_filter.mp hv₁M
      obtain ⟨hv₂U, huv₂, hnot_uv₂⟩ := Finset.mem_filter.mp hv₂M
      have hu_not_pair : u ∉ ({v₁, v₂} : Finset V) := by simp [huv₁, huv₂]
      have hI3_U : ({u, v₁, v₂} : Finset V) ⊆ U :=
        Finset.insert_subset_iff.mpr ⟨huU,
          Finset.insert_subset_iff.mpr ⟨hv₁U, Finset.singleton_subset_iff.mpr hv₂U⟩⟩
      have hI3_ind : G.IsIndepSet (({u, v₁, v₂} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact hnot_uv₁
        · exact hnot_uv₂
        · exact fun h => hnot_uv₁ h.symm
        · exact (hxy rfl).elim
        · exact hnot12
        · exact fun h => hnot_uv₂ h.symm
        · exact fun h => hnot12 h.symm
        · exact (hxy rfl).elim
      have h3_le : 3 ≤ subIndepNum G U := by
        have hle := card_le_subIndepNum_of_subset hI3_U hI3_ind
        rw [Finset.card_insert_of_notMem hu_not_pair, Finset.card_pair hne12] at hle
        exact hle
      exact ⟨v₁, hv₁U, v₂, hv₂U, huv₁, huv₂, hne12, hnot_uv₁, hnot_uv₂, hnot12, h3_le⟩

/-! ## Part 4: Exact Two-Way (`↔`) Primal Clique & Dual 3-Prism Core Characterizations -/

/-- `induceFinGraph G Finset.univ` is induced-`K`-free if and only if `G` is induced-`K`-free. -/
theorem inducedFree_induceFinGraph_univ_iff {U_K : Type*} (K : SimpleGraph U_K)
    {m : ℕ} (G : SimpleGraph (Fin m)) :
    InducedFree K (induceFinGraph G (Finset.univ : Finset (Fin m))) ↔ InducedFree K G := by
  constructor
  · intro h
    refine ⟨fun φ => ?_⟩
    let e := induceFinEquiv (Finset.univ : Finset (Fin m))
    let ψ : K ↪g induceFinGraph G (Finset.univ : Finset (Fin m)) :=
      { toFun := fun x => e.symm ⟨φ x, Finset.mem_univ _⟩
        inj' := fun x y hxy =>
          φ.injective (congr_arg Subtype.val (e.symm.injective hxy))
        map_rel_iff' := by
          intro x y
          change G.Adj (e (e.symm ⟨φ x, Finset.mem_univ _⟩)).1
            (e (e.symm ⟨φ y, Finset.mem_univ _⟩)).1 ↔ K.Adj x y
          simp only [Equiv.apply_symm_apply]
          exact φ.map_rel_iff }
    exact h.false ψ
  · exact fun h => inducedFree_induceFinGraph h Finset.univ

/-- **Exact Primal Clique-Extraction Equivalence (`↔`) for `HasErdosHajnalProperty (cycleGraph 6)`**:
Single-forbidden `C_6` satisfies the Erdős–Hajnal conjecture **if and only if** there exist
exponents `0 < δ < c₀` (`δ < 1 / 2`) and a vertex threshold `M₀ : ℕ` such that every `m`-vertex
single-forbidden `C_6`-free graph `H` (`M₀ ≤ m`) with `(H.indepNum : ℝ) ≤ (m : ℝ) ^ δ`, no
`(1 / 8)`-linear pure pair, and induced copies of `P_4`, `2K_2`, and `C_4` contains a **clique** of
size at least `(m : ℝ) ^ c₀`. -/
theorem hasErdosHajnalProperty_cycleGraph_six_iff_twoK2_and_c4_clique_core :
    HasErdosHajnalProperty (cycleGraph 6) ↔
    ∃ δ c₀ : ℝ, 0 < δ ∧ δ < c₀ ∧ δ < 1 / 2 ∧ ∃ M₀ : ℕ,
      ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        M₀ ≤ m →
        InducedFree (cycleGraph 6) H →
        (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
        (¬ ∃ A B : Finset (Fin m),
          m ≤ 8 * A.card ∧ m ≤ 8 * B.card ∧ IsPurePair H A B) →
        HasInducedP4 H (Finset.univ : Finset (Fin m)) →
        HasInducedTwoK2 H (Finset.univ : Finset (Fin m)) →
        ¬ InducedFree (cycleGraph 4) H →
        (m : ℝ) ^ c₀ ≤ (H.cliqueNum : ℝ) := by
  constructor
  · rintro ⟨c, hc, heh⟩
    let δ : ℝ := min (c / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt_c : δ < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨δ, c, hδ_pos, hδ_lt_c, hδ_lt_half, 2, ?_⟩
    intro m H _ hm_ge2 hfree hind _ _ _ _
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hind_lt : (H.indepNum : ℝ) < (m : ℝ) ^ c :=
      lt_of_le_of_lt hind (Real.rpow_lt_rpow_of_exponent_lt hm_gt1 hδ_lt_c)
    have hhom : (m : ℝ) ^ c ≤ (homogNum H : ℝ) := heh m H hfree
    have hmax : (homogNum H : ℝ) = max (H.cliqueNum : ℝ) (H.indepNum : ℝ) := by
      unfold homogNum
      exact_mod_cast rfl
    rw [hmax] at hhom
    rcases le_max_iff.mp hhom with hcl | hind_ge
    · exact hcl
    · linarith
  · rintro ⟨δ, c₀, hδ_pos, hδ_lt_c, hδ_lt_half, M₀, hcore⟩
    have hc₀_pos : 0 < c₀ := lt_trans hδ_pos hδ_lt_c
    refine hasErdosHajnalProperty_cycleGraph_six_of_twoK2_and_c4_core
      hδ_pos hδ_lt_half hc₀_pos (M₀ := M₀) ?_
    intro m H _ hm hfree hind hnopure hp4 h2k2 hc4
    exact (hcore m H hm hfree hind hnopure hp4 h2k2 hc4).trans
      (by exact_mod_cast le_max_left H.cliqueNum H.indepNum)

/-- **Exact Dual 3-Prism Subpolynomial-Clique Equivalence (`↔`) for `HasErdosHajnalProperty (cycleGraph 6)`**:
Single-forbidden `C_6` (and simultaneously its complement `(cycleGraph 6)ᶜ`, the 3-prism) satisfies
the Erdős–Hajnal conjecture **if and only if** there exist `0 < δ < c₀` (`δ < 1 / 2`) and `M₀ : ℕ`
such that every `m`-vertex **3-prism-free** graph `F` (`M₀ ≤ m`, `InducedFree (cycleGraph 6)ᶜ F`)
with `(F.cliqueNum : ℝ) ≤ (m : ℝ) ^ δ`, no `(1 / 8)`-linear pure pair, and induced copies of `P_4`,
`2K_2`, and `C_4` contains an **independent set** of size at least `(m : ℝ) ^ c₀`. -/
theorem hasErdosHajnalProperty_cycleGraph_six_iff_prism_subpolynomialClique_core :
    HasErdosHajnalProperty (cycleGraph 6) ↔
    ∃ δ c₀ : ℝ, 0 < δ ∧ δ < c₀ ∧ δ < 1 / 2 ∧ ∃ M₀ : ℕ,
      ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj],
        M₀ ≤ m →
        InducedFree (cycleGraph 6)ᶜ F →
        (F.cliqueNum : ℝ) ≤ (m : ℝ) ^ δ →
        (¬ ∃ A B : Finset (Fin m),
          m ≤ 8 * A.card ∧ m ≤ 8 * B.card ∧ IsPurePair F A B) →
        HasInducedP4 F (Finset.univ : Finset (Fin m)) →
        HasInducedTwoK2 F (Finset.univ : Finset (Fin m)) →
        ¬ InducedFree (cycleGraph 4) F →
        (m : ℝ) ^ c₀ ≤ (F.indepNum : ℝ) := by
  rw [hasErdosHajnalProperty_cycleGraph_six_iff_twoK2_and_c4_clique_core]
  constructor
  · rintro ⟨δ, c₀, hδ_pos, hδ_lt_c, hδ_lt_half, M₀, hcoreH⟩
    refine ⟨δ, c₀, hδ_pos, hδ_lt_c, hδ_lt_half, M₀, ?_⟩
    intro m F _ hm hprism hclF hnopureF hp4F h2k2F hc4F
    classical
    have hfreeHc : InducedFree (cycleGraph 6) Fᶜ := by
      have hc := (inducedFree_compl_iff (cycleGraph 6)ᶜ F).mpr hprism
      rwa [compl_compl] at hc
    have hindHc : (Fᶜ.indepNum : ℝ) ≤ (m : ℝ) ^ δ := by
      rwa [indepNum_compl]
    have hnopureHc : ¬ ∃ A B : Finset (Fin m),
        m ≤ 8 * A.card ∧ m ≤ 8 * B.card ∧ IsPurePair Fᶜ A B := by
      rintro ⟨A, B, hA, hB, hp⟩
      exact hnopureF ⟨A, B, hA, hB, (isPurePair_compl_iff F A B).mp hp⟩
    have hp4Hc : HasInducedP4 Fᶜ (Finset.univ : Finset (Fin m)) :=
      (hasInducedP4_compl_iff F Finset.univ).mpr hp4F
    have h2k2Hc : HasInducedTwoK2 Fᶜ (Finset.univ : Finset (Fin m)) := by
      rw [hasInducedTwoK2_compl_iff_not_inducedFree_cycleGraph_four,
        inducedFree_induceFinGraph_univ_iff]
      exact hc4F
    have hc4Hc : ¬ InducedFree (cycleGraph 4) Fᶜ := by
      have h := hasInducedTwoK2_compl_iff_not_inducedFree_cycleGraph_four
        Fᶜ (Finset.univ : Finset (Fin m))
      rw [compl_compl, inducedFree_induceFinGraph_univ_iff] at h
      exact h.mp h2k2F
    have hres := hcoreH m Fᶜ hm hfreeHc hindHc hnopureHc hp4Hc h2k2Hc hc4Hc
    rwa [cliqueNum_compl] at hres
  · rintro ⟨δ, c₀, hδ_pos, hδ_lt_c, hδ_lt_half, M₀, hcoreF⟩
    refine ⟨δ, c₀, hδ_pos, hδ_lt_c, hδ_lt_half, M₀, ?_⟩
    intro m H _ hm hfreeH hindH hnopureH hp4H h2k2H hc4H
    classical
    have hprismHc : InducedFree (cycleGraph 6)ᶜ Hᶜ :=
      (inducedFree_compl_iff (cycleGraph 6) H).mpr hfreeH
    have hclHc : (Hᶜ.cliqueNum : ℝ) ≤ (m : ℝ) ^ δ := by
      rwa [cliqueNum_compl]
    have hnopureHc : ¬ ∃ A B : Finset (Fin m),
        m ≤ 8 * A.card ∧ m ≤ 8 * B.card ∧ IsPurePair Hᶜ A B := by
      rintro ⟨A, B, hA, hB, hp⟩
      exact hnopureH ⟨A, B, hA, hB, (isPurePair_compl_iff H A B).mp hp⟩
    have hp4Hc : HasInducedP4 Hᶜ (Finset.univ : Finset (Fin m)) :=
      (hasInducedP4_compl_iff H Finset.univ).mpr hp4H
    have h2k2Hc : HasInducedTwoK2 Hᶜ (Finset.univ : Finset (Fin m)) := by
      rw [hasInducedTwoK2_compl_iff_not_inducedFree_cycleGraph_four,
        inducedFree_induceFinGraph_univ_iff]
      exact hc4H
    have hc4Hc : ¬ InducedFree (cycleGraph 4) Hᶜ := by
      have h := hasInducedTwoK2_compl_iff_not_inducedFree_cycleGraph_four
        Hᶜ (Finset.univ : Finset (Fin m))
      rw [compl_compl, inducedFree_induceFinGraph_univ_iff] at h
      exact h.mp h2k2H
    have hres := hcoreF m Hᶜ hm hprismHc hclHc hnopureHc hp4Hc h2k2Hc hc4Hc
    rwa [indepNum_compl] at hres

/-! ## Part 5: Explicit 6-Vertex Dual Satisfiability Witness (`3K_2` and Octahedron `K_{2,2,2}`) -/

/-- The 6-vertex 3-matching graph `3K_2` on `Fin 6`, with disjoint edges `{0, 1}`, `{2, 3}`, `{4, 5}`. -/
def threeK2Graph : SimpleGraph (Fin 6) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      subst h1 <;> revert h2 <;> decide⟩

instance instDecidableRelThreeK2GraphAdj : DecidableRel threeK2Graph.Adj :=
  fun i j => inferInstanceAs (Decidable (
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)))

/-- Explicit 6-vertex dual satisfiability witness: `threeK2Graph` (`3K_2`) is 3-prism-free and
contains an induced `2K_2`, while its complement `threeK2Graphᶜ` (the octahedron `K_{2,2,2}`) is
single-forbidden `C_6`-free and contains an induced `C_4`. -/
theorem threeK2Graph_and_octahedron_satisfiability_witness :
    InducedFree (cycleGraph 6)ᶜ threeK2Graph ∧
    InducedFree (cycleGraph 6) threeK2Graphᶜ ∧
    HasInducedTwoK2 threeK2Graph (Finset.univ : Finset (Fin 6)) ∧
    ¬ InducedFree (cycleGraph 4) threeK2Graphᶜ := by
  have hprism : InducedFree (cycleGraph 6)ᶜ threeK2Graph := by
    refine ⟨fun emb => ?_⟩
    have huniq : ∀ u v w : Fin 6, threeK2Graph.Adj u v → threeK2Graph.Adj u w → v = w := by decide
    have h02 : threeK2Graph.Adj (emb 0) (emb 2) := emb.map_rel_iff.mpr (by decide)
    have h03 : threeK2Graph.Adj (emb 0) (emb 3) := emb.map_rel_iff.mpr (by decide)
    have h23 : (2 : Fin 6) = 3 := emb.injective (huniq (emb 0) (emb 2) (emb 3) h02 h03)
    exact (by decide : (2 : Fin 6) ≠ 3) h23
  have hfree_oct : InducedFree (cycleGraph 6) threeK2Graphᶜ := by
    have hc := (inducedFree_compl_iff (cycleGraph 6)ᶜ threeK2Graph).mpr hprism
    rwa [compl_compl] at hc
  have h2k2 : HasInducedTwoK2 threeK2Graph (Finset.univ : Finset (Fin 6)) :=
    ⟨0, by simp, 1, by simp, 2, by simp, 3, by simp,
     by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hc4_oct : ¬ InducedFree (cycleGraph 4) threeK2Graphᶜ := by
    have h := hasInducedTwoK2_compl_iff_not_inducedFree_cycleGraph_four
      threeK2Graphᶜ (Finset.univ : Finset (Fin 6))
    rw [compl_compl, inducedFree_induceFinGraph_univ_iff] at h
    exact h.mp h2k2
  exact ⟨hprism, hfree_oct, h2k2, hc4_oct⟩

/-! ## Part 6: Arbitrary-Constant-Scale `(1 / K)` Pure-Pair Elimination & Complete-Pair Tree Engine -/

/-- **Arbitrary-Ratio Complete-Pair Tree Polynomial Clique Engine**:
Let `K ≥ 2`, `M₁ ≥ 1`, and `γ > 0`, and set `c = min γ (Real.log 2 / Real.log K)`. If every subset
`W ⊆ U₀` of size `M₁ ≤ W.card` either already satisfies `(W.card : ℝ) ^ γ ≤ (subCliqueNum G W : ℝ)`
or contains a `(1 / K)`-linear complete pair (`W.card ≤ K * X.card`, `W.card ≤ K * Y.card`,
`IsCompletePair G X Y`), then every nonempty `W ⊆ U₀` satisfies
`(W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subCliqueNum G W : ℝ)`. -/
theorem subCliqueNum_rpow_of_completePair_or_clique_dichotomy
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {K M₁ : ℕ} (hK : 2 ≤ K) (hM₁ : 1 ≤ M₁) {γ : ℝ} (hγ : 0 < γ)
    {U₀ : Finset V}
    (hdich : ∀ W ⊆ U₀, M₁ ≤ W.card →
      (W.card : ℝ) ^ γ ≤ (subCliqueNum G W : ℝ) ∨
      ∃ X ⊆ W, ∃ Y ⊆ W, W.card ≤ K * X.card ∧ W.card ≤ K * Y.card ∧ IsCompletePair G X Y) :
    let c : ℝ := min γ (Real.log 2 / Real.log (K : ℝ))
    ∀ {W : Finset V}, W ⊆ U₀ → W.Nonempty →
      (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subCliqueNum G W : ℝ) := by
  intro c
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  have hc_pos : 0 < c := lt_min hγ (div_pos (Real.log_pos (by norm_num)) hlogK_pos)
  have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
  have hM₁c_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) ^ c := Real.one_le_rpow hM₁_ge1 hc_pos.le
  have hKc_le2 : (K : ℝ) ^ c ≤ 2 := by
    calc
      (K : ℝ) ^ c ≤ (K : ℝ) ^ (Real.log 2 / Real.log (K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hK_gt1.le (min_le_right _ _)
      _ = 2 := by
        rw [Real.rpow_def_of_pos (by positivity),
          mul_div_cancel₀ _ hlogK_pos.ne', Real.exp_log (by norm_num)]
  have hmain : ∀ (k : ℕ) (W : Finset V), W.card = k → W ⊆ U₀ → W.Nonempty →
      (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subCliqueNum G W : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro W hw hWU₀ hW_ne
      by_cases hlarge : M₁ ≤ W.card
      · rcases hdich W hWU₀ hlarge with hcl_base | ⟨X, hXW, Y, hYW, hWX, hWY, hcomp⟩
        · have hW_ge1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_ne.card_pos
          calc
            (W.card : ℝ) ^ c ≤ (W.card : ℝ) ^ γ :=
              Real.rpow_le_rpow_of_exponent_le hW_ge1 (min_le_left _ _)
            _ ≤ (subCliqueNum G W : ℝ) := hcl_base
            _ ≤ (M₁ : ℝ) ^ c * (subCliqueNum G W : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (subCliqueNum G W)]
        · have hW_pos : 0 < W.card := hW_ne.card_pos
          have hX_pos : 0 < X.card := by
            by_contra h0; have hx0 : X.card = 0 := by omega
            rw [hx0, mul_zero] at hWX; omega
          have hY_pos : 0 < Y.card := by
            by_contra h0; have hy0 : Y.card = 0 := by omega
            rw [hy0, mul_zero] at hWY; omega
          have hXY_sum : X.card + Y.card ≤ W.card := by
            rw [← Finset.card_union_of_disjoint hcomp.1]
            exact Finset.card_le_card (Finset.union_subset hXW hYW)
          have hX_lt : X.card < k := by omega
          have hY_lt : Y.card < k := by omega
          have ihX := ih X.card hX_lt X rfl (hXW.trans hWU₀) (Finset.card_pos.mp hX_pos)
          have ihY := ih Y.card hY_lt Y rfl (hYW.trans hWU₀) (Finset.card_pos.mp hY_pos)
          have hsup : subCliqueNum G X + subCliqueNum G Y ≤ subCliqueNum G W := by
            obtain ⟨CX, hCX, hCX_cl, hCX_eq⟩ := exists_isClique_card_eq_subCliqueNum G X
            obtain ⟨CY, hCY, hCY_cl, hCY_eq⟩ := exists_isClique_card_eq_subCliqueNum G Y
            have hdisj_C : Disjoint CX CY := hcomp.1.mono hCX hCY
            have hunion_W : CX ∪ CY ⊆ W :=
              Finset.union_subset (hCX.trans hXW) (hCY.trans hYW)
            have hunion_cl : G.IsClique ((CX ∪ CY : Finset V) : Set V) := by
              intro u₁ hu₁ u₂ hu₂ hne12
              simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu₁ hu₂
              rcases hu₁ with hu₁X | hu₁Y <;> rcases hu₂ with hu₂X | hu₂Y
              · exact hCX_cl hu₁X hu₂X hne12
              · exact hcomp.2 u₁ (hCX hu₁X) u₂ (hCY hu₂Y)
              · exact (hcomp.2 u₂ (hCX hu₂X) u₁ (hCY hu₁Y)).symm
              · exact hCY_cl hu₁Y hu₂Y hne12
            have hle := card_le_subCliqueNum_of_subset hunion_W hunion_cl
            rwa [Finset.card_union_of_disjoint hdisj_C, hCX_eq, hCY_eq] at hle
          have hsup_r :
              (subCliqueNum G X : ℝ) + (subCliqueNum G Y : ℝ) ≤ (subCliqueNum G W : ℝ) := by
            exact_mod_cast hsup
          have hWc_le_KX : (W.card : ℝ) ^ c ≤ (K : ℝ) ^ c * (X.card : ℝ) ^ c := by
            have hr : (W.card : ℝ) ≤ (K : ℝ) * (X.card : ℝ) := by exact_mod_cast hWX
            calc
              (W.card : ℝ) ^ c ≤ ((K : ℝ) * (X.card : ℝ)) ^ c :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hr hc_pos.le
              _ = (K : ℝ) ^ c * (X.card : ℝ) ^ c :=
                Real.mul_rpow (Nat.cast_nonneg K) (Nat.cast_nonneg X.card)
          have hWc_le_KY : (W.card : ℝ) ^ c ≤ (K : ℝ) ^ c * (Y.card : ℝ) ^ c := by
            have hr : (W.card : ℝ) ≤ (K : ℝ) * (Y.card : ℝ) := by exact_mod_cast hWY
            calc
              (W.card : ℝ) ^ c ≤ ((K : ℝ) * (Y.card : ℝ)) ^ c :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hr hc_pos.le
              _ = (K : ℝ) ^ c * (Y.card : ℝ) ^ c :=
                Real.mul_rpow (Nat.cast_nonneg K) (Nat.cast_nonneg Y.card)
          have h2Wc : 2 * (W.card : ℝ) ^ c ≤
              (K : ℝ) ^ c * ((X.card : ℝ) ^ c + (Y.card : ℝ) ^ c) := by linarith
          have hsum_ge : (W.card : ℝ) ^ c ≤ (X.card : ℝ) ^ c + (Y.card : ℝ) ^ c := by
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg X.card) c,
              Real.rpow_nonneg (Nat.cast_nonneg Y.card) c]
          calc
            (W.card : ℝ) ^ c ≤ (X.card : ℝ) ^ c + (Y.card : ℝ) ^ c := hsum_ge
            _ ≤ (M₁ : ℝ) ^ c * (subCliqueNum G X : ℝ) + (M₁ : ℝ) ^ c * (subCliqueNum G Y : ℝ) :=
              add_le_add ihX ihY
            _ = (M₁ : ℝ) ^ c * ((subCliqueNum G X : ℝ) + (subCliqueNum G Y : ℝ)) := by ring
            _ ≤ (M₁ : ℝ) ^ c * (subCliqueNum G W : ℝ) :=
              mul_le_mul_of_nonneg_left hsup_r (by positivity)
      · have hW_le_M₁ : (W.card : ℝ) ≤ (M₁ : ℝ) := by
          have : W.card ≤ M₁ := (not_le.mp hlarge).le
          exact_mod_cast this
        have h1_le_cl : (1 : ℝ) ≤ (subCliqueNum G W : ℝ) := by
          exact_mod_cast one_le_subCliqueNum hW_ne
        calc
          (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hW_le_M₁ hc_pos.le
          _ ≤ (M₁ : ℝ) ^ c * (subCliqueNum G W : ℝ) := by nlinarith
  exact fun {W} hWU₀ hW_ne => hmain W.card W rfl hWU₀ hW_ne

/-- **Arbitrary-Constant-Scale `(1 / K)` Pure-Pair-Free Core Reduction for `HasErdosHajnalProperty (cycleGraph 6)`**:
For **every** arbitrarily large constant `K ≥ 2` (so `1 / K > 0` may be chosen arbitrarily small,
e.g. `K = 10 ^ 100`) and **every** `0 < δ < 1 / 2`, if there exist `c₀ > 0` and `M₀ : ℕ` such that
every `m`-vertex single-forbidden `C_6`-free graph `H` (`M₀ ≤ m`) with `(H.indepNum : ℝ) ≤ (m : ℝ) ^ δ`,
**no `(1 / K)`-linear pure pair** (`¬ ∃ A B, m ≤ K * A.card ∧ m ≤ K * B.card ∧ IsPurePair H A B`),
and induced copies of `P_4`, `2K_2`, and `C_4` satisfies `(m : ℝ) ^ c₀ ≤ (homogNum H : ℝ)`, then
**`HasErdosHajnalProperty (cycleGraph 6)` holds unconditionally**. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_arbitraryScale_purePairFree_core
    {K : ℕ} (_hK : 2 ≤ K) {δ c₀ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2) (hc₀ : 0 < c₀)
    {M₀ : ℕ}
    (hcore : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      M₀ ≤ m →
      InducedFree (cycleGraph 6) H →
      (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
      (¬ ∃ A B : Finset (Fin m),
        m ≤ K * A.card ∧ m ≤ K * B.card ∧ IsPurePair H A B) →
      HasInducedP4 H (Finset.univ : Finset (Fin m)) →
      HasInducedTwoK2 H (Finset.univ : Finset (Fin m)) →
      ¬ InducedFree (cycleGraph 4) H →
      (m : ℝ) ^ c₀ ≤ (homogNum H : ℝ)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let K' : ℕ := max K 4
  have hK'4 : 4 ≤ K' := le_max_right K 4
  have hK'2 : 2 ≤ K' := by omega
  have hK_le_K' : K ≤ K' := le_max_left K 4
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr (by omega)
  let c₁ : ℝ := min c₀ (min ((1 - δ) / 2) (1 - 2 * δ))
  have hc₁_pos : 0 < c₁ := lt_min hc₀ (lt_min (by linarith) (by linarith))
  let β : ℝ := min (1 / (8 * (K' : ℝ))) (δ / 4)
  have hβ_pos : 0 < β := lt_min (by positivity) (by linarith)
  have hβ_le_K' : β ≤ 1 / (8 * (K' : ℝ)) := min_le_left _ _
  have hβ_le_δ4 : β ≤ δ / 4 := min_le_right _ _
  let M₁ : ℕ := max M₀ 2
  let C_th : ℝ := max ((2 : ℝ) ^ (2 * K' + 2)) ((M₁ : ℝ) + 2)
  have hC_gt1 : 1 < C_th := by
    have h2 : (1 : ℝ) < (M₁ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M₁]
    exact lt_of_lt_of_le h2 (le_max_right _ _)
  let N_th : ℝ := C_th ^ (4 : ℕ)
  have hNth_gt1 : 1 < N_th := one_lt_pow₀ hC_gt1 (by norm_num)
  have hlogNth_pos : 0 < Real.log N_th := Real.log_pos hNth_gt1
  let c : ℝ := min (min β (c₁ / 2)) (Real.log 2 / Real.log N_th)
  have hc_pos : 0 < c :=
    lt_min (lt_min hβ_pos (by positivity)) (div_pos (Real.log_pos (by norm_num)) hlogNth_pos)
  refine ⟨c, hc_pos, fun n G hfree => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Real.zero_rpow hc_pos.ne']
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn_ge2
    · subst hn1
      simpa using (by exact_mod_cast one_le_homogNum le_rfl G : (1 : ℝ) ≤ (homogNum G : ℝ))
    · by_cases hlarge : N_th ≤ (n : ℝ)
      · have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hn_r_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hC_le_n14 : C_th ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have hr := Real.rpow_le_rpow (by positivity) hlarge (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have hC4 : N_th ^ (1 / 4 : ℝ) = C_th := by
            dsimp only [N_th]
            rw [← Real.rpow_natCast C_th 4, ← Real.rpow_mul (by linarith)]
            norm_num
          rwa [hC4] at hr
        let a : ℕ := Nat.floor ((n : ℝ) ^ β)
        have ha_ge1 : 1 ≤ a :=
          Nat.le_floor (by simpa using Real.one_le_rpow hn_r_ge1 hβ_pos.le)
        have ha_le_r : (a : ℝ) ≤ (n : ℝ) ^ β :=
          Nat.floor_le (Real.rpow_nonneg hn_r_pos.le β)
        have hnβ_lt_a1 : (n : ℝ) ^ β < ((a + 1 : ℕ) : ℝ) := by
          simpa [a] using Nat.lt_floor_add_one ((n : ℝ) ^ β)
        by_cases hind_big : a + 1 ≤ G.indepNum
        · have hc_le_β : c ≤ β := (min_le_left _ _).trans (min_le_left _ _)
          calc
            (n : ℝ) ^ c ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn_r_ge1 hc_le_β
            _ ≤ ((a + 1 : ℕ) : ℝ) := hnβ_lt_a1.le
            _ ≤ (G.indepNum : ℝ) := by exact_mod_cast hind_big
            _ ≤ (homogNum G : ℝ) := by exact_mod_cast le_max_right G.cliqueNum G.indepNum
        · have hG_ind_le : G.indepNum ≤ a := by omega
          obtain ⟨q, hq_gt, hq_le⟩ := exists_pow_two_gt_and_le_two_mul ha_ge1
          -- Bound `(K' ^ (q + q) : ℝ) ≤ (n : ℝ) ^ (1 / 2)`
          have hK'_pow_nat : K' ^ (q + q) ≤ 2 ^ (2 * K') * a ^ (2 * K') := by
            have hK'_le_2 : K' ≤ 2 ^ K' := Nat.lt_two_pow_self.le
            have h1 : K' ^ (q + q) ≤ (2 ^ K') ^ (q + q) :=
              Nat.pow_le_pow_left hK'_le_2 (q + q)
            have h2 : (2 ^ K') ^ (q + q) = (2 ^ q) ^ (2 * K') := by
              rw [← pow_mul, ← pow_mul]
              congr 1
              ring
            calc
              K' ^ (q + q) ≤ (2 ^ q) ^ (2 * K') := h2 ▸ h1
              _ ≤ (2 * a) ^ (2 * K') := Nat.pow_le_pow_left hq_le (2 * K')
              _ = 2 ^ (2 * K') * a ^ (2 * K') := Nat.mul_pow 2 a (2 * K')
          have hK'_pow_r : ((K' ^ (q + q) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
            have hr1 : ((K' ^ (q + q) : ℕ) : ℝ) ≤
                ((2 : ℝ) ^ (2 * K')) * ((a : ℝ) ^ (2 * K')) := by
              exact_mod_cast hK'_pow_nat
            have h2pow_le : ((2 : ℝ) ^ (2 * K')) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
              have hle : ((2 : ℝ) ^ (2 * K')) ≤ (2 : ℝ) ^ (2 * K' + 2) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              exact (hle.trans (le_max_left _ _)).trans hC_le_n14
            have hapow_le : ((a : ℝ) ^ (2 * K')) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
              have hexp_le : β * ((2 * K' : ℕ) : ℝ) ≤ 1 / 4 := by
                push_cast
                have := mul_le_mul_of_nonneg_right hβ_le_K' (by positivity : (0 : ℝ) ≤ 2 * (K' : ℝ))
                field_simp at this ⊢
                linarith
              calc
                ((a : ℝ) ^ (2 * K')) ≤ ((n : ℝ) ^ β) ^ (2 * K') :=
                  pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le_r (2 * K')
                _ = (n : ℝ) ^ (β * ((2 * K' : ℕ) : ℝ)) := by
                  rw [← Real.rpow_natCast ((n : ℝ) ^ β), ← Real.rpow_mul hn_r_pos.le]
                _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hn_r_ge1 hexp_le
            calc
              ((K' ^ (q + q) : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (2 * K')) * ((a : ℝ) ^ (2 * K')) := hr1
              _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul h2pow_le hapow_le (by positivity) (by positivity)
              _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_r_pos]; norm_num
          let P : Finset (Fin n) → Prop := fun W =>
            ¬ ∃ A ⊆ W, ∃ B ⊆ W, A.Nonempty ∧ B.Nonempty ∧
              W.card ≤ K' * A.card ∧ W.card ≤ K' * B.card ∧ IsPurePair G A B
          have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩
          rcases exists_dyadic_pureBlockade_or_fallback (G := G) hK'2 P q q huniv_ne
              (fun W _ _ _ => by
                by_cases h : ∃ A ⊆ W, ∃ B ⊆ W, A.Nonempty ∧ B.Nonempty ∧
                    W.card ≤ K' * A.card ∧ W.card ≤ K' * B.card ∧ IsPurePair G A B
                · exact Or.inr h
                · exact Or.inl h) with
            ⟨W, _, _, hUW, hPW⟩ | ⟨F, hF_props, hF_comp⟩ | ⟨F, hF_props, hF_anti⟩
          · -- Branch 1: `(1 / K')`-pure-pair-free subcore `W` of size `n ^ (1 / 2) ≤ W.card`
            rw [Finset.card_univ, Fintype.card_fin] at hUW
            have hsqrt_le_W : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (W.card : ℝ) := by
              have hr1 : (n : ℝ) ≤ ((K' ^ (q + q) : ℕ) : ℝ) * (W.card : ℝ) := by
                exact_mod_cast hUW
              have hr2 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
                  (n : ℝ) ^ (1 / 2 : ℝ) * (W.card : ℝ) := by
                have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
                  rw [← Real.rpow_add hn_r_pos]; norm_num
                rw [hsq]
                exact hr1.trans (mul_le_mul_of_nonneg_right hK'_pow_r (Nat.cast_nonneg _))
              exact le_of_mul_le_mul_left hr2 (Real.rpow_pos_of_pos hn_r_pos _)
            let m : ℕ := W.card
            let H : SimpleGraph (Fin m) := induceFinGraph G W
            have hM₁_le_m : M₁ ≤ m := by
              have h1 : (M₁ : ℝ) ≤ C_th :=
                (by linarith : (M₁ : ℝ) ≤ (M₁ : ℝ) + 2).trans (le_max_right _ _)
              have hr : (M₁ : ℝ) ≤ (m : ℝ) :=
                ((h1.trans hC_le_n14).trans
                  (Real.rpow_le_rpow_of_exponent_le hn_r_ge1 (by norm_num))).trans hsqrt_le_W
              exact_mod_cast hr
            have hM₀_le_m : M₀ ≤ m := (le_max_left M₀ 2).trans hM₁_le_m
            have hm_ge2 : 2 ≤ m := (le_max_right M₀ 2).trans hM₁_le_m
            have hm_ge1 : 1 ≤ m := by omega
            have hm_r_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
            have hfreeH : InducedFree (cycleGraph 6) H := inducedFree_induceFinGraph hfree W
            let emb : Fin m ↪ Fin n :=
              ⟨fun i => (induceFinEquiv W i).1,
                fun i j h => (induceFinEquiv W).injective (Subtype.ext h)⟩
            have hmap_W : ∀ S : Finset (Fin m), S.map emb ⊆ W := by
              intro S x hx
              obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
              exact (induceFinEquiv W i).2
            have hH_ind_le : H.indepNum ≤ subIndepNum G W := by
              unfold SimpleGraph.indepNum
              refine csSup_le ⟨0, ⟨∅, ⟨by simp, rfl⟩⟩⟩ ?_
              rintro k ⟨S, hS_ind, rfl⟩
              have hmap_ind : G.IsIndepSet ((S.map emb : Finset (Fin n)) : Set (Fin n)) := by
                intro x hx y hy hxy
                rw [Finset.mem_coe] at hx hy
                obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp hx
                obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.mp hy
                exact hS_ind hiS hjS (fun hij => hxy (congr_arg emb hij))
              simpa using card_le_subIndepNum_of_subset (hmap_W S) hmap_ind
            have hH_cl_le : H.cliqueNum ≤ subCliqueNum G W := by
              unfold SimpleGraph.cliqueNum
              refine csSup_le ⟨0, ⟨∅, by simp⟩⟩ ?_
              rintro k ⟨S, hS_cl, rfl⟩
              have hmap_cl : G.IsClique ((S.map emb : Finset (Fin n)) : Set (Fin n)) := by
                intro x hx y hy hxy
                rw [Finset.mem_coe] at hx hy
                obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp hx
                obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.mp hy
                exact hS_cl hiS hjS (fun hij => hxy (congr_arg emb hij))
              simpa using card_le_subCliqueNum_of_subset (hmap_W S) hmap_cl
            have hhom_H_le : homogNum H ≤ homogNum G :=
              max_le
                ((hH_cl_le.trans (subCliqueNum_le_cliqueNum G W)).trans (le_max_left _ _))
                ((hH_ind_le.trans (subIndepNum_le_indepNum G W)).trans (le_max_right _ _))
            have hH_ind_mδ : (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ := by
              have h1 : (H.indepNum : ℝ) ≤ (a : ℝ) := by
                exact_mod_cast (hH_ind_le.trans (subIndepNum_le_indepNum G W)).trans hG_ind_le
              have h2 : (n : ℝ) ^ β = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * β) := by
                rw [← Real.rpow_mul hn_r_pos.le]; ring_nf
              have h3 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * β) ≤ (m : ℝ) ^ (2 * β) :=
                Real.rpow_le_rpow (by positivity) hsqrt_le_W (by positivity)
              have h4 : (m : ℝ) ^ (2 * β) ≤ (m : ℝ) ^ δ :=
                Real.rpow_le_rpow_of_exponent_le hm_r_ge1 (by linarith)
              exact ((h1.trans ha_le_r).trans (h2 ▸ h3)).trans h4
            have hH_nopureK' :
                ¬ ∃ A' B' : Finset (Fin m),
                  m ≤ K' * A'.card ∧ m ≤ K' * B'.card ∧ IsPurePair H A' B' := by
              rintro ⟨A', B', hA'K', hB'K', hpure'⟩
              have hA'_ne : (A'.map emb).Nonempty := by
                rw [Finset.map_nonempty]; refine Finset.card_pos.mp ?_
                by_contra h0; have hc0 : A'.card = 0 := by omega
                rw [hc0, mul_zero] at hA'K'; omega
              have hB'_ne : (B'.map emb).Nonempty := by
                rw [Finset.map_nonempty]; refine Finset.card_pos.mp ?_
                by_contra h0; have hc0 : B'.card = 0 := by omega
                rw [hc0, mul_zero] at hB'K'; omega
              refine hPW ⟨A'.map emb, hmap_W A', B'.map emb, hmap_W B',
                hA'_ne, hB'_ne, by simpa [m] using hA'K', by simpa [m] using hB'K', ?_⟩
              have hdisj_map : ∀ {S₁ S₂ : Finset (Fin m)},
                  Disjoint S₁ S₂ → Disjoint (S₁.map emb) (S₂.map emb) := by
                intro S₁ S₂ h12
                rw [Finset.disjoint_left]
                intro x hx₁ hx₂
                obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp hx₁
                obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_map.mp hx₂
                have : i₁ = i₂ := emb.injective heq.symm
                subst this
                exact Finset.disjoint_left.mp h12 hi₁ hi₂
              rcases hpure' with hcomp' | hanti'
              · exact Or.inl ⟨hdisj_map hcomp'.1, fun x hx y hy => by
                  obtain ⟨ix, hix, rfl⟩ := Finset.mem_map.mp hx
                  obtain ⟨jy, hjy, rfl⟩ := Finset.mem_map.mp hy
                  exact hcomp'.2 ix hix jy hjy⟩
              · exact Or.inr ⟨hdisj_map hanti'.1, fun x hx y hy => by
                  obtain ⟨ix, hix, rfl⟩ := Finset.mem_map.mp hx
                  obtain ⟨jy, hjy, rfl⟩ := Finset.mem_map.mp hy
                  exact hanti'.2 ix hix jy hjy⟩
            have hH_nopureK :
                ¬ ∃ A' B' : Finset (Fin m),
                  m ≤ K * A'.card ∧ m ≤ K * B'.card ∧ IsPurePair H A' B' := by
              rintro ⟨A', B', hA'K, hB'K, hpure'⟩
              exact hH_nopureK' ⟨A', B',
                hA'K.trans (Nat.mul_le_mul_right _ hK_le_K'),
                hB'K.trans (Nat.mul_le_mul_right _ hK_le_K'), hpure'⟩
            have hp4H : HasInducedP4 H (Finset.univ : Finset (Fin m)) := by
              by_contra hnotp4
              obtain ⟨A', _, B', _, hA'4, hB'4, hpure'⟩ :=
                exists_quarter_purePair_of_not_hasInducedP4 H (by simpa using hm_ge2) hnotp4
              rw [Finset.card_univ, Fintype.card_fin] at hA'4 hB'4
              exact hH_nopureK' ⟨A', B',
                hA'4.trans (Nat.mul_le_mul_right _ hK'4),
                hB'4.trans (Nat.mul_le_mul_right _ hK'4), hpure'⟩
            have hH_c₁ : (m : ℝ) ^ c₁ ≤ (homogNum H : ℝ) := by
              by_cases h2k2 : HasInducedTwoK2 H (Finset.univ : Finset (Fin m))
              · by_cases hfree4 : InducedFree (cycleGraph 4) H
                · have hcl := cliqueNum_ge_rpow_of_inducedFree_cycleGraph_four_of_indepNum_le
                    hm_ge1 H hH_ind_mδ hfree4
                  have hc₁_le : c₁ ≤ 1 - 2 * δ := (min_le_right _ _).trans (min_le_right _ _)
                  exact (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 hc₁_le).trans
                    (hcl.trans (by exact_mod_cast le_max_left H.cliqueNum H.indepNum))
                · exact (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 (min_le_left _ _)).trans
                    (hcore m H hM₀_le_m hfreeH hH_ind_mδ hH_nopureK hp4H h2k2 hfree4)
              · have hcl := cliqueNum_ge_rpow_of_not_hasInducedTwoK2_of_indepNum_le
                  hm_ge1 H hH_ind_mδ h2k2
                have hc₁_le : c₁ ≤ (1 - δ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
                exact (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 hc₁_le).trans
                  (hcl.trans (by exact_mod_cast le_max_left H.cliqueNum H.indepNum))
            have hc_le_c₁2 : c ≤ c₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
            calc
              (n : ℝ) ^ c ≤ (n : ℝ) ^ (c₁ / 2) :=
                Real.rpow_le_rpow_of_exponent_le hn_r_ge1 hc_le_c₁2
              _ = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ c₁ := by
                rw [← Real.rpow_mul hn_r_pos.le]; ring_nf
              _ ≤ (m : ℝ) ^ c₁ := Real.rpow_le_rpow (by positivity) hsqrt_le_W hc₁_pos.le
              _ ≤ (homogNum H : ℝ) := hH_c₁
              _ ≤ (homogNum G : ℝ) := by exact_mod_cast hhom_H_le
          · -- Branch 2: `2 ^ q` nonempty complete blocks -> `2 ^ q ≤ G.cliqueNum`
            have h2q_cl : 2 ^ q ≤ G.cliqueNum := by
              simpa using mul_le_cliqueNum_of_isCompleteBlockade (m := 1) hF_comp (fun i => by
                obtain ⟨v, hv⟩ := (hF_props i).2.1
                exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, by simp⟩)
            have hc_le_β : c ≤ β := (min_le_left _ _).trans (min_le_left _ _)
            have ha1_le_2q : ((a + 1 : ℕ) : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by
              exact_mod_cast (by omega : a + 1 ≤ 2 ^ q)
            calc
              (n : ℝ) ^ c ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn_r_ge1 hc_le_β
              _ ≤ ((a + 1 : ℕ) : ℝ) := hnβ_lt_a1.le
              _ ≤ ((2 ^ q : ℕ) : ℝ) := ha1_le_2q
              _ ≤ (G.cliqueNum : ℝ) := by exact_mod_cast h2q_cl
              _ ≤ (homogNum G : ℝ) := by exact_mod_cast le_max_left G.cliqueNum G.indepNum
          · -- Branch 3: `2 ^ q` nonempty anticomplete blocks -> `2 ^ q ≤ G.indepNum ≤ a`, impossible!
            exfalso
            have h2q_ind : 2 ^ q ≤ G.indepNum := by
              simpa using mul_le_indepNum_of_isAnticompleteBlockade (m := 1) hF_anti (fun i => by
                obtain ⟨v, hv⟩ := (hF_props i).2.1
                exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, by simp⟩)
            omega
      · have hn_lt : (n : ℝ) ≤ N_th := (not_le.mp hlarge).le
        have h2_le : (2 : ℝ) ≤ (homogNum G : ℝ) := by exact_mod_cast two_le_homogNum hn_ge2 G
        calc
          (n : ℝ) ^ c ≤ N_th ^ c := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_lt hc_pos.le
          _ ≤ N_th ^ (Real.log 2 / Real.log N_th) :=
            Real.rpow_le_rpow_of_exponent_le hNth_gt1.le (min_le_right _ _)
          _ = 2 := by
            rw [Real.rpow_def_of_pos (by positivity),
              mul_div_cancel₀ _ hlogNth_pos.ne', Real.exp_log (by norm_num)]
          _ ≤ (homogNum G : ℝ) := h2_le

end TruthMines.ErdosHajnal
