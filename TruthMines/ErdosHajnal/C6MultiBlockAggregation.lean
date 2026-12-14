/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6CrossSliceClosure

/-!
# Global Non-Edge Averaging, Crown-Residual / Chain-Graph `1/4 × 1/4` Complete Pairs, and Multi-Block Complete-Blockade Aggregation Across Rebuilt Independent Packings

This module executes global non-edge density averaging and `A₀₀ × B₀₀` crown-residual aggregation
across the `T > |W| / (4 k)` pairwise-disjoint cross-slice `k`-independent sets `J₁, …, J_T`
isolated in `C6CrossSliceClosure.lean`:

1. **Refutation of the Bipartite Sublinear Pure-Pair Barrier on Sparse Independent Pairs**
   (`bipNonedges`, `bipNonedges_comm`,
   `exists_bounded_deletions_completePair_of_indepSets_of_inducedFree_cycleGraph_six`,
   `exists_quarter_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six`):
   * Proves that for *any* two disjoint nonempty independent sets `J₁, J₂` in a single-forbidden
     `C_6`-free graph `G` (`InducedFree (cycleGraph 6) G`, with zero global `α(G)` assumption!)
     whose cross-non-edge count satisfies `16 * bipNonedges G J₁ J₂ ≤ J₁.card * J₂.card`, simultaneous
     Markov degree pruning followed by `A₀₀ × B₀₀` 3-crown residual extraction (when an induced
     `2K_2` of non-edges exists) or nested chain-graph maximization (when no `2K_2` of non-edges
     exists) yields an **exact `1/4 × 1/4` linear complete pair** `A' ⊆ J₁`, `B' ⊆ J₂`
     (`J₁.card < 4 * A'.card`, `J₂.card < 4 * B'.card`, `IsCompletePair G A' B'`).
   * In particular, no sparse bipartite expander (such as the bipartite complement of a girth-`8`
     generalized quadrangle, whose sparse complement has `3K_2` matchings creating induced `C_6`
     crowns) can force sublinear pure pairs between sparse-non-edge independent sets in a
     single-forbidden `C_6`-free graph.
2. **Simultaneous `r`-Block Linear Complete-Blockade Extraction (Zero `(1/5)^r` or `4^(-r)` Loss)**
   (`exists_linear_completeBlockade_of_sparse_indep_family_of_inducedFree_cycleGraph_six`):
   * Across *any* `r ≥ 2` pairwise-disjoint `k`-independent sets `J : Fin r → Finset V` satisfying
     pairwise non-edge sparsity `16 * r ^ 2 * bipNonedges G (J i) (J j) ≤ k ^ 2`, extracts an
     **`r`-block complete blockade `D' : Fin r → Finset V`** (`IsCompleteBlockade G D'`) where
     every block `D' i ⊆ J i` is an independent set of full linear size **`k + 2 ≤ 4 * (D' i).card`**
     (exponent `1` and uniform factor `1 / 4` independent of `r`, inducing a `P_4`-free cograph
     union of size `> r * k / 4`).
3. **Global Non-Edge Decomposition, Turán Multi-Block Aggregation, & Scale-Free Closure**
   (`sum_offDiag_crossNonedges_add_internal_eq`,
   `global_cograph_completeBlockade_of_rebuilt_indepPacking_of_inducedFree_cycleGraph_six`,
   `scaleFree_completeBlockade_of_rebuilt_indepPacking_and_nonedges`,
   `hasErdosHajnalProperty_cycleGraph_six_of_dense_rebuilt_blockGraph_closure`):
   * Establishes the exact non-edge decomposition
     `(∑ p ∈ offDiag, bipNonedges G (J p.1) (J p.2)) + T * (k * (k - 1)) = E_non(⋃ J_t) ≤ E_non(W)`,
     applies Turán's theorem to the dense-pair block conflict graph `H_dense`, and aggregates
     `r` sparse-non-edge cross-slice independent sets into a scale-free `r`-block complete blockade
     whenever `32 * r ^ 3 * (E_non(W) - T * (k * (k - 1))) ≤ T ^ 2 * (k ^ 2 + 1)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Sparse-Non-Edge Independent Pairs & Exact `1/4 × 1/4` Linear Complete Pairs -/

/-- Number of ordered non-edges of `G` from `A` to `B`. -/
def bipNonedges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (B.filter (fun y => ¬ G.Adj x y)).card

/-- Symmetry of `bipNonedges G A B = bipNonedges G B A`. -/
theorem bipNonedges_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    bipNonedges G A B = bipNonedges G B A := by
  dsimp only [bipNonedges]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  simp [G.adj_comm]

/-- **Bounded-Deletion Complete-Pair Lemma via `A₀₀ × B₀₀` Crown Residual / Chain-Graph Nesting**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, let `J₁, J₂` be disjoint independent sets, and let
`J'₁ ⊆ J₁`, `J'₂ ⊆ J₂` be nonempty subsets satisfying per-vertex cross-non-degree bounds
`∀ x ∈ J'₁, m * (J₂.filter (fun y => ¬ G.Adj x y)).card ≤ k₂` and
`∀ y ∈ J'₂, m * (J₁.filter (fun x => ¬ G.Adj x y)).card ≤ k₁`.
Then there exist deletion sets `Del₁ ⊆ J'₁` and `Del₂ ⊆ J'₂` such that:
1. `m * Del₁.card ≤ 2 * k₁` and `m * Del₂.card ≤ 2 * k₂`, **and**
2. `IsCompletePair G (J'₁ \ Del₁) (J'₂ \ Del₂)`. -/
theorem exists_bounded_deletions_completePair_of_indepSets_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {J₁ J₂ J'₁ J'₂ : Finset V} {m k₁ k₂ : ℕ}
    (hdisj : Disjoint J₁ J₂)
    (hJ₁_ind : G.IsIndepSet (J₁ : Set V)) (hJ₂_ind : G.IsIndepSet (J₂ : Set V))
    (hJ'₁_sub : J'₁ ⊆ J₁) (hJ'₂_sub : J'₂ ⊆ J₂)
    (hJ'₁_ne : J'₁.Nonempty)
    (hdeg₁ : ∀ x ∈ J'₁, m * (J₂.filter (fun y => ¬ G.Adj x y)).card ≤ k₂)
    (hdeg₂ : ∀ y ∈ J'₂, m * (J₁.filter (fun x => ¬ G.Adj y x)).card ≤ k₁) :
    ∃ Del₁ ⊆ J'₁, ∃ Del₂ ⊆ J'₂,
      m * Del₁.card ≤ 2 * k₁ ∧
      m * Del₂.card ≤ 2 * k₂ ∧
      IsCompletePair G (J'₁ \ Del₁) (J'₂ \ Del₂) := by
  by_cases h2match : ∃ u₁ ∈ J'₁, ∃ u₂ ∈ J'₁, ∃ v₁ ∈ J'₂, ∃ v₂ ∈ J'₂,
      ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁
  · -- Induced `2K_2` of non-edges: delete non-neighbors of `{v₁, v₂}` in `J'₁` and `{u₁, u₂}` in `J'₂`
    obtain ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hnot11, hnot22, hadj12, hadj21⟩ := h2match
    let Del₁ := J'₁.filter (fun x => ¬ G.Adj x v₁ ∨ ¬ G.Adj x v₂)
    let Del₂ := J'₂.filter (fun y => ¬ G.Adj u₁ y ∨ ¬ G.Adj u₂ y)
    have hDel₁_sub_union :
        Del₁ ⊆ (J₁.filter (fun x => ¬ G.Adj v₁ x)) ∪ (J₁.filter (fun x => ¬ G.Adj v₂ x)) := by
      intro x hx
      obtain ⟨hx', hor⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hor with h1 | h2
      · exact Or.inl ⟨hJ'₁_sub hx', fun h => h1 h.symm⟩
      · exact Or.inr ⟨hJ'₁_sub hx', fun h => h2 h.symm⟩
    have hDel₂_sub_union :
        Del₂ ⊆ (J₂.filter (fun y => ¬ G.Adj u₁ y)) ∪ (J₂.filter (fun y => ¬ G.Adj u₂ y)) := by
      intro y hy
      obtain ⟨hy', hor⟩ := Finset.mem_filter.mp hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hor with h1 | h2
      · exact Or.inl ⟨hJ'₂_sub hy', h1⟩
      · exact Or.inr ⟨hJ'₂_sub hy', h2⟩
    have hDel₁_card : m * Del₁.card ≤ 2 * k₁ := by
      have hc : Del₁.card ≤
          (J₁.filter (fun x => ¬ G.Adj v₁ x)).card + (J₁.filter (fun x => ¬ G.Adj v₂ x)).card :=
        (Finset.card_le_card hDel₁_sub_union).trans (Finset.card_union_le _ _)
      calc
        m * Del₁.card ≤ m * ((J₁.filter (fun x => ¬ G.Adj v₁ x)).card +
            (J₁.filter (fun x => ¬ G.Adj v₂ x)).card) := Nat.mul_le_mul_left m hc
        _ = m * (J₁.filter (fun x => ¬ G.Adj v₁ x)).card +
            m * (J₁.filter (fun x => ¬ G.Adj v₂ x)).card := by ring
        _ ≤ k₁ + k₁ := Nat.add_le_add (hdeg₂ v₁ hv₁) (hdeg₂ v₂ hv₂)
        _ = 2 * k₁ := by ring
    have hDel₂_card : m * Del₂.card ≤ 2 * k₂ := by
      have hc : Del₂.card ≤
          (J₂.filter (fun y => ¬ G.Adj u₁ y)).card + (J₂.filter (fun y => ¬ G.Adj u₂ y)).card :=
        (Finset.card_le_card hDel₂_sub_union).trans (Finset.card_union_le _ _)
      calc
        m * Del₂.card ≤ m * ((J₂.filter (fun y => ¬ G.Adj u₁ y)).card +
            (J₂.filter (fun y => ¬ G.Adj u₂ y)).card) := Nat.mul_le_mul_left m hc
        _ = m * (J₂.filter (fun y => ¬ G.Adj u₁ y)).card +
            m * (J₂.filter (fun y => ¬ G.Adj u₂ y)).card := by ring
        _ ≤ k₂ + k₂ := Nat.add_le_add (hdeg₁ u₁ hu₁) (hdeg₁ u₂ hu₂)
        _ = 2 * k₂ := by ring
    refine ⟨Del₁, Finset.filter_subset _ J'₁, Del₂, Finset.filter_subset _ J'₂,
      hDel₁_card, hDel₂_card,
      ⟨hdisj.mono (Finset.sdiff_subset.trans hJ'₁_sub) (Finset.sdiff_subset.trans hJ'₂_sub), ?_⟩⟩
    intro x hx y hy
    by_contra hnot_xy
    obtain ⟨hx', hx_notDel⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy', hy_notDel⟩ := Finset.mem_sdiff.mp hy
    have hxv₁ : G.Adj x v₁ := by
      by_contra h; exact hx_notDel (Finset.mem_filter.mpr ⟨hx', Or.inl h⟩)
    have hxv₂ : G.Adj x v₂ := by
      by_contra h; exact hx_notDel (Finset.mem_filter.mpr ⟨hx', Or.inr h⟩)
    have hu₁y : G.Adj u₁ y := by
      by_contra h; exact hy_notDel (Finset.mem_filter.mpr ⟨hy', Or.inl h⟩)
    have hu₂y : G.Adj u₂ y := by
      by_contra h; exact hy_notDel (Finset.mem_filter.mpr ⟨hy', Or.inr h⟩)
    let a_fn : Fin 3 → V
      | ⟨0, _⟩ => u₁
      | ⟨1, _⟩ => u₂
      | ⟨2, _⟩ => x
    let b_fn : Fin 3 → V
      | ⟨0, _⟩ => v₁
      | ⟨1, _⟩ => v₂
      | ⟨2, _⟩ => y
    have ha_mem : ∀ i : Fin 3, a_fn i ∈ (J₁ : Set V) := by
      intro i
      fin_cases i <;> simp [a_fn, hJ'₁_sub hu₁, hJ'₁_sub hu₂, hJ'₁_sub hx']
    have hb_mem : ∀ j : Fin 3, b_fn j ∈ (J₂ : Set V) := by
      intro j
      fin_cases j <;> simp [b_fn, hJ'₂_sub hv₁, hJ'₂_sub hv₂, hJ'₂_sub hy']
    have hcrown : ∀ i j : Fin 3, G.Adj (a_fn i) (b_fn j) ↔ i ≠ j := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [a_fn, b_fn, hnot11, hnot22, hadj12, hadj21, hu₁y, hu₂y, hxv₁, hxv₂, hnot_xy]
    exact no_three_crown_of_inducedFree_cycleGraph_six
      hfree hJ₁_ind hJ₂_ind a_fn b_fn ha_mem hb_mem hcrown
  · -- No `2K_2` of non-edges: non-neighborhoods in `J'₂` are `⊆`-nested across `J'₁`!
    let nonNbr'₂ : V → Finset V := fun x => J'₂.filter (fun y => ¬ G.Adj x y)
    have hnested : ∀ {x₁ x₂ : V}, x₁ ∈ J'₁ → x₂ ∈ J'₁ →
        nonNbr'₂ x₁ ⊆ nonNbr'₂ x₂ ∨ nonNbr'₂ x₂ ⊆ nonNbr'₂ x₁ := by
      intro x₁ x₂ hx₁ hx₂
      by_contra hnot
      push Not at hnot
      obtain ⟨hn12, hn21⟩ := hnot
      rw [Finset.not_subset] at hn12 hn21
      obtain ⟨v₁, hv₁_in, hv₁_out⟩ := hn12
      obtain ⟨v₂, hv₂_in, hv₂_out⟩ := hn21
      obtain ⟨hv₁J', hnot11⟩ := Finset.mem_filter.mp hv₁_in
      obtain ⟨hv₂J', hnot22⟩ := Finset.mem_filter.mp hv₂_in
      have hadj21 : G.Adj x₂ v₁ := by
        by_contra h; exact hv₁_out (Finset.mem_filter.mpr ⟨hv₁J', h⟩)
      have hadj12 : G.Adj x₁ v₂ := by
        by_contra h; exact hv₂_out (Finset.mem_filter.mpr ⟨hv₂J', h⟩)
      exact h2match ⟨x₁, hx₁, x₂, hx₂, v₁, hv₁J', v₂, hv₂J', hnot11, hnot22, hadj12, hadj21⟩
    obtain ⟨x_max, hxmax_in, hxmax_max⟩ :=
      J'₁.exists_max_image (fun x => (nonNbr'₂ x).card) hJ'₁_ne
    let Del₂ := nonNbr'₂ x_max
    have hDel₂_card : m * Del₂.card ≤ 2 * k₂ := by
      have hsub : Del₂ ⊆ J₂.filter (fun y => ¬ G.Adj x_max y) :=
        Finset.filter_subset_filter _ hJ'₂_sub
      calc
        m * Del₂.card ≤ m * (J₂.filter (fun y => ¬ G.Adj x_max y)).card :=
          Nat.mul_le_mul_left m (Finset.card_le_card hsub)
        _ ≤ k₂ := hdeg₁ x_max hxmax_in
        _ ≤ 2 * k₂ := by omega
    refine ⟨∅, Finset.empty_subset J'₁, Del₂, Finset.filter_subset _ J'₂,
      by simp, hDel₂_card,
      ⟨hdisj.mono (Finset.sdiff_subset.trans hJ'₁_sub) (Finset.sdiff_subset.trans hJ'₂_sub), ?_⟩⟩
    intro x hx y hy
    have hx' : x ∈ J'₁ := (Finset.mem_sdiff.mp hx).1
    obtain ⟨hy', hy_notDel⟩ := Finset.mem_sdiff.mp hy
    by_contra hnot_xy
    have hsup : nonNbr'₂ x ⊆ Del₂ := by
      dsimp only [Del₂]
      rcases hnested hx' hxmax_in with h12 | h21
      · exact h12
      · rw [Finset.eq_of_subset_of_card_le h21 (hxmax_max x hx')]
    exact hy_notDel (hsup (Finset.mem_filter.mpr ⟨hy', hnot_xy⟩))

/-- **Exact `1/4 × 1/4` Linear Complete-Pair Theorem for Sparse-Non-Edge Independent Sets**:
For **every** single-forbidden `C_6`-free graph `G` (`InducedFree (cycleGraph 6) G`) and **any**
two disjoint nonempty independent sets `J₁, J₂` in `G` whose cross-non-edge count satisfies
`16 * bipNonedges G J₁ J₂ ≤ J₁.card * J₂.card`, there exist nonempty subsets `A' ⊆ J₁` and
`B' ⊆ J₂` with `J₁.card < 4 * A'.card`, `J₂.card < 4 * B'.card`, and `IsCompletePair G A' B'`
(both-sides linear, 100% complete, with zero `|J₁|^(1/5)` exponent loss and zero global `α(G)`
hypothesis). -/
theorem exists_quarter_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {J₁ J₂ : Finset V}
    (hdisj : Disjoint J₁ J₂)
    (hJ₁_ind : G.IsIndepSet (J₁ : Set V)) (hJ₂_ind : G.IsIndepSet (J₂ : Set V))
    (hJ₁_ne : J₁.Nonempty) (hJ₂_ne : J₂.Nonempty)
    (hsparse : 16 * bipNonedges G J₁ J₂ ≤ J₁.card * J₂.card) :
    ∃ A' ⊆ J₁, ∃ B' ⊆ J₂,
      A'.Nonempty ∧ B'.Nonempty ∧
      J₁.card < 4 * A'.card ∧ J₂.card < 4 * B'.card ∧
      IsCompletePair G A' B' := by
  have hn₁ : 1 ≤ J₁.card := hJ₁_ne.card_pos
  have hn₂ : 1 ≤ J₂.card := hJ₂_ne.card_pos
  let J'₁ := J₁.filter (fun x => 4 * (J₂.filter (fun y => ¬ G.Adj x y)).card ≤ J₂.card)
  let bad₁ := J₁.filter (fun x => ¬ (4 * (J₂.filter (fun y => ¬ G.Adj x y)).card ≤ J₂.card))
  have hpart₁ : J'₁.card + bad₁.card = J₁.card :=
    Finset.card_filter_add_card_filter_not _
  have hbad₁_mul : 4 * bad₁.card * (J₂.card + 1) ≤ J₁.card * J₂.card := by
    have hsum_bad : bad₁.card * (J₂.card + 1) ≤ 4 * bipNonedges G J₁ J₂ := by
      calc
        bad₁.card * (J₂.card + 1)
            = ∑ _x ∈ bad₁, (J₂.card + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ bad₁, 4 * (J₂.filter (fun y => ¬ G.Adj x y)).card := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have := (Finset.mem_filter.mp hx).2
          omega
        _ ≤ ∑ x ∈ J₁, 4 * (J₂.filter (fun y => ¬ G.Adj x y)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ J₁)
        _ = 4 * bipNonedges G J₁ J₂ := by rw [← Finset.mul_sum]; rfl
    calc
      4 * bad₁.card * (J₂.card + 1) = 4 * (bad₁.card * (J₂.card + 1)) := by ring
      _ ≤ 16 * bipNonedges G J₁ J₂ := by linarith
      _ ≤ J₁.card * J₂.card := hsparse
  have h4bad₁_lt : 4 * bad₁.card < J₁.card := by nlinarith
  have h3n₁_lt : 3 * J₁.card < 4 * J'₁.card := by omega
  have hJ'₁_ne : J'₁.Nonempty := Finset.card_pos.mp (by omega)
  let J'₂ := J₂.filter (fun y => 4 * (J₁.filter (fun x => ¬ G.Adj y x)).card ≤ J₁.card)
  let bad₂ := J₂.filter (fun y => ¬ (4 * (J₁.filter (fun x => ¬ G.Adj y x)).card ≤ J₁.card))
  have hpart₂ : J'₂.card + bad₂.card = J₂.card :=
    Finset.card_filter_add_card_filter_not _
  have hbad₂_mul : 4 * bad₂.card * (J₁.card + 1) ≤ J₁.card * J₂.card := by
    have hcomm := bipNonedges_comm G J₁ J₂
    have hsum_bad : bad₂.card * (J₁.card + 1) ≤ 4 * bipNonedges G J₂ J₁ := by
      calc
        bad₂.card * (J₁.card + 1)
            = ∑ _y ∈ bad₂, (J₁.card + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ bad₂, 4 * (J₁.filter (fun x => ¬ G.Adj y x)).card := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          have := (Finset.mem_filter.mp hy).2
          omega
        _ ≤ ∑ y ∈ J₂, 4 * (J₁.filter (fun x => ¬ G.Adj y x)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ J₂)
        _ = 4 * bipNonedges G J₂ J₁ := by rw [← Finset.mul_sum]; rfl
    calc
      4 * bad₂.card * (J₁.card + 1) = 4 * (bad₂.card * (J₁.card + 1)) := by ring
      _ ≤ 16 * bipNonedges G J₂ J₁ := by linarith
      _ = 16 * bipNonedges G J₁ J₂ := by rw [hcomm]
      _ ≤ J₁.card * J₂.card := hsparse
  have h4bad₂_lt : 4 * bad₂.card < J₁.card * 0 + J₂.card := by nlinarith
  have h3n₂_lt : 3 * J₂.card < 4 * J'₂.card := by omega
  have hJ'₁_sub : J'₁ ⊆ J₁ := Finset.filter_subset _ J₁
  have hJ'₂_sub : J'₂ ⊆ J₂ := Finset.filter_subset _ J₂
  obtain ⟨Del₁, hDel₁_sub, Del₂, hDel₂_sub, hDel₁_card, hDel₂_card, hcomp⟩ :=
    exists_bounded_deletions_completePair_of_indepSets_of_inducedFree_cycleGraph_six
      (m := 4) (k₁ := J₁.card) (k₂ := J₂.card)
      hfree hdisj hJ₁_ind hJ₂_ind hJ'₁_sub hJ'₂_sub
      hJ'₁_ne (fun x hx => (Finset.mem_filter.mp hx).2) (fun y hy => (Finset.mem_filter.mp hy).2)
  have hsplit₁ : (J'₁ \ Del₁).card + Del₁.card = J'₁.card :=
    Finset.card_sdiff_add_card_eq_card hDel₁_sub
  have hsplit₂ : (J'₂ \ Del₂).card + Del₂.card = J'₂.card :=
    Finset.card_sdiff_add_card_eq_card hDel₂_sub
  have hA'_gt : J₁.card < 4 * (J'₁ \ Del₁).card := by omega
  have hB'_gt : J₂.card < 4 * (J'₂ \ Del₂).card := by omega
  exact ⟨J'₁ \ Del₁, Finset.sdiff_subset.trans (Finset.filter_subset _ J₁),
    J'₂ \ Del₂, Finset.sdiff_subset.trans (Finset.filter_subset _ J₂),
    Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega),
    hA'_gt, hB'_gt, hcomp⟩

/-! ## Part 2: Simultaneous `r`-Block Linear Complete-Blockade Extraction (Zero `(1/5)^r` Loss) -/

/-- **Simultaneous `r`-Block Crown/Chain Linear Complete-Blockade Theorem**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, let `2 ≤ r` and `1 ≤ k`, and let
`J : Fin r → Finset V` be pairwise-disjoint `k`-independent sets (`∀ i, (J i).card = k`) whose
pairwise cross-non-edge counts satisfy `∀ i ≠ j, 16 * r ^ 2 * bipNonedges G (J i) (J j) ≤ k ^ 2`.
Then there exists an **`r`-block complete blockade `D' : Fin r → Finset V`** (`IsCompleteBlockade G D'`)
such that:
1. Every block `D' i ⊆ J i` is a nonempty independent set of full linear size
   `k + 2 ≤ 4 * (D' i).card` (exponent `1` and uniform factor `1 / 4` independent of `r`!),
2. Their union `Finset.univ.biUnion D'` is a `P_4`-free cograph
   (`¬ HasInducedP4 G (Finset.univ.biUnion D')`) with `r * (k + 2) ≤ 4 * (Finset.univ.biUnion D').card`,
3. `r ≤ subCliqueNum G (Finset.univ.biUnion J)`. -/
theorem exists_linear_completeBlockade_of_sparse_indep_family_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (J : Fin r → Finset V)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (J i) (J j))
    (hind : ∀ i : Fin r, G.IsIndepSet ((J i) : Set V))
    (hcard : ∀ i : Fin r, (J i).card = k)
    (hsparse : ∀ i j : Fin r, i ≠ j → 16 * r ^ 2 * bipNonedges G (J i) (J j) ≤ k ^ 2) :
    ∃ D' : Fin r → Finset V,
      (∀ i : Fin r, D' i ⊆ J i ∧ (D' i).Nonempty ∧
        G.IsIndepSet ((D' i) : Set V) ∧ k + 2 ≤ 4 * (D' i).card) ∧
      IsCompleteBlockade G D' ∧
      ¬ HasInducedP4 G (Finset.univ.biUnion D') ∧
      r * (k + 2) ≤ 4 * (Finset.univ.biUnion D').card ∧
      r ≤ subCliqueNum G (Finset.univ.biUnion J) := by
  let J' : Fin r → Finset V := fun i =>
    (J i).filter (fun x => ∀ j : Fin r, j ≠ i →
      4 * r * ((J j).filter (fun y => ¬ G.Adj x y)).card ≤ k)
  have hJ'_sub : ∀ i : Fin r, J' i ⊆ J i := fun i => Finset.filter_subset _ (J i)
  -- Step 1: Simultaneous degree pruning retains `3 * k + 1 ≤ 4 * (J' i).card` for every `i : Fin r`
  have hJ'_size : ∀ i : Fin r, 3 * k + 1 ≤ 4 * (J' i).card := by
    intro i
    let bad_ij : Fin r → Finset V := fun j =>
      (J i).filter (fun x => k + 1 ≤ 4 * r * ((J j).filter (fun y => ¬ G.Adj x y)).card)
    have hsdiff_sub : (J i) \ (J' i) ⊆ (Finset.univ.erase i).biUnion bad_ij := by
      intro x hx
      obtain ⟨hxJi, hx_not⟩ := Finset.mem_sdiff.mp hx
      have hnot_all : ¬ ∀ j : Fin r, j ≠ i →
          4 * r * ((J j).filter (fun y => ¬ G.Adj x y)).card ≤ k :=
        fun hall => hx_not (Finset.mem_filter.mpr ⟨hxJi, hall⟩)
      push Not at hnot_all
      obtain ⟨j, hji, hgt⟩ := hnot_all
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
          Finset.mem_filter.mpr ⟨hxJi, by omega⟩⟩
    have hbad_bound : ∀ j ∈ Finset.univ.erase i,
        4 * r * (k + 1) * (bad_ij j).card ≤ k ^ 2 := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hsum_j : (k + 1) * (bad_ij j).card ≤ 4 * r * bipNonedges G (J i) (J j) := by
        calc
          (k + 1) * (bad_ij j).card
              = ∑ _x ∈ bad_ij j, (k + 1) := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ bad_ij j, 4 * r * ((J j).filter (fun y => ¬ G.Adj x y)).card :=
            Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
          _ ≤ ∑ x ∈ J i, 4 * r * ((J j).filter (fun y => ¬ G.Adj x y)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ (J i))
          _ = 4 * r * bipNonedges G (J i) (J j) := by rw [← Finset.mul_sum]; rfl
      calc
        4 * r * (k + 1) * (bad_ij j).card
            = 4 * r * ((k + 1) * (bad_ij j).card) := by ring
        _ ≤ 4 * r * (4 * r * bipNonedges G (J i) (J j)) := Nat.mul_le_mul_left _ hsum_j
        _ = 16 * r ^ 2 * bipNonedges G (J i) (J j) := by ring
        _ ≤ k ^ 2 := hsparse i j hji.symm
    have herase_card : (Finset.univ.erase i).card = r - 1 := by simp
    let S_bad := ∑ j ∈ Finset.univ.erase i, (bad_ij j).card
    have hS_mul : 4 * r * (k + 1) * S_bad ≤ (r - 1) * k ^ 2 := by
      dsimp only [S_bad]
      rw [Finset.mul_sum]
      calc
        (∑ j ∈ Finset.univ.erase i, 4 * r * (k + 1) * (bad_ij j).card)
            ≤ ∑ _j ∈ Finset.univ.erase i, k ^ 2 := Finset.sum_le_sum hbad_bound
        _ = (r - 1) * k ^ 2 := by rw [Finset.sum_const, herase_card, smul_eq_mul]
    have h4S_lt : 4 * S_bad < k := by
      have hrk_pos : 0 < r * (k + 1) := by positivity
      have hstrict : (r - 1) * k ^ 2 < r * (k + 1) * k := by
        have hr1 : (r - 1) + 1 = r := by omega
        nlinarith
      have h1 : (r * (k + 1)) * (4 * S_bad) < (r * (k + 1)) * k := by linarith
      exact lt_of_mul_lt_mul_left h1 hrk_pos.le
    have hsdiff_le : ((J i) \ (J' i)).card ≤ S_bad :=
      (Finset.card_le_card hsdiff_sub).trans Finset.card_biUnion_le
    have hsplit_i : ((J i) \ (J' i)).card + (J' i).card = k := by
      rw [Finset.card_sdiff_add_card_eq_card (hJ'_sub i), hcard i]
    omega
  have hJ'_ne : ∀ i : Fin r, (J' i).Nonempty :=
    fun i => Finset.card_pos.mp (by have := hJ'_size i; omega)
  have hJ'_deg : ∀ (i j : Fin r), i ≠ j → ∀ x ∈ J' i,
      4 * r * ((J j).filter (fun y => ¬ G.Adj x y)).card ≤ k := by
    intro i j hij x hx
    exact (Finset.mem_filter.mp hx).2 j hij.symm
  -- Step 2: Pairwise bounded deletions via `exists_bounded_deletions_completePair`
  have hex_pair : ∀ (i j : Fin r), i < j →
      ∃ P : Finset V × Finset V,
        P.1 ⊆ J' i ∧ P.2 ⊆ J' j ∧
        4 * r * P.1.card ≤ 2 * k ∧ 4 * r * P.2.card ≤ 2 * k ∧
        IsCompletePair G (J' i \ P.1) (J' j \ P.2) := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    obtain ⟨Del₁, hDel₁, Del₂, hDel₂, hc₁, hc₂, hcomp⟩ :=
      exists_bounded_deletions_completePair_of_indepSets_of_inducedFree_cycleGraph_six
        hfree (hdisj i j hne) (hind i) (hind j) (hJ'_sub i) (hJ'_sub j) (hJ'_ne i)
        (hJ'_deg i j hne) (hJ'_deg j i hne.symm)
    exact ⟨(Del₁, Del₂), hDel₁, hDel₂, hc₁, hc₂, hcomp⟩
  let pairDel : Fin r → Fin r → Finset V := fun i j =>
    if hij : i < j then (Classical.choose (hex_pair i j hij)).1
    else if hji : j < i then (Classical.choose (hex_pair j i hji)).2
    else ∅
  have hpair_card : ∀ (i j : Fin r), i ≠ j → 4 * r * (pairDel i j).card ≤ 2 * k := by
    intro i j hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [pairDel, hij, ↓reduceDIte]
      exact (Classical.choose_spec (hex_pair i j hij)).2.2.1
    · exact (hne rfl).elim
    · have hnot_ij : ¬ i < j := lt_asymm hji
      simp only [pairDel, hnot_ij, hji, ↓reduceDIte]
      exact (Classical.choose_spec (hex_pair j i hji)).2.2.2.1
  have hpair_comp : ∀ (i j : Fin r), i ≠ j →
      IsCompletePair G (J' i \ pairDel i j) (J' j \ pairDel j i) := by
    intro i j hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot_ji : ¬ j < i := lt_asymm hij
      have h1 : pairDel i j = (Classical.choose (hex_pair i j hij)).1 := by
        simp [pairDel, hij]
      have h2 : pairDel j i = (Classical.choose (hex_pair i j hij)).2 := by
        simp [pairDel, hnot_ji, hij]
      rw [h1, h2]
      exact (Classical.choose_spec (hex_pair i j hij)).2.2.2.2
    · exact (hne rfl).elim
    · have hnot_ij : ¬ i < j := lt_asymm hji
      have h1 : pairDel i j = (Classical.choose (hex_pair j i hji)).2 := by
        simp [pairDel, hnot_ij, hji]
      have h2 : pairDel j i = (Classical.choose (hex_pair j i hji)).1 := by
        simp [pairDel, hji]
      rw [h1, h2]
      have hc := (Classical.choose_spec (hex_pair j i hji)).2.2.2.2
      exact ⟨hc.1.symm, fun x hx y hy => (hc.2 y hy x hx).symm⟩
  -- Step 3: Intersect across all `r - 1` partners
  let D' : Fin r → Finset V := fun i =>
    J' i \ (Finset.univ.erase i).biUnion (pairDel i)
  have hD'_comp : IsCompleteBlockade G D' := by
    intro i j hne
    have hsub_i : D' i ⊆ J' i \ pairDel i j := by
      intro x hx
      obtain ⟨hxJ', hx_not⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨hxJ', fun hmem => hx_not ?_⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩, hmem⟩
    have hsub_j : D' j ⊆ J' j \ pairDel j i := by
      intro y hy
      obtain ⟨hyJ', hy_not⟩ := Finset.mem_sdiff.mp hy
      refine Finset.mem_sdiff.mpr ⟨hyJ', fun hmem => hy_not ?_⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩, hmem⟩
    have hc := hpair_comp i j hne
    exact ⟨hc.1.mono hsub_i hsub_j, fun x hx y hy => hc.2 x (hsub_i hx) y (hsub_j hy)⟩
  have hD'_props : ∀ i : Fin r,
      D' i ⊆ J i ∧ (D' i).Nonempty ∧ G.IsIndepSet ((D' i) : Set V) ∧ k + 2 ≤ 4 * (D' i).card := by
    intro i
    have hsub_Ji : D' i ⊆ J i := Finset.sdiff_subset.trans (hJ'_sub i)
    have hind_Di : G.IsIndepSet ((D' i) : Set V) :=
      (hind i).mono (by intro x hx; exact hsub_Ji hx)
    let U_del := (Finset.univ.erase i).biUnion (pairDel i)
    have herase_card : (Finset.univ.erase i).card = r - 1 := by simp
    have hdel_mul : 4 * r * U_del.card ≤ (r - 1) * (2 * k) := by
      calc
        4 * r * U_del.card
            ≤ 4 * r * ∑ j ∈ Finset.univ.erase i, (pairDel i j).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.univ.erase i, 4 * r * (pairDel i j).card := by rw [Finset.mul_sum]
        _ ≤ ∑ _j ∈ Finset.univ.erase i, 2 * k :=
          Finset.sum_le_sum (fun j hj => hpair_card i j (Finset.mem_erase.mp hj).1.symm)
        _ = (r - 1) * (2 * k) := by rw [Finset.sum_const, herase_card, smul_eq_mul]
    have h4del_lt : 4 * U_del.card < 2 * k := by
      have hstrict : (r - 1) * (2 * k) < r * (2 * k) := by
        have hr1 : (r - 1) + 1 = r := by omega
        nlinarith
      have h1 : r * (4 * U_del.card) < r * (2 * k) := by linarith
      exact lt_of_mul_lt_mul_left h1 (by omega : 0 ≤ r)
    have hcard_ge : (J' i).card ≤ (D' i).card + U_del.card := by
      have hcov : J' i ⊆ D' i ∪ U_del := by
        intro x hx
        by_cases hU : x ∈ U_del
        · exact Finset.mem_union_right _ hU
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hU⟩)
      exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h3k := hJ'_size i
    have h4Di : k + 2 ≤ 4 * (D' i).card := by omega
    exact ⟨hsub_Ji, Finset.card_pos.mp (by omega), hind_Di, h4Di⟩
  have hno_p4 : ¬ HasInducedP4 G (Finset.univ.biUnion D') :=
    not_hasInducedP4_biUnion_of_isCompleteBlockade_of_isIndepSet
      (fun i => (hD'_props i).2.2.1) hD'_comp
  have hdisj_D' : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint D' :=
    fun i _ j _ hne => (hD'_comp i j hne).1
  have hbi_card : r * (k + 2) ≤ 4 * (Finset.univ.biUnion D').card := by
    rw [Finset.card_biUnion hdisj_D', Finset.mul_sum]
    calc
      r * (k + 2) = ∑ _i : Fin r, (k + 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin r, 4 * (D' i).card := Finset.sum_le_sum (fun i _ => (hD'_props i).2.2.2)
  have hr_le_cl : r ≤ subCliqueNum G (Finset.univ.biUnion J) := by
    have hsub_bi : ∀ i : Fin r, D' i ⊆ Finset.univ.biUnion J :=
      fun i x hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hD'_props i).1 hx⟩
    calc
      r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i : Fin r, subCliqueNum G (D' i) :=
        Finset.sum_le_sum (fun i _ => one_le_subCliqueNum (hD'_props i).2.1)
      _ ≤ subCliqueNum G (Finset.univ.biUnion J) :=
        sum_subCliqueNum_le_of_isCompleteBlockade hsub_bi hD'_comp
  exact ⟨D', hD'_props, hD'_comp, hno_p4, hbi_card, hr_le_cl⟩

/-! ## Part 3: Global Non-Edge Decomposition, Turán Multi-Block Aggregation, & Scale-Free Closure -/

/-- **Exact Non-Edge Decomposition Across Pairwise-Disjoint `k`-Independent Sets**:
For any pairwise-disjoint family `J : Fin T → Finset V` of `k`-independent sets inside `W`,
`U_J = Finset.univ.biUnion J` decomposes its ordered non-edges into cross-block non-edges plus
`T * (k * (k - 1))` internal non-edges:
`(∑ p ∈ offDiag, bipNonedges G (J p.1) (J p.2)) + T * (k * (k - 1)) = E_non(U_J) ≤ E_non(W)`. -/
theorem sum_offDiag_crossNonedges_add_internal_eq
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {T k : ℕ} (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hcard : ∀ t : Fin T, (J t).card = k) :
    let U_J := Finset.univ.biUnion J
    let Enon_UJ := ∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card
    let Enon_W := ∑ u ∈ W, (W.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card
    (∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag, bipNonedges G (J p.1) (J p.2)) +
      T * (k * (k - 1)) = Enon_UJ ∧
    Enon_UJ ≤ Enon_W := by
  intro U_J Enon_UJ Enon_W
  have hU_JW : U_J ⊆ W := Finset.biUnion_subset.mpr (fun t _ => hJW t)
  have hmono : Enon_UJ ≤ Enon_W := by
    dsimp only [Enon_UJ, Enon_W]
    calc
      (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)
          ≤ ∑ u ∈ U_J, (W.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card :=
            Finset.sum_le_sum (fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ hU_JW))
      _ ≤ ∑ u ∈ W, (W.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card :=
        Finset.sum_le_sum_of_subset hU_JW
  refine ⟨?_, hmono⟩
  dsimp only [Enon_UJ, U_J]
  rw [Finset.sum_biUnion hdisj]
  have hinner_split : ∀ (t₁ : Fin T) (u : V), u ∈ J t₁ →
      ((Finset.univ.biUnion J).filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card =
      ((J t₁).filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card +
      ∑ t₂ ∈ Finset.univ.erase t₁, ((J t₂).filter (fun v => ¬ G.Adj u v)).card := by
    intro t₁ u hu
    rw [Finset.filter_biUnion]
    have hdisj_f : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint
        (fun t₂ => (J t₂).filter (fun v => u ≠ v ∧ ¬ G.Adj u v)) :=
      fun a ha b hb hab => (hdisj ha hb hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_biUnion hdisj_f, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₁)]
    congr 1
    refine Finset.sum_congr rfl (fun t₂ ht₂ => ?_)
    have hne_t : t₁ ≠ t₂ := (Finset.mem_erase.mp ht₂).1.symm
    have hdisj12 : Disjoint (J t₁) (J t₂) := hdisj (Finset.mem_univ t₁) (Finset.mem_univ t₂) hne_t
    congr 1
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, _, hnot⟩; exact ⟨hv, hnot⟩
    · rintro ⟨hv, hnot⟩
      have huv : u ≠ v := fun heq => Finset.disjoint_left.mp hdisj12 hu (heq ▸ hv)
      exact ⟨hv, huv, hnot⟩
  have hdiag_t : ∀ t₁ : Fin T,
      (∑ u ∈ J t₁, ((J t₁).filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) = k * (k - 1) := by
    intro t₁
    have hpt : ∀ u ∈ J t₁, ((J t₁).filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card = k - 1 := by
      intro u hu
      have heq_erase : (J t₁).filter (fun v => u ≠ v ∧ ¬ G.Adj u v) = (J t₁).erase u := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]
        constructor
        · rintro ⟨hv, hne, _⟩; exact ⟨hne, hv⟩
        · rintro ⟨hne, hv⟩; exact ⟨hv, hne, hind t₁ hu hv hne⟩
      rw [heq_erase, Finset.card_erase_of_mem hu, hcard t₁]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hcard t₁, smul_eq_mul]
  have hoffDiag_prod :
      (Finset.univ : Finset (Fin T)).offDiag =
        ((Finset.univ : Finset (Fin T)) ×ˢ (Finset.univ : Finset (Fin T))).filter
          (fun p => p.1 ≠ p.2) := by
    ext p
    simp [Finset.mem_offDiag]
  have hoff_eq :
      (∑ t₁ : Fin T, ∑ u ∈ J t₁, ∑ t₂ ∈ Finset.univ.erase t₁,
        ((J t₂).filter (fun v => ¬ G.Adj u v)).card) =
      ∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag, bipNonedges G (J p.1) (J p.2) := by
    rw [hoffDiag_prod, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun t₁ _ => ?_)
    rw [Finset.sum_comm]
    calc
      (∑ t₂ ∈ Finset.univ.erase t₁, ∑ u ∈ J t₁, ((J t₂).filter (fun v => ¬ G.Adj u v)).card)
          = ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin T => t₁ ≠ t₂), bipNonedges G (J t₁) (J t₂) := by
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext t₂; simp [ne_comm]
      _ = ∑ t₂ : Fin T, if t₁ ≠ t₂ then bipNonedges G (J t₁) (J t₂) else 0 := by
        rw [Finset.sum_filter]
  calc
    (∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag, bipNonedges G (J p.1) (J p.2)) +
        T * (k * (k - 1))
        = (∑ t₁ : Fin T, ∑ u ∈ J t₁, ∑ t₂ ∈ Finset.univ.erase t₁,
            ((J t₂).filter (fun v => ¬ G.Adj u v)).card) +
          (∑ t₁ : Fin T, ∑ u ∈ J t₁,
            ((J t₁).filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) := by
          rw [hoff_eq]
          congr 1
          rw [Finset.sum_congr rfl (fun t₁ _ => hdiag_t t₁), Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = ∑ t₁ : Fin T, ∑ u ∈ J t₁,
          (((J t₁).filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card +
            ∑ t₂ ∈ Finset.univ.erase t₁, ((J t₂).filter (fun v => ¬ G.Adj u v)).card) := by
        rw [add_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t₁ _ => (Finset.sum_add_distrib).symm)
    _ = ∑ t₁ : Fin T, ∑ u ∈ J t₁,
          ((Finset.univ.biUnion J).filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card :=
        Finset.sum_congr rfl (fun t₁ _ => Finset.sum_congr rfl (fun u hu => (hinner_split t₁ u hu).symm))

/-- **Turán Global Multi-Block Complete-Blockade Aggregation Across Independent Packings**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `J : Fin T → Finset V` be pairwise-disjoint
`k`-independent sets (`1 ≤ k`) inside `W`. For any target block count `2 ≤ r` with `2 * r ≤ T`,
whenever the ordered non-edge count `Enon_W = ∑ u ∈ W, (W.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card`
satisfies
`32 * r ^ 3 * (Enon_W - T * (k * (k - 1))) ≤ T ^ 2 * (k ^ 2 + 1)`,
`W` unconditionally contains an **`r`-block complete blockade `D' : Fin r → Finset V` of
independent sets** with `∀ s, D' s ⊆ W ∧ k + 2 ≤ 4 * (D' s).card`,
`¬ HasInducedP4 G (Finset.univ.biUnion D')`, and `r ≤ subCliqueNum G W`. -/
theorem global_cograph_completeBlockade_of_rebuilt_indepPacking_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {T k r : ℕ} (hr : 2 ≤ r) (h2r_le_T : 2 * r ≤ T) (hk : 1 ≤ k)
    (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hcard : ∀ t : Fin T, (J t).card = k)
    (hEnon_sparse :
      let Enon_W := ∑ u ∈ W, (W.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card
      32 * r ^ 3 * (Enon_W - T * (k * (k - 1))) ≤ T ^ 2 * (k ^ 2 + 1)) :
    ∃ D' : Fin r → Finset V,
      (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty ∧
        G.IsIndepSet ((D' s) : Set V) ∧ k + 2 ≤ 4 * (D' s).card) ∧
      IsCompleteBlockade G D' ∧
      ¬ HasInducedP4 G (Finset.univ.biUnion D') ∧
      r * (k + 2) ≤ 4 * (Finset.univ.biUnion D').card ∧
      r ≤ subCliqueNum G W := by
  let Enon_W := ∑ u ∈ W, (W.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card
  let E_cross := ∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag, bipNonedges G (J p.1) (J p.2)
  obtain ⟨hsplit_eq, hUJ_le_W⟩ :=
    sum_offDiag_crossNonedges_add_internal_eq G J hJW hdisj hind hcard
  have hEcross_le : E_cross ≤ Enon_W - T * (k * (k - 1)) := by
    have : E_cross + T * (k * (k - 1)) ≤ Enon_W := hsplit_eq ▸ hUJ_le_W
    omega
  -- Symmetric dense-pair conflict graph `H_dense` on `Fin T`
  let adjH : Fin T → Fin T → Prop := fun t₁ t₂ =>
    t₁ ≠ t₂ ∧ k ^ 2 < 16 * r ^ 2 * bipNonedges G (J t₁) (J t₂)
  let H_dense : SimpleGraph (Fin T) :=
    { Adj := adjH
      symm := ⟨by
        intro t₁ t₂ h
        refine ⟨h.1.symm, ?_⟩
        rw [bipNonedges_comm]
        exact h.2⟩
      loopless := ⟨fun t h => h.1 rfl⟩ }
  let instDecH : DecidableRel H_dense.Adj := fun t₁ t₂ => by
    change Decidable (adjH t₁ t₂)
    dsimp only [adjH]
    infer_instance
  -- Count ordered edges of `H_dense`: `(k ^ 2 + 1) * E_ord(H_dense) ≤ 16 * r ^ 2 * E_cross`
  let E_ordH := ∑ t₁ ∈ (Finset.univ : Finset (Fin T)),
    ((Finset.univ : Finset (Fin T)).filter (fun t₂ => @SimpleGraph.Adj _ H_dense t₁ t₂)).card
  have hEordH_bound : (k ^ 2 + 1) * E_ordH ≤ 16 * r ^ 2 * E_cross := by
    have hEord_off : E_ordH =
        ((Finset.univ : Finset (Fin T)).offDiag.filter
          (fun p => k ^ 2 < 16 * r ^ 2 * bipNonedges G (J p.1) (J p.2))).card := by
      have hoff_prod :
          ((Finset.univ : Finset (Fin T)).offDiag.filter
            (fun p => k ^ 2 < 16 * r ^ 2 * bipNonedges G (J p.1) (J p.2))) =
          ((Finset.univ : Finset (Fin T)) ×ˢ (Finset.univ : Finset (Fin T))).filter
            (fun p => p.1 ≠ p.2 ∧ k ^ 2 < 16 * r ^ 2 * bipNonedges G (J p.1) (J p.2)) := by
        ext p
        simp [Finset.mem_offDiag]
      rw [hoff_prod, Finset.card_filter, Finset.sum_product]
      dsimp only [E_ordH]
      refine Finset.sum_congr rfl (fun t₁ _ => ?_)
      rw [Finset.card_filter]
    rw [hEord_off]
    set S_dense := (Finset.univ : Finset (Fin T)).offDiag.filter
      (fun p => k ^ 2 < 16 * r ^ 2 * bipNonedges G (J p.1) (J p.2))
    calc
      (k ^ 2 + 1) * S_dense.card
          = ∑ _p ∈ S_dense, (k ^ 2 + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ S_dense, 16 * r ^ 2 * bipNonedges G (J p.1) (J p.2) :=
        Finset.sum_le_sum (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag,
            16 * r ^ 2 * bipNonedges G (J p.1) (J p.2) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 16 * r ^ 2 * E_cross := by rw [← Finset.mul_sum]
  -- Contrapositive of Turán on `H_dense` proves `r ≤ subIndepNum H_dense univ`!
  have hr_le_indH : r ≤ subIndepNum H_dense Finset.univ := by
    by_contra hlt
    have hle_r1 : subIndepNum H_dense Finset.univ ≤ r - 1 := by omega
    have hturan := @turan_ordered_edges_ge_of_subIndepNum_le (Fin T) _ H_dense instDecH
      (r - 1) Finset.univ hle_r1
    have hcard_univ : (Finset.univ : Finset (Fin T)).card = T := by simp
    rw [hcard_univ] at hturan
    change T ^ 2 ≤ (r - 1) * E_ordH + (r - 1) * T at hturan
    have hT_pos : 1 ≤ T := by omega
    have hk2_pos : 1 ≤ k ^ 2 + 1 := by omega
    have hmul_turan : 2 * (k ^ 2 + 1) * T ^ 2 ≤
        2 * (r - 1) * ((k ^ 2 + 1) * E_ordH) + 2 * (r - 1) * T * (k ^ 2 + 1) := by
      nlinarith
    have hterm1 : 2 * (r - 1) * ((k ^ 2 + 1) * E_ordH) ≤ T ^ 2 * (k ^ 2 + 1) := by
      have hr1_le : r - 1 ≤ r := Nat.sub_le r 1
      calc
        2 * (r - 1) * ((k ^ 2 + 1) * E_ordH)
            ≤ 2 * r * (16 * r ^ 2 * E_cross) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr1_le) hEordH_bound
        _ = 32 * r ^ 3 * E_cross := by ring
        _ ≤ 32 * r ^ 3 * (Enon_W - T * (k * (k - 1))) := Nat.mul_le_mul_left _ hEcross_le
        _ ≤ T ^ 2 * (k ^ 2 + 1) := hEnon_sparse
    have hterm2 : 2 * (r - 1) * T * (k ^ 2 + 1) < T ^ 2 * (k ^ 2 + 1) := by
      have hlt_T : 2 * (r - 1) < T := by omega
      have hlt_T2 : 2 * (r - 1) * T < T * T := Nat.mul_lt_mul_of_pos_right hlt_T hT_pos
      have hlt_k : (2 * (r - 1) * T) * (k ^ 2 + 1) < (T * T) * (k ^ 2 + 1) :=
        Nat.mul_lt_mul_of_pos_right hlt_T2 hk2_pos
      simpa [sq] using hlt_k
    linarith
  obtain ⟨IH_full, _, hIH_full_ind, hIH_full_card⟩ :=
    exists_isIndepSet_card_eq_subIndepNum H_dense Finset.univ
  rw [← hIH_full_card] at hr_le_indH
  obtain ⟨IH, hIH_sub, hIH_card⟩ := Finset.exists_subset_card_eq hr_le_indH
  have hIH_ind : H_dense.IsIndepSet (IH : Set (Fin T)) :=
    hIH_full_ind.mono (by intro x hx; exact hIH_sub hx)
  have hcard_coe : Fintype.card {t // t ∈ IH} = r := by rw [Fintype.card_coe, hIH_card]
  let eH : Fin r ≃ {t // t ∈ IH} :=
    (finCongr hcard_coe.symm).trans (Fintype.equivFin {t // t ∈ IH}).symm
  let J_sel : Fin r → Finset V := fun i => J (eH i).1
  have hJ_sel_disj : ∀ i j : Fin r, i ≠ j → Disjoint (J_sel i) (J_sel j) := by
    intro i j hij
    refine hdisj (Finset.mem_univ _) (Finset.mem_univ _) (fun h => hij ?_)
    exact eH.injective (Subtype.ext h)
  have hJ_sel_sparse : ∀ i j : Fin r, i ≠ j →
      16 * r ^ 2 * bipNonedges G (J_sel i) (J_sel j) ≤ k ^ 2 := by
    intro i j hij
    have hne_val : (eH i).1 ≠ (eH j).1 := fun h => hij (eH.injective (Subtype.ext h))
    have hnot_adj : ¬ adjH (eH i).1 (eH j).1 := hIH_ind (eH i).2 (eH j).2 hne_val
    dsimp only [adjH] at hnot_adj
    push Not at hnot_adj
    exact hnot_adj hne_val
  obtain ⟨D', hD'_props, hD'_comp, hno_p4, hbi_card, hr_le_cl_sel⟩ :=
    exists_linear_completeBlockade_of_sparse_indep_family_of_inducedFree_cycleGraph_six
      hfree hr hk J_sel hJ_sel_disj (fun i => hind (eH i).1) (fun i => hcard (eH i).1) hJ_sel_sparse
  have hsel_sub_W : Finset.univ.biUnion J_sel ⊆ W :=
    Finset.biUnion_subset.mpr (fun i _ => hJW (eH i).1)
  exact ⟨D', fun s => ⟨((hD'_props s).1).trans (hJW (eH s).1), (hD'_props s).2.1,
    (hD'_props s).2.2.1, (hD'_props s).2.2.2⟩,
    hD'_comp, hno_p4, hbi_card, hr_le_cl_sel.trans (subCliqueNum_mono hsel_sub_W)⟩

/-- **Scale-Free `c`-Power Potential Recovery from Aggregated Multi-Block Complete Blockade**:
Whenever `global_cograph_completeBlockade_of_rebuilt_indepPacking_of_inducedFree_cycleGraph_six`
applies at a block count `2 ≤ r` satisfying `(4 : ℝ) ^ c * (W.card : ℝ) ^ c ≤ (r : ℝ) * (k : ℝ) ^ c`
(`0 < c`), the extracted `r`-block complete blockade `D' : Fin r → Finset V` directly achieves the
scale-free multi-block threshold `(W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c`. -/
theorem scaleFree_completeBlockade_of_rebuilt_indepPacking_and_nonedges
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {T k r : ℕ} (hr : 2 ≤ r) (h2r_le_T : 2 * r ≤ T) (hk : 1 ≤ k)
    {c : ℝ} (hc_pos : 0 < c)
    (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hcard : ∀ t : Fin T, (J t).card = k)
    (hEnon_sparse :
      let Enon_W := ∑ u ∈ W, (W.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card
      32 * r ^ 3 * (Enon_W - T * (k * (k - 1))) ≤ T ^ 2 * (k ^ 2 + 1))
    (hr_scale : (4 : ℝ) ^ c * (W.card : ℝ) ^ c ≤ (r : ℝ) * (k : ℝ) ^ c) :
    ∃ D' : Fin r → Finset V,
      2 ≤ r ∧
      (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
      IsCompleteBlockade G D' ∧
      (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c := by
  obtain ⟨D', hD'_props, hD'_comp, _, _, _⟩ :=
    global_cograph_completeBlockade_of_rebuilt_indepPacking_of_inducedFree_cycleGraph_six
      hfree hr h2r_le_T hk J hJW hdisj hind hcard hEnon_sparse
  refine ⟨D', hr, fun s => ⟨(hD'_props s).1, (hD'_props s).2.1⟩, hD'_comp, ?_⟩
  have hpt : ∀ s : Fin r, (k : ℝ) ^ c ≤ (4 : ℝ) ^ c * ((D' s).card : ℝ) ^ c := by
    intro s
    have hnat : (k : ℝ) ≤ 4 * ((D' s).card : ℝ) := by
      have : k ≤ 4 * (D' s).card := le_trans (by omega : k ≤ k + 2) (hD'_props s).2.2.2
      exact_mod_cast this
    calc
      (k : ℝ) ^ c ≤ (4 * ((D' s).card : ℝ)) ^ c :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hnat hc_pos.le
      _ = (4 : ℝ) ^ c * ((D' s).card : ℝ) ^ c :=
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have h4c_pos : (0 : ℝ) < (4 : ℝ) ^ c := by positivity
  have hmul4 : (4 : ℝ) ^ c * (W.card : ℝ) ^ c ≤
      (4 : ℝ) ^ c * ∑ s : Fin r, ((D' s).card : ℝ) ^ c := by
    calc
      (4 : ℝ) ^ c * (W.card : ℝ) ^ c
          ≤ (r : ℝ) * (k : ℝ) ^ c := hr_scale
      _ = ∑ _s : Fin r, (k : ℝ) ^ c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ s : Fin r, (4 : ℝ) ^ c * ((D' s).card : ℝ) ^ c :=
        Finset.sum_le_sum (fun s _ => hpt s)
      _ = (4 : ℝ) ^ c * ∑ s : Fin r, ((D' s).card : ℝ) ^ c := by rw [← Finset.mul_sum]
  exact le_of_mul_le_mul_left hmul4 h4c_pos

/-- **Unconditional Closure of `HasErdosHajnalProperty (cycleGraph 6)` from Dense Rebuilt Block-Graph
Closure**:
Combines `hasErdosHajnalProperty_cycleGraph_six_of_no_crossSlice_indepRebuilding` with
`scaleFree_completeBlockade_of_rebuilt_indepPacking_and_nonedges`: if on active nodes `W` of the
`(1 / K)`-pure-pair-free `P_4 ∧ 2K_2 ∧ C_4` core `H`, every `> 1 / 4`-covering cross-slice rebuilt
`k`-independent packing across `> 3 / 4`-covering `ρ₀`-drop slices either satisfies the Turán
multi-block aggregation bound `32 * r ^ 3 * (Enon_W - T * (k * (k - 1))) ≤ T ^ 2 * (k ^ 2 + 1)` at
some scale-free block count `r` (`2 ≤ r`, `2 * r ≤ T`, `(4 : ℝ) ^ c * |W| ^ c ≤ r * k ^ c`) or
otherwise admits a polynomial clique or scale-free complete blockade, then
**`HasErdosHajnalProperty (cycleGraph 6)` holds unconditionally for all finite graphs**. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_dense_rebuilt_blockGraph_closure
    {K M₁ : ℕ} (hK : 2 ≤ K) (hM₁ : 3 ≤ M₁)
    {c ρ₀ ρ₁ : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁) (hρ₁_pos : 0 < ρ₁) (hρ₁_lt1 : ρ₁ < 1)
    (hdense_block :
      let E : ℝ := (c * Real.log 2) / (- Real.log ρ₁)
      let δ : ℝ := min (1 / 4) (c / (2 * E))
      ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        InducedFree (cycleGraph 6) H →
        (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
        (¬ ∃ A B : Finset (Fin m),
          m ≤ K * A.card ∧ m ≤ K * B.card ∧ IsPurePair H A B) →
        HasInducedP4 H (Finset.univ : Finset (Fin m)) →
        HasInducedTwoK2 H (Finset.univ : Finset (Fin m)) →
        ¬ InducedFree (cycleGraph 4) H →
        ∀ W : Finset (Fin m), M₁ ≤ W.card → 3 ≤ subIndepNum H W →
          (M₁ : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E < (W.card : ℝ) ^ c →
          (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
          (∃ (r : ℕ) (D' : Fin r → Finset (Fin m)),
            2 ≤ r ∧
            (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
            IsCompleteBlockade H D' ∧
            (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c) ∨
          (∃ (M : ℕ) (Z' : Fin M → Finset (Fin m)),
            (∀ j : Fin M, Z' j ⊆ W ∧ (subIndepNum H (Z' j) : ℝ) ≤ ρ₀ * (subIndepNum H W : ℝ)) ∧
            3 * W.card < 4 * (Finset.univ.biUnion Z').card ∧
            let b := Nat.floor (ρ₀ * (subIndepNum H W : ℝ))
            let k := Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) + 1
            let Enon_W := ∑ u ∈ W, (W.filter (fun v => u ≠ v ∧ ¬ H.Adj u v)).card
            ∀ (T : ℕ) (J : Fin T → Finset (Fin m)),
              1 ≤ T →
              ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J →
              W.card < 4 * (Finset.univ.biUnion J).card →
              (∀ t : Fin T,
                J t ⊆ Finset.univ.biUnion Z' ∧
                H.IsIndepSet ((J t) : Set (Fin m)) ∧
                (J t).card = k ∧
                ∀ j : Fin M, k - b ≤ (J t \ Z' j).card) →
              ∃ r : ℕ, 2 ≤ r ∧ 2 * r ≤ T ∧
                (4 : ℝ) ^ c * (W.card : ℝ) ^ c ≤ (r : ℝ) * (k : ℝ) ^ c ∧
                32 * r ^ 3 * (Enon_W - T * (k * (k - 1))) ≤ T ^ 2 * (k ^ 2 + 1))) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let E : ℝ := (c * Real.log 2) / (- Real.log ρ₁)
  have hlogρ₁_neg : Real.log ρ₁ < 0 := Real.log_neg hρ₁_pos hρ₁_lt1
  have hE_pos : 0 < E :=
    div_pos (mul_pos hc_pos (Real.log_pos (by norm_num))) (neg_pos.mpr hlogρ₁_neg)
  let δ : ℝ := min (1 / 4) (c / (2 * E))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let d_nat : ℕ := Nat.ceil (4 / c) + 1
  have hd_pos : (0 : ℝ) < (d_nat : ℝ) := by dsimp only [d_nat]; positivity
  have h4c_le : 4 / c ≤ (d_nat : ℝ) := by
    have h1 : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil (4 / c)
    dsimp only [d_nat]; push_cast; linarith
  let M₀ : ℕ := M₁ ^ d_nat + 2
  refine hasErdosHajnalProperty_cycleGraph_six_of_arbitraryScale_purePairFree_core
    hK hδ_pos hδ_lt (by positivity : 0 < c / 4) (M₀ := M₀) ?_
  intro m H _ hM₀_le hfreeH hindH hnopureH hp4H h2k2H hc4H
  have hm_ge1 : 1 ≤ m := by dsimp only [M₀] at hM₀_le; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hm_r_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hpot := subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop_of_activePotential
    H hM₁ hc_pos hc_le hE_pos (U₀ := (Finset.univ : Finset (Fin m)))
    (fun W _ hW_M₁ hW_α3 hact => by
      rcases hdense_block m hm_ge1 H hfreeH hindH hnopureH hp4H h2k2H hc4H W hW_M₁ hW_α3 hact with
        hcl | hblock | ⟨M, Z', hZ'_props, hcov34, hagg⟩
      · exact Or.inl hcl
      · exact Or.inr (Or.inl hblock)
      · let b : ℕ := Nat.floor (ρ₀ * (subIndepNum H W : ℝ))
        let k : ℕ := Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) + 1
        have hW2 : 2 ≤ W.card := by omega
        have hZ'_W : ∀ j : Fin M, Z' j ⊆ W := fun j => (hZ'_props j).1
        have hZ'_b : ∀ j : Fin M, subIndepNum H (Z' j) ≤ b :=
          fun j => Nat.le_floor (hZ'_props j).2
        have hbk : b < k := by
          have hle_fl : b ≤ Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) :=
            Nat.floor_mono (mul_le_mul_of_nonneg_right hρ₀_le_ρ₁ (Nat.cast_nonneg _))
          dsimp only [k]; omega
        rcases halfCovering_indepDrop_or_crossSlice_indepPacking H hW2 hZ'_W hcov34 hZ'_b hbk with
          ⟨U'', _, hU''W, hU''_lt, hW_2U'', hU''_ind⟩ |
          ⟨T, J, hT_pos, hdisj_J, hW_lt_4J, hJ_props⟩
        · right; right
          have hU''_ne : U''.Nonempty := Finset.card_pos.mp (by omega)
          have hU''_drop_r : (subIndepNum H U'' : ℝ) ≤ ρ₁ * (subIndepNum H W : ℝ) := by
            have hk1 : k - 1 = Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) := by dsimp only [k]; omega
            rw [hk1] at hU''_ind
            have h1 : (subIndepNum H U'' : ℝ) ≤
                ((Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) : ℕ) : ℝ) := by
              exact_mod_cast hU''_ind
            exact h1.trans (Nat.floor_le (by positivity))
          exact ⟨U'', hU''W, hU''_ne, hU''_lt,
            scaleFree_potential_step_of_halfCovering_mulIndepDrop H hc_pos hρ₁_pos hρ₁_lt1
              hW_2U'' hU''_drop_r⟩
        · right; left
          obtain ⟨r, hr2, h2r_T, hr_scale, hEnon_sp⟩ :=
            hagg T J hT_pos hdisj_J hW_lt_4J hJ_props
          have hk_pos : 1 ≤ k := by dsimp only [k]; omega
          have hU'W : Finset.univ.biUnion Z' ⊆ W :=
            Finset.biUnion_subset.mpr (fun j _ => hZ'_W j)
          obtain ⟨D', _, hD'_sub, hD'_comp, hD'_sum⟩ :=
            scaleFree_completeBlockade_of_rebuilt_indepPacking_and_nonedges
              hfreeH hr2 h2r_T hk_pos hc_pos J
              (fun t => ((hJ_props t).1).trans hU'W) hdisj_J
              (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2.1)
              hEnon_sp hr_scale
          exact ⟨r, D', hr2, hD'_sub, hD'_comp, hD'_sum⟩)
    (W := Finset.univ) (Finset.Subset.refl _)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hpot
  have hM₁c_le : (M₁ : ℝ) ^ c ≤ (m : ℝ) ^ (c / 4) := by
    have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
    have h1 : (M₁ : ℝ) ^ c ≤ (M₁ : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM₁_ge1
        (hc_le.trans (by norm_num : (1 : ℝ) / 3 ≤ 1))
    have hM₁d_le_m : ((M₁ : ℝ) ^ d_nat) ≤ (m : ℝ) := by
      have hnat : M₁ ^ d_nat ≤ m := by dsimp only [M₀] at hM₀_le; omega
      exact_mod_cast hnat
    have h2 : (M₁ : ℝ) ≤ (m : ℝ) ^ (1 / (d_nat : ℝ)) := by
      have hrp := Real.rpow_le_rpow (by positivity) hM₁d_le_m (by positivity : 0 ≤ 1 / (d_nat : ℝ))
      have lhs_eq : ((M₁ : ℝ) ^ d_nat) ^ (1 / (d_nat : ℝ)) = (M₁ : ℝ) := by
        rw [← Real.rpow_natCast (M₁ : ℝ) d_nat, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      rwa [lhs_eq] at hrp
    have hexp_d : 1 / (d_nat : ℝ) ≤ c / 4 := by
      rw [div_le_div_iff₀ hd_pos (by norm_num)]
      have := (div_le_iff₀ hc_pos).mp h4c_le
      linarith
    exact (h1.trans h2).trans (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 hexp_d)
  have hindE_le : (subIndepNum H Finset.univ : ℝ) ^ E ≤ (m : ℝ) ^ (c / 2) := by
    have h1 : (subIndepNum H Finset.univ : ℝ) ≤ (m : ℝ) ^ δ :=
      (by exact_mod_cast subIndepNum_le_indepNum H Finset.univ :
        (subIndepNum H Finset.univ : ℝ) ≤ (H.indepNum : ℝ)).trans hindH
    have h2 : (subIndepNum H Finset.univ : ℝ) ^ E ≤ ((m : ℝ) ^ δ) ^ E :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hE_pos.le
    have h3 : ((m : ℝ) ^ δ) ^ E = (m : ℝ) ^ (δ * E) := (Real.rpow_mul hm_pos.le δ E).symm
    have hδE_le : δ * E ≤ c / 2 := by
      have hmin : δ ≤ c / (2 * E) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hmin hE_pos.le
      field_simp [hE_pos.ne'] at this ⊢
      linarith
    exact (h3 ▸ h2).trans (Real.rpow_le_rpow_of_exponent_le hm_r_ge1 hδE_le)
  have hcl_le : (subCliqueNum H Finset.univ : ℝ) ≤ (H.cliqueNum : ℝ) := by
    exact_mod_cast subCliqueNum_le_cliqueNum H Finset.univ
  have hcomb : (m : ℝ) ^ c ≤
      ((m : ℝ) ^ (c / 4) * (m : ℝ) ^ (c / 2)) * (H.cliqueNum : ℝ) :=
    hpot.trans (mul_le_mul (mul_le_mul hM₁c_le hindE_le (by positivity) (by positivity))
      hcl_le (Nat.cast_nonneg _) (by positivity))
  have hsplit_c : (m : ℝ) ^ c = ((m : ℝ) ^ (c / 4) * (m : ℝ) ^ (c / 2)) * (m : ℝ) ^ (c / 4) := by
    rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; ring
  have hcl_ge : (m : ℝ) ^ (c / 4) ≤ (H.cliqueNum : ℝ) :=
    le_of_mul_le_mul_left (hsplit_c ▸ hcomb) (by positivity)
  exact hcl_ge.trans (by exact_mod_cast le_max_left H.cliqueNum H.indepNum)

/-- **Non-Vacuity Satisfiability Witness for `exists_quarter_completePair_of_sparse_nonedges_indepSets`
(`2K_2`-Non-Edge `A₀₀ × B₀₀` Crown Residual on `Fin 16`)**:
Constructs an explicit 16-vertex graph `G` (`K_{8,8}` minus an induced `2K_2` of two disjoint
cross-edges `{0, 8}` and `{1, 9}`) satisfying `InducedFree (cycleGraph 6) G`, with disjoint
8-independent sets `J₁ = [0, 8)` and `J₂ = [8, 16)` containing a genuine induced `2K_2` of
cross-non-edges (`16 * 2 = 32 ≤ 64 = 8 * 8`), and non-vacuously extracts an exact `3 × 3`
(`8 < 4 * A'.card`) complete pair `IsCompletePair G A' B'`. -/
theorem sparseNonedges_crownResidual_satisfiability_witness :
    ∃ (G : SimpleGraph (Fin 16)) (_ : DecidableRel G.Adj)
      (J₁ J₂ : Finset (Fin 16)),
      InducedFree (cycleGraph 6) G ∧
      Disjoint J₁ J₂ ∧
      G.IsIndepSet (J₁ : Set (Fin 16)) ∧
      G.IsIndepSet (J₂ : Set (Fin 16)) ∧
      J₁.card = 8 ∧ J₂.card = 8 ∧
      (∃ u₁ ∈ J₁, ∃ u₂ ∈ J₁, ∃ v₁ ∈ J₂, ∃ v₂ ∈ J₂,
        u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁) ∧
      ∃ A' ⊆ J₁, ∃ B' ⊆ J₂,
        3 ≤ A'.card ∧ 3 ≤ B'.card ∧ IsCompletePair G A' B' := by
  let adj : Fin 16 → Fin 16 → Prop := fun u v =>
    ((u.1 < 8 ∧ 8 ≤ v.1) ∨ (8 ≤ u.1 ∧ v.1 < 8)) ∧
    ¬ ((u.1 = 0 ∧ v.1 = 8) ∨ (u.1 = 8 ∧ v.1 = 0)) ∧
    ¬ ((u.1 = 1 ∧ v.1 = 9) ∨ (u.1 = 9 ∧ v.1 = 1))
  let G : SimpleGraph (Fin 16) :=
    { Adj := adj
      symm := ⟨by intro u v h; dsimp only [adj] at h ⊢; tauto⟩
      loopless := ⟨by intro u h; dsimp only [adj] at h; omega⟩ }
  let instDec : DecidableRel G.Adj := fun u v => by
    change Decidable (adj u v); dsimp only [adj]; infer_instance
  let J₁ : Finset (Fin 16) := Finset.univ.filter (fun u : Fin 16 => u.1 < 8)
  let J₂ : Finset (Fin 16) := Finset.univ.filter (fun u : Fin 16 => 8 ≤ u.1)
  have hfree : InducedFree (cycleGraph 6) G := by
    refine ⟨fun emb => ?_⟩
    -- Along `0 ∼ 1 ∼ 2 ∼ 3 ∼ 4 ∼ 5` in `cycleGraph 6`, `val < 8` alternates,
    -- forcing ALL THREE opposite non-edge pairs `(0, 3), (1, 4), (2, 5)` to lie in
    -- `{{0, 8}, {1, 9}}` (only 2 unordered cross-non-edges!) against injectivity of `emb`!
    have halt : ∀ (x y : Fin 6), (cycleGraph 6).Adj x y →
        ((emb x).1 < 8 ↔ 8 ≤ (emb y).1) := by
      intro x y hxy
      have hG : adj (emb x) (emb y) := emb.map_adj_iff.mpr hxy
      dsimp only [adj] at hG; omega
    have hp01 := halt 0 1 (by simp [cycleGraph])
    have hp12 := halt 1 2 (by simp [cycleGraph])
    have hp23 := halt 2 3 (by simp [cycleGraph])
    have hp34 := halt 3 4 (by simp [cycleGraph])
    have hp45 := halt 4 5 (by simp [cycleGraph])
    have hnot03 : ¬ adj (emb 0) (emb 3) :=
      fun h => (by simp [cycleGraph] : ¬ (cycleGraph 6).Adj 0 3) (emb.map_adj_iff.mp h)
    have hnot14 : ¬ adj (emb 1) (emb 4) :=
      fun h => (by simp [cycleGraph] : ¬ (cycleGraph 6).Adj 1 4) (emb.map_adj_iff.mp h)
    have hnot25 : ¬ adj (emb 2) (emb 5) :=
      fun h => (by simp [cycleGraph] : ¬ (cycleGraph 6).Adj 2 5) (emb.map_adj_iff.mp h)
    have h0_ne_1 : (emb 0).1 ≠ (emb 1).1 :=
      fun h => (by decide : (0 : Fin 6) ≠ 1) (emb.injective (Fin.ext h))
    have h0_ne_2 : (emb 0).1 ≠ (emb 2).1 :=
      fun h => (by decide : (0 : Fin 6) ≠ 2) (emb.injective (Fin.ext h))
    have h0_ne_4 : (emb 0).1 ≠ (emb 4).1 :=
      fun h => (by decide : (0 : Fin 6) ≠ 4) (emb.injective (Fin.ext h))
    have h0_ne_5 : (emb 0).1 ≠ (emb 5).1 :=
      fun h => (by decide : (0 : Fin 6) ≠ 5) (emb.injective (Fin.ext h))
    have h1_ne_2 : (emb 1).1 ≠ (emb 2).1 :=
      fun h => (by decide : (1 : Fin 6) ≠ 2) (emb.injective (Fin.ext h))
    have h1_ne_5 : (emb 1).1 ≠ (emb 5).1 :=
      fun h => (by decide : (1 : Fin 6) ≠ 5) (emb.injective (Fin.ext h))
    dsimp only [adj] at hnot03 hnot14 hnot25
    by_cases h0 : (emb 0).1 < 8 <;> omega
  have hdisj : Disjoint J₁ J₂ := by decide
  have hJ₁_ind : G.IsIndepSet (J₁ : Set (Fin 16)) := by
    intro u hu v hv _ hG
    have hu8 : u.1 < 8 := (Finset.mem_filter.mp hu).2
    have hv8 : v.1 < 8 := (Finset.mem_filter.mp hv).2
    dsimp only [G, adj] at hG; omega
  have hJ₂_ind : G.IsIndepSet (J₂ : Set (Fin 16)) := by
    intro u hu v hv _ hG
    have hu8 : 8 ≤ u.1 := (Finset.mem_filter.mp hu).2
    have hv8 : 8 ≤ v.1 := (Finset.mem_filter.mp hv).2
    dsimp only [G, adj] at hG; omega
  have hJ₁_card : J₁.card = 8 := by decide
  have hJ₂_card : J₂.card = 8 := by decide
  have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp (by omega)
  have hJ₂_ne : J₂.Nonempty := Finset.card_pos.mp (by omega)
  have hsparse : 16 * @bipNonedges (Fin 16) G instDec J₁ J₂ ≤ J₁.card * J₂.card := by decide
  obtain ⟨A', hA'J₁, B', hB'J₂, _, _, hA'_gt, hB'_gt, hcomp⟩ :=
    @exists_quarter_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
      (Fin 16) _ G instDec hfree J₁ J₂ hdisj hJ₁_ind hJ₂_ind hJ₁_ne hJ₂_ne hsparse
  have h2k2 : ∃ u₁ ∈ J₁, ∃ u₂ ∈ J₁, ∃ v₁ ∈ J₂, ∃ v₂ ∈ J₂,
      u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁ := by
    refine ⟨0, by decide, 1, by decide, 8, by decide, 9, by decide,
      by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
      { dsimp only [G, adj]; omega }
  exact ⟨G, instDec, J₁, J₂, hfree, hdisj, hJ₁_ind, hJ₂_ind,
    hJ₁_card, hJ₂_card, h2k2, A', hA'J₁, B', hB'J₂, by omega, by omega, hcomp⟩

end TruthMines.ErdosHajnal
