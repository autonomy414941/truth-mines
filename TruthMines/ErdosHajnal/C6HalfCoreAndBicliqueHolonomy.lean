/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6QuotientDropClosure

/-!
# Median Co-Degeneracy Half-Core Dual-Lock, Bipartite `P_4`-Free Biclique Decomposition, and Triangle Holonomy / Induced-`P_5` Obstructions for Single-Forbidden `C_6`

This module advances the single-forbidden `C_6` (`cycleGraph 6`) campaign beyond the two-level
quotient conflict system `H_hard ⊆ H_mod` of `C6QuotientDropClosure.lean` by locking global
non-edge density and minimum-non-degree supersaturation to a single median co-degeneracy threshold
`D_star`, and decomposing sparse cross-block bipartite graphs `G[J_u, J_v]` into exact `P_4`-free
biclique unions vs. cross-block induced-`P_4` / `P_5` anticomplete-wing obstructions:

1. **Median Co-Degeneracy Half-Core Dual-Lock (`D_star`) & Quarter-Core Turán Locking**
   (`orderedNonedges_le_two_mul_of_isCoDegenerate`, `isClique_of_isCoDegenerate_zero`,
   `exists_median_coDegeneracy_dualCore`, `median_halfCore_quarterPacking_or_indepDrop_or_clique`,
   `median_halfCore_turanBlockade_or_indepDrop_or_largeDegeneracy`):
   * Proves `E_non(P) ≤ 2 * D * P.card` on every `D`-co-degenerate vertex set `P` (with exact
     cliquehood at `D = 0`).
   * Selects the minimum threshold `D_star` whose `D_star`-co-degenerate peeled prefix
     `P_star = W \ S_{D_star}` covers `≥ 1 / 2` of `W`: either `D_star = 0` yields a half-sized
     clique `W.card ≤ 2 * subCliqueNum G W`, or `D_star ≥ 1` simultaneously produces a
     `D_star`-co-degenerate half-core `P_star ⊆ W` (`W.card ≤ 2 * P_star.card`,
     `E_non(P_star) ≤ 2 * D_star * P_star.card`, `W.card ≤ 2 * (D_star + 1) * subCliqueNum G W`)
     **and** a `D_star`-minimum-non-degree half-core `S_star ⊆ W` (`W.card < 2 * S_star.card`,
     `∀ u ∈ S_star, D_star ≤ nondeg_{S_star}(u)`) at the **exact same** parameter `D_star`.
   * Packing `k`-independent blocks inside `P_star` either extracts a `≥ 1 / 4`-covering
     independence-drop core `U'' ⊆ W` (`subIndepNum G U'' ≤ k - 1`), closes `W` via Turán
     `32 * r ^ 3` multi-block cograph aggregation, or forces `D_star` strictly above the Turán
     threshold while `S_star` supplies `D_star`-minimum-non-degree supersaturation.
2. **Bipartite `P_4`-Free Exact Biclique Decomposition & Bounded-Degree Core Peeling**
   (`bipartite_p4Free_iff_threeStep_closure`,
   `isCompletePair_and_anticompleteComplement_of_bipartite_p4Free`,
   `bipartite_p4Free_completePair_or_boundedDegCore`,
   `bipartite_matching_ge_of_indepSets`):
   * Characterizes `¬ HasInducedP4 G (A ∪ B)` between disjoint independent sets `(A, B)` via
     3-step bipartite adjacency closure (`a₁ ~ b₁ ∧ a₂ ~ b₁ ∧ a₂ ~ b₂ → a₁ ~ b₂`), proving every
     edge's neighborhood pair `(A(b₀), B(a₀))` is an exact complete pair completely anticomplete to
     the complementary vertices `(A \ A(b₀), B \ B(a₀))`.
   * Peels unbalanced biclique components by induction to extract either an exact `s × s` complete
     pair or bounded-degree sub-blocks `(A_low, B_low)` with max `G`-degree `≤ s - 1` into the
     **full** opposite block after deleting at most `s * (a - |B|) + (s - 1) * (a - |A|)` and
     `s * (a - |A|) + (s - 1) * (a - |B|)` vertices (zero deletions when `|A| = |B| = a`).
3. **Triangle Biclique-Holonomy Untwisting & Induced-`P_4` / `P_5` Third-Block Anticomplete Forcing**
   (`triangle_p4Free_sixWalk_forces_transversalTriangle_of_inducedFree_cycleGraph_six`,
   `bipartite_inducedP4_thirdSet_anticomplete_and_p5_no_common_neighbor_of_inducedFree_cycleGraph_six`,
   `quarterCore_mulIndepDrop_closes_scaleFree_potential`,
   `hasErdosHajnalProperty_cycleGraph_six_of_medianHalfCore_hardConflict_closure`,
   `triangle_twoK22_holonomy_satisfiability_witness`):
   * Proves that across any three pairwise-disjoint independent sets `J₀, J₁, J₂` whose pairwise
     bipartite graphs are `P_4`-free, every closed 6-walk `x₀ ~ y₁ ~ z₂ ~ x'₀ ~ y'₁ ~ z'₂ ~ x₀`
     forces a transversal `3`-clique (`K_3`), ruling out twisted `d · K_{h, h}` holonomy triangles
     (certified on `Fin 12` comparing untwisted vs. odd-holonomy twisted 3-block `2 · K_{2, 2}`).
   * Proves that every induced `P_5` `(b₀, a₁, b₁, a₂, b₂)` inside `G[J₀ ⊔ J₁]` forbids private
     common neighbors of `{b₀, b₂}` anywhere outside `J₀ ∪ J₁` (ruling out 3-block `GQ(2, 2)`
     closures), and packages the unified median-half-core reduction for
     `HasErdosHajnalProperty (cycleGraph 6)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Median Co-Degeneracy Half-Core Dual-Lock (`D_star`) & Quarter-Core Turán Locking -/

/-- **Ordered Non-Edge Upper Bound on `D`-Co-Degenerate Vertex Sets**:
Every `D`-co-degenerate finite vertex set `P` contains at most `2 * D * P.card` ordered non-edges:
`∑ u ∈ P, |{w ∈ P | u ≠ w ∧ ¬ G.Adj u w}| ≤ 2 * D * P.card`. -/
theorem orderedNonedges_le_two_mul_of_isCoDegenerate
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} {P : Finset V} (hdeg : IsCoDegenerate G D P) :
    (P.sum (fun u => (P.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) ≤ 2 * D * P.card := by
  have hrec : ∀ (n : ℕ) (Q : Finset V), Q.card = n → Q ⊆ P →
      (Q.sum (fun u => (Q.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) ≤ 2 * D * Q.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Q hQn hQP
      by_cases hQ_ne : Q.Nonempty
      · obtain ⟨x, hxQ, hxD⟩ := hdeg Q hQP hQ_ne
        let Q' := Q.erase x
        have hQ'_sub : Q' ⊆ Q := Finset.erase_subset x Q
        have hQ'_card : Q'.card + 1 = Q.card := Finset.card_erase_add_one hxQ
        have hih := ih Q'.card (by omega) Q' rfl (hQ'_sub.trans hQP)
        have hsum_split :
            (Q.sum (fun u => (Q.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) =
              (Q'.sum (fun u => (Q.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) +
              (Q.filter (fun w => x ≠ w ∧ ¬ G.Adj x w)).card :=
          (Finset.sum_erase_add Q
            (fun u => (Q.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) hxQ).symm
        have hpoint : ∀ u ∈ Q',
            (Q.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card =
              (Q'.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card +
              (if ¬ G.Adj u x then 1 else 0) := by
          intro u huQ'
          have hux : u ≠ x := Finset.ne_of_mem_erase huQ'
          by_cases hadj : G.Adj u x
          · simp only [hadj, not_true_eq_false, ↓reduceIte, add_zero]
            congr 1
            ext w
            simp only [Q', Finset.mem_filter, Finset.mem_erase]
            refine ⟨fun hw => ⟨⟨fun hwx => hw.2.2 (hwx ▸ hadj), hw.1⟩, hw.2⟩,
              fun hw => ⟨hw.1.2, hw.2⟩⟩
          · simp only [hadj, not_false_eq_true, ↓reduceIte]
            have hins : Q.filter (fun w => u ≠ w ∧ ¬ G.Adj u w) =
                insert x (Q'.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)) := by
              ext w
              simp only [Q', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · intro hw
                by_cases hwx : w = x
                · exact Or.inl hwx
                · exact Or.inr ⟨⟨hwx, hw.1⟩, hw.2⟩
              · rintro (rfl | hw)
                · exact ⟨hxQ, hux, hadj⟩
                · exact ⟨hw.1.2, hw.2⟩
            rw [hins, Finset.card_insert_of_notMem]
            simp only [Q', Finset.mem_filter, Finset.mem_erase, not_and]
            intro h; exact (h.1 rfl).elim
        have hQ'_sum :
            (Q'.sum (fun u => (Q.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) =
              (Q'.sum (fun u => (Q'.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) +
              (Q'.filter (fun u => ¬ G.Adj u x)).card := by
          rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_boole]
          simp
        have hsymm_eq :
            Q'.filter (fun u => ¬ G.Adj u x) = Q.filter (fun w => x ≠ w ∧ ¬ G.Adj x w) := by
          ext w
          simp only [Q', Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun hw => ⟨hw.1.2, hw.1.1.symm, fun h => hw.2 h.symm⟩,
            fun hw => ⟨⟨hw.2.1.symm, hw.1⟩, fun h => hw.2.2 h.symm⟩⟩
        rw [hsum_split, hQ'_sum, hsymm_eq]
        have hmul : 2 * D * Q.card = 2 * D * Q'.card + 2 * D := by
          rw [← hQ'_card]; ring
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hQ_ne
        subst hQ_ne
        simp
  exact hrec P.card P rfl (Finset.Subset.refl P)

/-- **Zero-Co-Degenerate Sets Are Exact Cliques**:
Every `0`-co-degenerate finite set `P` is a clique in `G`. -/
theorem isClique_of_isCoDegenerate_zero
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} (hdeg : IsCoDegenerate G 0 P) :
    G.IsClique (P : Set V) := by
  have hsum := orderedNonedges_le_two_mul_of_isCoDegenerate G hdeg
  simp only [mul_zero, zero_mul, Nat.le_zero, Finset.sum_eq_zero_iff,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hsum
  intro u hu v hv huv
  by_contra hnadj
  exact hsum u hu hv ⟨huv, hnadj⟩

/-- **Median Co-Degeneracy Half-Core Dual-Lock Theorem (`D_star`)**:
For **every** graph `G` and **every** finite vertex set `W`, either:
1. **(Zero-threshold half-clique)**: `W` contains a clique `P₀ ⊆ W` of size `W.card ≤ 2 * P₀.card`
   (so `W.card ≤ 2 * subCliqueNum G W`), or
2. **(Positive median threshold `D_star ≥ 1` dual-lock)**: There exist `1 ≤ D_star`, a
   `D_star`-co-degenerate half-core `P_star ⊆ W`, and a `D_star`-minimum-non-degree half-core
   `S_star ⊆ W` such that **simultaneously**:
   * `W.card ≤ 2 * P_star.card` and `IsCoDegenerate G D_star P_star`,
   * `W.card ≤ 2 * (D_star + 1) * subCliqueNum G W`,
   * `(∑ u ∈ P_star, nondeg_{P_star}(u)) ≤ 2 * D_star * P_star.card` (**global non-edge upper bound**),
   * `W.card < 2 * S_star.card`, and
   * `∀ u ∈ S_star, D_star ≤ nondeg_{S_star}(u)` (**minimum non-degree lower bound at the exact
     same `D_star`**). -/
theorem exists_median_coDegeneracy_dualCore
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) :
    (∃ P₀ ⊆ W, W.card ≤ 2 * P₀.card ∧ G.IsClique (P₀ : Set V) ∧
      W.card ≤ 2 * subCliqueNum G W) ∨
    (∃ (D_star : ℕ) (P_star S_star : Finset V),
      1 ≤ D_star ∧
      P_star ⊆ W ∧ W.card ≤ 2 * P_star.card ∧ IsCoDegenerate G D_star P_star ∧
      W.card ≤ 2 * (D_star + 1) * subCliqueNum G W ∧
      (P_star.sum (fun u => (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) ≤
        2 * D_star * P_star.card ∧
      S_star ⊆ W ∧ W.card < 2 * S_star.card ∧
      (∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) := by
  have hdesc : ∀ D : ℕ,
      (∃ P ⊆ W, W.card ≤ 2 * P.card ∧ IsCoDegenerate G D P) →
      (∃ P₀ ⊆ W, W.card ≤ 2 * P₀.card ∧ G.IsClique (P₀ : Set V) ∧
        W.card ≤ 2 * subCliqueNum G W) ∨
      (∃ (D_star : ℕ) (P_star S_star : Finset V),
        1 ≤ D_star ∧
        P_star ⊆ W ∧ W.card ≤ 2 * P_star.card ∧ IsCoDegenerate G D_star P_star ∧
        W.card ≤ 2 * (D_star + 1) * subCliqueNum G W ∧
        (P_star.sum (fun u => (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) ≤
          2 * D_star * P_star.card ∧
        S_star ⊆ W ∧ W.card < 2 * S_star.card ∧
        (∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) := by
    intro D
    induction D using Nat.strong_induction_on with
    | h D ih =>
      rintro ⟨P, hPW, hP_half, hP_deg⟩
      rcases Nat.eq_zero_or_pos D with rfl | hD_pos
      · left
        have hP_cl : G.IsClique (P : Set V) := isClique_of_isCoDegenerate_zero G hP_deg
        have hcl_le : P.card ≤ subCliqueNum G W := card_le_subCliqueNum_of_subset hPW hP_cl
        exact ⟨P, hPW, hP_half, hP_cl, by omega⟩
      · obtain ⟨S', hS'_sub, hS'_min, hdeg'⟩ :=
          exists_partition_coDegenerate_and_minNondeg_core G (D - 1) W
        by_cases hprev_half : W.card ≤ 2 * (W \ S').card
        · exact ih (D - 1) (by omega) ⟨W \ S', Finset.sdiff_subset, hprev_half, hdeg'⟩
        · right
          have hpart_card : (W \ S').card + S'.card = W.card :=
            Finset.card_sdiff_add_card_eq_card hS'_sub
          have hP_cl_bound : P.card ≤ (D + 1) * subCliqueNum G P :=
            card_le_succ_mul_subCliqueNum_of_isCoDegenerate G hP_deg
          have hP_cl_W : subCliqueNum G P ≤ subCliqueNum G W := subCliqueNum_mono hPW
          have hW_cl : W.card ≤ 2 * (D + 1) * subCliqueNum G W := by
            have h1 : P.card ≤ (D + 1) * subCliqueNum G W :=
              hP_cl_bound.trans (Nat.mul_le_mul_left (D + 1) hP_cl_W)
            nlinarith
          have hEnon :
              (P.sum (fun u => (P.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) ≤
                2 * D * P.card :=
            orderedNonedges_le_two_mul_of_isCoDegenerate G hP_deg
          refine ⟨D, P, S', hD_pos, hPW, hP_half, hP_deg, hW_cl, hEnon,
            hS'_sub, by omega, fun u hu => ?_⟩
          have hmin_u := hS'_min u hu
          omega
  obtain ⟨S_top, hS_top_sub, hS_top_min, hdeg_top⟩ :=
    exists_partition_coDegenerate_and_minNondeg_core G W.card W
  have hS_top_empty : S_top = ∅ := by
    by_contra hne
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hmin_u := hS_top_min u hu
    have hsub_erase : S_top.filter (fun w => u ≠ w ∧ ¬ G.Adj u w) ⊆ S_top.erase u := by
      intro w hw
      obtain ⟨hwS, hne_uw, _⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨hne_uw.symm, hwS⟩
    have hle_erase : (S_top.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ (S_top.erase u).card :=
      Finset.card_le_card hsub_erase
    have herase_card : (S_top.erase u).card + 1 = S_top.card := Finset.card_erase_add_one hu
    have hcard_le : S_top.card ≤ W.card := Finset.card_le_card hS_top_sub
    omega
  subst hS_top_empty
  simp only [Finset.sdiff_empty] at hdeg_top
  exact hdesc W.card ⟨W, Finset.Subset.refl W, by omega, hdeg_top⟩

/-- **Median Half-Core Quarter-Packing vs. Quarter-Core Independence-Drop vs. Half-Clique**:
For any graph `G`, finite vertex set `W` (`1 ≤ W.card`), and block size `1 ≤ k`, combining
`exists_median_coDegeneracy_dualCore` with greedy independent packing inside the `D_star`-co-degenerate
half-core `P_star` yields:
1. `W.card ≤ 2 * subCliqueNum G W` (half-sized clique), or
2. A quarter-covering subset `U'' ⊆ W` with `W.card ≤ 4 * U''.card` and
   `subIndepNum G U'' ≤ k - 1`, or
3. A median threshold `1 ≤ D_star`, `P_star ⊆ W`, `S_star ⊆ W`, and `1 ≤ T` pairwise-disjoint
   `k`-independent blocks `J : Fin T → Finset V` inside `P_star` covering `> 1 / 4` of `W`
   (`W.card < 4 * (univ.biUnion J).card`, `W.card < 4 * T * k`) such that:
   * `W.card ≤ 2 * (D_star + 1) * subCliqueNum G W`,
   * `(∑ u ∈ P_star, nondeg_{P_star}(u)) ≤ 2 * D_star * P_star.card`,
   * `(∑ p ∈ offDiag, bipNonedges G (J p.1) (J p.2)) + T * (k * (k - 1)) ≤ 2 * D_star * P_star.card`, and
   * `W.card < 2 * S_star.card` with `∀ u ∈ S_star, D_star ≤ nondeg_{S_star}(u)`. -/
theorem median_halfCore_quarterPacking_or_indepDrop_or_clique
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {k : ℕ} (hW : 1 ≤ W.card) (hk : 1 ≤ k) :
    W.card ≤ 2 * subCliqueNum G W ∨
    (∃ U'' ⊆ W, W.card ≤ 4 * U''.card ∧ subIndepNum G U'' ≤ k - 1) ∨
    (∃ (D_star T : ℕ) (P_star S_star : Finset V) (J : Fin T → Finset V),
      1 ≤ D_star ∧ 1 ≤ T ∧
      P_star ⊆ W ∧ W.card ≤ 2 * P_star.card ∧
      W.card ≤ 2 * (D_star + 1) * subCliqueNum G W ∧
      (P_star.sum (fun u => (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)) ≤
        2 * D_star * P_star.card ∧
      S_star ⊆ W ∧ W.card < 2 * S_star.card ∧
      (∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ∧
      ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J ∧
      P_star.card < 2 * (Finset.univ.biUnion J).card ∧
      W.card < 4 * (Finset.univ.biUnion J).card ∧
      (∀ t : Fin T, J t ⊆ P_star ∧ G.IsIndepSet ((J t) : Set V) ∧ (J t).card = k) ∧
      (Finset.univ.offDiag.sum (fun p => bipNonedges G (J p.1) (J p.2))) +
        T * (k * (k - 1)) ≤ 2 * D_star * P_star.card) := by
  rcases exists_median_coDegeneracy_dualCore G W with
    ⟨P₀, _, _, _, hW_cl⟩ |
    ⟨D_star, P_star, S_star, hD_pos, hPW, hP_half, _, hW_cl, hEnon_P, hSW, hS_half, hS_min⟩
  · exact Or.inl hW_cl
  · have hP_pos : 1 ≤ P_star.card := by omega
    rcases greedy_halfCovering_indepDrop_or_disjoint_indepPacking G hP_pos hk
      (W := P_star) with ⟨U'', hU''_P, hP_U'', hU''_ind⟩ |
      ⟨T, J, hT_pos, hdisj, hP_cov, hJ_props⟩
    · exact Or.inr (Or.inl ⟨U'', hU''_P.trans hPW, by omega, hU''_ind⟩)
    · right; right
      have hdecomp := sum_offDiag_crossNonedges_add_internal_eq G (W := P_star) J
        (fun t => (hJ_props t).1) hdisj (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2)
      have hEnon_cross :
          (Finset.univ.offDiag.sum (fun p => bipNonedges G (J p.1) (J p.2))) +
            T * (k * (k - 1)) ≤ 2 * D_star * P_star.card := by
        calc (Finset.univ.offDiag.sum (fun p => bipNonedges G (J p.1) (J p.2))) +
              T * (k * (k - 1))
            = ((Finset.univ.biUnion J).sum (fun u =>
                ((Finset.univ.biUnion J).filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)) := hdecomp.1
          _ ≤ (P_star.sum (fun u => (P_star.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)) :=
              hdecomp.2
          _ ≤ 2 * D_star * P_star.card := hEnon_P
      exact ⟨D_star, T, P_star, S_star, J, hD_pos, hT_pos, hPW, hP_half, hW_cl, hEnon_P,
        hSW, hS_half, hS_min, hdisj, hP_cov, by omega, hJ_props, hEnon_cross⟩

/-- **Median Half-Core Turán Multi-Block Blockade vs. Forced Large Co-Degeneracy Dichotomy**:
In any single-forbidden `InducedFree (cycleGraph 6)` graph `G`, combining
`median_halfCore_quarterPacking_or_indepDrop_or_clique` with Turán `r`-block cograph complete-blockade
aggregation (`scaleFree_completeBlockade_of_rebuilt_indepPacking_and_nonedges` inside `P_star` lifted
to `W`) proves that for any `2 ≤ r` and `0 < c` satisfying `(4 : ℝ) ^ c * (W.card : ℝ) ^ c ≤ r * k ^ c`:
1. `W.card ≤ 2 * subCliqueNum G W`, or
2. There exists a quarter-covering drop core `U'' ⊆ W` (`W.card ≤ 4 * U''.card`,
   `subIndepNum G U'' ≤ k - 1`), or
3. There exists an `r`-block scale-free complete blockade `D' : Fin r → Finset V` inside `W` with
   `(W.card : ℝ) ^ c ≤ ∑ s, ((D' s).card : ℝ) ^ c`, or
4. The median co-degeneracy threshold `D_star` is **forced strictly above the Turán multi-block
   barrier** (`T < 2 * r` or `T ^ 2 * (k ^ 2 + 1) < 32 * r ^ 3 * (2 * D_star * P_star.card)`)
   while `S_star ⊆ W` (`W.card < 2 * S_star.card`) simultaneously certifies minimum non-degree
   `≥ D_star` on every vertex! -/
theorem median_halfCore_turanBlockade_or_indepDrop_or_largeDegeneracy
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {k r : ℕ} (hW : 1 ≤ W.card) (hk : 1 ≤ k) (hr : 2 ≤ r)
    {c : ℝ} (hc_pos : 0 < c)
    (hscale : (4 : ℝ) ^ c * (W.card : ℝ) ^ c ≤ (r : ℝ) * (k : ℝ) ^ c) :
    W.card ≤ 2 * subCliqueNum G W ∨
    (∃ U'' ⊆ W, W.card ≤ 4 * U''.card ∧ subIndepNum G U'' ≤ k - 1) ∨
    (∃ D' : Fin r → Finset V,
      (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
      IsCompleteBlockade G D' ∧
      (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
    (∃ (D_star T : ℕ) (P_star S_star : Finset V) (J : Fin T → Finset V),
      1 ≤ D_star ∧ 1 ≤ T ∧
      P_star ⊆ W ∧ W.card ≤ 2 * P_star.card ∧
      W.card ≤ 2 * (D_star + 1) * subCliqueNum G W ∧
      S_star ⊆ W ∧ W.card < 2 * S_star.card ∧
      (∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ∧
      ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J ∧
      W.card < 4 * (Finset.univ.biUnion J).card ∧
      (∀ t : Fin T, J t ⊆ P_star ∧ G.IsIndepSet ((J t) : Set V) ∧ (J t).card = k) ∧
      (T < 2 * r ∨ T ^ 2 * (k ^ 2 + 1) < 64 * r ^ 3 * D_star * P_star.card)) := by
  rcases median_halfCore_quarterPacking_or_indepDrop_or_clique G hW hk with
    hcl | hdrop |
    ⟨D_star, T, P_star, S_star, J, hD_pos, hT_pos, hPW, hP_half, hW_cl, hEnon_P,
      hSW, hS_half, hS_min, hdisj, _, hW_cov, hJ_props, _⟩
  · exact Or.inl hcl
  · exact Or.inr (Or.inl hdrop)
  · by_cases hTr : 2 * r ≤ T
    · by_cases hturan : 64 * r ^ 3 * D_star * P_star.card ≤ T ^ 2 * (k ^ 2 + 1)
      · right; right; left
        have hEnon_sub :
            32 * r ^ 3 *
              ((P_star.sum (fun u => (P_star.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)) -
                T * (k * (k - 1))) ≤
              T ^ 2 * (k ^ 2 + 1) := by
          have h1 :
              (P_star.sum (fun u => (P_star.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)) -
                T * (k * (k - 1)) ≤ 2 * D_star * P_star.card :=
            (Nat.sub_le _ _).trans hEnon_P
          calc 32 * r ^ 3 *
                ((P_star.sum (fun u => (P_star.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)) -
                  T * (k * (k - 1)))
              ≤ 32 * r ^ 3 * (2 * D_star * P_star.card) :=
                Nat.mul_le_mul_left (32 * r ^ 3) h1
            _ = 64 * r ^ 3 * D_star * P_star.card := by ring
            _ ≤ T ^ 2 * (k ^ 2 + 1) := hturan
        have hP_le_W : (P_star.card : ℝ) ^ c ≤ (W.card : ℝ) ^ c :=
          Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast Finset.card_le_card hPW) hc_pos.le
        have h4c_pos : (0 : ℝ) ≤ (4 : ℝ) ^ c := Real.rpow_nonneg (by norm_num) c
        have hscale_P : (4 : ℝ) ^ c * (P_star.card : ℝ) ^ c ≤ (r : ℝ) * (k : ℝ) ^ c :=
          (mul_le_mul_of_nonneg_left hP_le_W h4c_pos).trans hscale
        obtain ⟨D', hD'_sub, hD'_blk, _⟩ :=
          global_cograph_completeBlockade_of_rebuilt_indepPacking_of_inducedFree_cycleGraph_six
            hfree (W := P_star) hr hTr hk J (fun t => (hJ_props t).1) hdisj
            (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2) hEnon_sub
        refine ⟨D', fun s => ⟨(hD'_sub s).1.trans hPW, (hD'_sub s).2.1⟩, hD'_blk, ?_⟩
        have hcard_s : ∀ s : Fin r, (k : ℝ) / 4 ≤ ((D' s).card : ℝ) := by
          intro s
          have h4 := (hD'_sub s).2.2.2
          have h4r : (k : ℝ) + 2 ≤ 4 * ((D' s).card : ℝ) := by exact_mod_cast h4
          linarith
        have hk4_nonneg : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
        have hsum_ge :
            (r : ℝ) * ((k : ℝ) / 4) ^ c ≤
              Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c) := by
          calc (r : ℝ) * ((k : ℝ) / 4) ^ c
              = Finset.univ.sum (fun _ : Fin r => ((k : ℝ) / 4) ^ c) := by simp
            _ ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c) :=
                Finset.sum_le_sum (fun s _ =>
                  Real.rpow_le_rpow hk4_nonneg (hcard_s s) hc_pos.le)
        have hdiv_rpow : ((k : ℝ) / 4) ^ c = (k : ℝ) ^ c / (4 : ℝ) ^ c :=
          Real.div_rpow (Nat.cast_nonneg k) (by norm_num) c
        have h4c_gt : (0 : ℝ) < (4 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
        have hW_le_rk : (W.card : ℝ) ^ c ≤ (r : ℝ) * ((k : ℝ) / 4) ^ c := by
          calc
            (W.card : ℝ) ^ c = ((4 : ℝ) ^ c * (W.card : ℝ) ^ c) / (4 : ℝ) ^ c := by
              field_simp [h4c_gt.ne']
            _ ≤ ((r : ℝ) * (k : ℝ) ^ c) / (4 : ℝ) ^ c :=
              div_le_div_of_nonneg_right hscale h4c_gt.le
            _ = (r : ℝ) * ((k : ℝ) / 4) ^ c := by
              rw [hdiv_rpow]; ring
        exact hW_le_rk.trans hsum_ge
      · right; right; right
        exact ⟨D_star, T, P_star, S_star, J, hD_pos, hT_pos, hPW, hP_half, hW_cl,
          hSW, hS_half, hS_min, hdisj, hW_cov, hJ_props, Or.inr (by omega)⟩
    · right; right; right
      exact ⟨D_star, T, P_star, S_star, J, hD_pos, hT_pos, hPW, hP_half, hW_cl,
        hSW, hS_half, hS_min, hdisj, hW_cov, hJ_props, Or.inl (by omega)⟩

/-! ## Part 2: Bipartite `P_4`-Free Exact Biclique Decomposition, Bounded-Degree Peeling & Matching Lower Bound -/

/-- **Bipartite `P_4`-Freeness Equals 3-Step Adjacency Closure**:
For disjoint independent sets `A, B` in `G`, the induced bipartite subgraph on `A ∪ B` is `P_4`-free
(`¬ HasInducedP4 G (A ∪ B)`) if and only if `G`-adjacency satisfies 3-step bipartite transitivity:
`a₁ ~ b₁ ∧ a₂ ~ b₁ ∧ a₂ ~ b₂ → a₁ ~ b₂` for all `a₁, a₂ ∈ A` and `b₁, b₂ ∈ B`. -/
theorem bipartite_p4Free_iff_threeStep_closure
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A B : Finset V} (_hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    ¬ HasInducedP4 G (A ∪ B) ↔
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
        G.Adj a₁ b₁ → G.Adj a₂ b₁ → G.Adj a₂ b₂ → G.Adj a₁ b₂) := by
  constructor
  · intro hno a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ h11 h21 h22
    by_contra hnot12
    have ha12_ne : a₁ ≠ a₂ := fun heq => hnot12 (heq ▸ h22)
    have hb12_ne : b₁ ≠ b₂ := fun heq => hnot12 (heq ▸ h11)
    have hn_aa : ¬ G.Adj a₁ a₂ := hA ha₁ ha₂ ha12_ne
    have hn_bb : ¬ G.Adj b₁ b₂ := hB hb₁ hb₂ hb12_ne
    exact hno ⟨a₁, Finset.mem_union_left B ha₁, b₁, Finset.mem_union_right A hb₁,
      a₂, Finset.mem_union_left B ha₂, b₂, Finset.mem_union_right A hb₂,
      h11, h21.symm, h22, hn_aa, hnot12, hn_bb⟩
  · rintro hcl ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, v₄, hv₄, h12, h23, h34, h13, h14, h24⟩
    rcases Finset.mem_union.mp hv₁ with hv₁A | hv₁B
    · have hv₂B : v₂ ∈ B := by
        rcases Finset.mem_union.mp hv₂ with hv₂A | hv₂B
        · exact (hA hv₁A hv₂A (G.ne_of_adj h12) h12).elim
        · exact hv₂B
      have hv₃A : v₃ ∈ A := by
        rcases Finset.mem_union.mp hv₃ with hv₃A | hv₃B
        · exact hv₃A
        · exact (hB hv₂B hv₃B (G.ne_of_adj h23) h23).elim
      have hv₄B : v₄ ∈ B := by
        rcases Finset.mem_union.mp hv₄ with hv₄A | hv₄B
        · exact (hA hv₃A hv₄A (G.ne_of_adj h34) h34).elim
        · exact hv₄B
      exact h14 (hcl v₁ hv₁A v₃ hv₃A v₂ hv₂B v₄ hv₄B h12 h23.symm h34)
    · have hv₂A : v₂ ∈ A := by
        rcases Finset.mem_union.mp hv₂ with hv₂A | hv₂B
        · exact hv₂A
        · exact (hB hv₁B hv₂B (G.ne_of_adj h12) h12).elim
      have hv₃B : v₃ ∈ B := by
        rcases Finset.mem_union.mp hv₃ with hv₃A | hv₃B
        · exact (hA hv₂A hv₃A (G.ne_of_adj h23) h23).elim
        · exact hv₃B
      have hv₄A : v₄ ∈ A := by
        rcases Finset.mem_union.mp hv₄ with hv₄A | hv₄B
        · exact hv₄A
        · exact (hB hv₃B hv₄B (G.ne_of_adj h34) h34).elim
      exact h14 (hcl v₄ hv₄A v₂ hv₂A v₃ hv₃B v₁ hv₁B h34.symm h23 h12.symm).symm

/-- **Exact Biclique-Component Fiber Isolation in `P_4`-Free Bipartite Subgraphs**:
If `A, B` are disjoint independent sets in `G` with `¬ HasInducedP4 G (A ∪ B)`, then around **every**
edge `G.Adj a₀ b₀` (`a₀ ∈ A`, `b₀ ∈ B`), the neighborhood fibers
`A_fib := A.filter (fun a => G.Adj a b₀)` and `B_fib := B.filter (fun b => G.Adj a₀ b)` satisfy:
1. `a₀ ∈ A_fib` and `b₀ ∈ B_fib`,
2. `IsCompletePair G A_fib B_fib`,
3. `IsAnticompletePair G A_fib (B \ B_fib)` and `IsAnticompletePair G (A \ A_fib) B_fib`,
4. Degree invariance on the complement `(A', B') := (A \ A_fib, B \ B_fib)`: for every `a ∈ A'`,
   `B.filter (G.Adj a) = B'.filter (G.Adj a)`, and for every `b ∈ B'`,
   `A.filter (G.Adj b) = A'.filter (G.Adj b)`, and
5. Exact independence-number additivity bound:
   `subIndepNum G (A' ∪ B') + max A_fib.card B_fib.card ≤ subIndepNum G (A ∪ B)`. -/
theorem isCompletePair_and_anticompleteComplement_of_bipartite_p4Free
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hp4 : ¬ HasInducedP4 G (A ∪ B))
    {a₀ b₀ : V} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hadj₀ : G.Adj a₀ b₀) :
    let A_fib := A.filter (fun a => G.Adj a b₀)
    let B_fib := B.filter (fun b => G.Adj a₀ b)
    let A' := A \ A_fib
    let B' := B \ B_fib
    a₀ ∈ A_fib ∧ b₀ ∈ B_fib ∧
    IsCompletePair G A_fib B_fib ∧
    IsAnticompletePair G A_fib B' ∧
    IsAnticompletePair G A' B_fib ∧
    (∀ a ∈ A', B.filter (fun b => G.Adj a b) = B'.filter (fun b => G.Adj a b)) ∧
    (∀ b ∈ B', A.filter (fun a => G.Adj b a) = A'.filter (fun a => G.Adj b a)) ∧
    subIndepNum G (A' ∪ B') + max A_fib.card B_fib.card ≤ subIndepNum G (A ∪ B) := by
  have h3 := (bipartite_p4Free_iff_threeStep_closure G hdisj hA hB).mp hp4
  intro A_fib B_fib A' B'
  have ha₀_mem : a₀ ∈ A_fib := Finset.mem_filter.mpr ⟨ha₀, hadj₀⟩
  have hb₀_mem : b₀ ∈ B_fib := Finset.mem_filter.mpr ⟨hb₀, hadj₀⟩
  have hcomp : IsCompletePair G A_fib B_fib := by
    refine ⟨Disjoint.mono (Finset.filter_subset _ A) (Finset.filter_subset _ B) hdisj, ?_⟩
    intro a ha b hb
    obtain ⟨haA, hab₀⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbB, ha₀b⟩ := Finset.mem_filter.mp hb
    exact h3 a haA a₀ ha₀ b₀ hb₀ b hbB hab₀ hadj₀ ha₀b
  have hanti_AB' : IsAnticompletePair G A_fib B' := by
    refine ⟨Disjoint.mono (Finset.filter_subset _ A) Finset.sdiff_subset hdisj, ?_⟩
    intro a ha b hb hadj_ab
    obtain ⟨haA, hab₀⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbB, hnot_fib⟩ := Finset.mem_sdiff.mp hb
    have ha₀b : G.Adj a₀ b := h3 a₀ ha₀ a haA b₀ hb₀ b hbB hadj₀ hab₀ hadj_ab
    exact hnot_fib (Finset.mem_filter.mpr ⟨hbB, ha₀b⟩)
  have hanti_A'B : IsAnticompletePair G A' B_fib := by
    refine ⟨Disjoint.mono Finset.sdiff_subset (Finset.filter_subset _ B) hdisj, ?_⟩
    intro a ha b hb hadj_ab
    obtain ⟨haA, hnot_fib⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbB, ha₀b⟩ := Finset.mem_filter.mp hb
    have hab₀ : G.Adj a b₀ := h3 a haA a₀ ha₀ b hbB b₀ hb₀ hadj_ab ha₀b hadj₀
    exact hnot_fib (Finset.mem_filter.mpr ⟨haA, hab₀⟩)
  have hdeg_A' : ∀ a ∈ A', B.filter (fun b => G.Adj a b) = B'.filter (fun b => G.Adj a b) := by
    intro a ha
    ext b
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hbB, hab⟩ =>
        ⟨Finset.mem_sdiff.mpr ⟨hbB, fun hbf => hanti_A'B.2 a ha b hbf hab⟩, hab⟩,
      fun ⟨hbB', hab⟩ => ⟨Finset.sdiff_subset hbB', hab⟩⟩
  have hdeg_B' : ∀ b ∈ B', A.filter (fun a => G.Adj b a) = A'.filter (fun a => G.Adj b a) := by
    intro b hb
    ext a
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨haA, hba⟩ =>
        ⟨Finset.mem_sdiff.mpr ⟨haA, fun haf => hanti_AB'.2 a haf b hb hba.symm⟩, hba⟩,
      fun ⟨haA', hba⟩ => ⟨Finset.sdiff_subset haA', hba⟩⟩
  obtain ⟨I, hI_sub, hI_ind, hI_card⟩ := exists_isIndepSet_card_eq_subIndepNum G (A' ∪ B')
  have hAfib_ind : G.IsIndepSet (A_fib : Set V) :=
    hA.mono (Finset.coe_subset.mpr (Finset.filter_subset _ A))
  have hBfib_ind : G.IsIndepSet (B_fib : Set V) :=
    hB.mono (Finset.coe_subset.mpr (Finset.filter_subset _ B))
  have hanti_I_Afib : IsAnticompletePair G I A_fib := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxI hxAf
      rcases Finset.mem_union.mp (hI_sub hxI) with hxA' | hxB'
      · exact (Finset.mem_sdiff.mp hxA').2 hxAf
      · exact Finset.disjoint_left.mp hanti_AB'.1 hxAf hxB'
    · intro x hxI y hyAf hxy
      rcases Finset.mem_union.mp (hI_sub hxI) with hxA' | hxB'
      · exact hA (Finset.sdiff_subset hxA') (Finset.filter_subset _ A hyAf) (G.ne_of_adj hxy) hxy
      · exact hanti_AB'.2 y hyAf x hxB' hxy.symm
  have hanti_I_Bfib : IsAnticompletePair G I B_fib := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxI hxBf
      rcases Finset.mem_union.mp (hI_sub hxI) with hxA' | hxB'
      · exact Finset.disjoint_left.mp hanti_A'B.1 hxA' hxBf
      · exact (Finset.mem_sdiff.mp hxB').2 hxBf
    · intro x hxI y hyBf hxy
      rcases Finset.mem_union.mp (hI_sub hxI) with hxA' | hxB'
      · exact hanti_A'B.2 x hxA' y hyBf hxy
      · exact hB (Finset.sdiff_subset hxB') (Finset.filter_subset _ B hyBf) (G.ne_of_adj hxy) hxy
  have hIA := isIndepSet_union_of_isAnticompletePair hI_ind hAfib_ind hanti_I_Afib
  have hIB := isIndepSet_union_of_isAnticompletePair hI_ind hBfib_ind hanti_I_Bfib
  have hsub_all : A' ∪ B' ⊆ A ∪ B :=
    Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset
  have hle_A : I.card + A_fib.card ≤ subIndepNum G (A ∪ B) := by
    rw [← hIA.2]
    exact card_le_subIndepNum_of_subset
      (Finset.union_subset (hI_sub.trans hsub_all)
        ((Finset.filter_subset _ A).trans Finset.subset_union_left))
      hIA.1
  have hle_B : I.card + B_fib.card ≤ subIndepNum G (A ∪ B) := by
    rw [← hIB.2]
    exact card_le_subIndepNum_of_subset
      (Finset.union_subset (hI_sub.trans hsub_all)
        ((Finset.filter_subset _ B).trans Finset.subset_union_right))
      hIB.1
  exact ⟨ha₀_mem, hb₀_mem, hcomp, hanti_AB', hanti_A'B, hdeg_A', hdeg_B', by omega⟩

/-- **Bipartite `P_4`-Free `s × s` Complete-Pair vs. Bounded-Degree Sub-Core Peeling Theorem**:
For any disjoint independent sets `A, B ⊆ W` with `¬ HasInducedP4 G (A ∪ B)` and
`subIndepNum G W ≤ a`, and any threshold `1 ≤ s`, either:
1. `(A, B)` contains an **exact `s × s` complete pair** `IsCompletePair G A' B'` (`A' ⊆ A`,
   `B' ⊆ B`, `s ≤ A'.card`, `s ≤ B'.card`), or
2. Peeling unbalanced complete-biclique components yields subsets `A_low ⊆ A` and `B_low ⊆ B`
   with at most linear excess deletions
   `(A \ A_low).card ≤ s * (a - B.card) + (s - 1) * (a - A.card)` and
   `(B \ B_low).card ≤ s * (a - A.card) + (s - 1) * (a - B.card)` such that **every** vertex in
   `A_low` has at most `s - 1` `G`-neighbors in the **full** set `B`, and **every** vertex in
   `B_low` has at most `s - 1` `G`-neighbors in the **full** set `A`!
In particular, when `A.card = B.card = a`, `(A \ A_low).card = (B \ B_low).card = 0` (`A_low = A`,
`B_low = B`), so at `s = 2` any `P_4`-free maximum-independent pair without a `2 × 2` complete
pair is an **exact partial matching**. -/
theorem bipartite_p4Free_completePair_or_boundedDegCore
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W A B : Finset V} {a s : ℕ} (hs : 1 ≤ s)
    (hAW : A ⊆ W) (hBW : B ⊆ W) (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hp4 : ¬ HasInducedP4 G (A ∪ B))
    (ha : subIndepNum G W ≤ a) :
    (∃ A' ⊆ A, ∃ B' ⊆ B, s ≤ A'.card ∧ s ≤ B'.card ∧ IsCompletePair G A' B') ∨
    (∃ A_low ⊆ A, ∃ B_low ⊆ B,
      (A \ A_low).card ≤ s * (a - B.card) + (s - 1) * (a - A.card) ∧
      (B \ B_low).card ≤ s * (a - A.card) + (s - 1) * (a - B.card) ∧
      (∀ x ∈ A_low, (B.filter (fun y => G.Adj x y)).card ≤ s - 1) ∧
      (∀ y ∈ B_low, (A.filter (fun x => G.Adj y x)).card ≤ s - 1)) := by
  have hrec : ∀ (n : ℕ) (A₀ B₀ : Finset V) (a₀_ub : ℕ),
      A₀.card + B₀.card = n →
      Disjoint A₀ B₀ →
      G.IsIndepSet (A₀ : Set V) → G.IsIndepSet (B₀ : Set V) →
      ¬ HasInducedP4 G (A₀ ∪ B₀) →
      subIndepNum G (A₀ ∪ B₀) ≤ a₀_ub →
      (∃ A' ⊆ A₀, ∃ B' ⊆ B₀, s ≤ A'.card ∧ s ≤ B'.card ∧ IsCompletePair G A' B') ∨
      (∃ A_low ⊆ A₀, ∃ B_low ⊆ B₀,
        (A₀ \ A_low).card ≤ s * (a₀_ub - B₀.card) + (s - 1) * (a₀_ub - A₀.card) ∧
        (B₀ \ B_low).card ≤ s * (a₀_ub - A₀.card) + (s - 1) * (a₀_ub - B₀.card) ∧
        (∀ x ∈ A_low, (B₀.filter (fun y => G.Adj x y)).card ≤ s - 1) ∧
        (∀ y ∈ B_low, (A₀.filter (fun x => G.Adj y x)).card ≤ s - 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A₀ B₀ a₀_ub hcard hdisj₀ hA₀ hB₀ hp4₀ hub₀
      have hA₀_le : A₀.card ≤ a₀_ub :=
        (card_le_subIndepNum_of_subset Finset.subset_union_left hA₀).trans hub₀
      have hB₀_le : B₀.card ≤ a₀_ub :=
        (card_le_subIndepNum_of_subset Finset.subset_union_right hB₀).trans hub₀
      by_cases hexA : ∃ x ∈ A₀, s ≤ (B₀.filter (fun y => G.Adj x y)).card
      · obtain ⟨x₀, hx₀, hdeg_x₀⟩ := hexA
        have hBfib_ne : (B₀.filter (fun y => G.Adj x₀ y)).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨y₀, hy₀_filt⟩ := hBfib_ne
        obtain ⟨hy₀, hxy₀⟩ := Finset.mem_filter.mp hy₀_filt
        have hfib := isCompletePair_and_anticompleteComplement_of_bipartite_p4Free
          G hdisj₀ hA₀ hB₀ hp4₀ hx₀ hy₀ hxy₀
        let A_fib := A₀.filter (fun a => G.Adj a y₀)
        let B_fib := B₀.filter (fun b => G.Adj x₀ b)
        let A₁ := A₀ \ A_fib
        let B₁ := B₀ \ B_fib
        by_cases hAfib_ge : s ≤ A_fib.card
        · left
          exact ⟨A_fib, Finset.filter_subset _ A₀, B_fib, Finset.filter_subset _ B₀,
            hAfib_ge, hdeg_x₀, hfib.2.2.1⟩
        · have hAfib_pos : 1 ≤ A_fib.card := Finset.card_pos.mpr ⟨x₀, hfib.1⟩
          have hBfib_ge : s ≤ B_fib.card := hdeg_x₀
          have hA₁_card : A₁.card + A_fib.card = A₀.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A₀)
          have hB₁_card : B₁.card + B_fib.card = B₀.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B₀)
          have hmax_eq : max A_fib.card B_fib.card = B_fib.card :=
            Nat.max_eq_right (by omega)
          have hind_step : subIndepNum G (A₁ ∪ B₁) + B_fib.card ≤ a₀_ub := by
            have h1 := hfib.2.2.2.2.2.2.2
            rw [hmax_eq] at h1
            exact h1.trans hub₀
          have hp4₁ : ¬ HasInducedP4 G (A₁ ∪ B₁) := fun h =>
            hp4₀ (h.mono (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset))
          rcases ih (A₁.card + B₁.card) (by omega) A₁ B₁ (a₀_ub - B_fib.card) rfl
            (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj₀)
            (hA₀.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
            (hB₀.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
            hp4₁ (by omega) with
            ⟨A', hA'₁, B', hB'₁, hsA', hsB', hcp'⟩ |
            ⟨A_low, hAl₁, B_low, hBl₁, hdelA₁, hdelB₁, hdegAl, hdegBl⟩
          · exact Or.inl ⟨A', hA'₁.trans Finset.sdiff_subset,
              B', hB'₁.trans Finset.sdiff_subset, hsA', hsB', hcp'⟩
          · right
            have hAl₀ : A_low ⊆ A₀ := hAl₁.trans Finset.sdiff_subset
            have hBl₀ : B_low ⊆ B₀ := hBl₁.trans Finset.sdiff_subset
            have hdelA₀ : (A₀ \ A_low).card = (A₁ \ A_low).card + A_fib.card := by
              have hc1 := Finset.card_sdiff_add_card_eq_card hAl₀
              have hc2 := Finset.card_sdiff_add_card_eq_card hAl₁
              omega
            have hdelB₀ : (B₀ \ B_low).card = (B₁ \ B_low).card + B_fib.card := by
              have hc1 := Finset.card_sdiff_add_card_eq_card hBl₀
              have hc2 := Finset.card_sdiff_add_card_eq_card hBl₁
              omega
            have hexc : 1 ≤ B_fib.card - A_fib.card := by omega
            have hAf_bound : A_fib.card ≤ (s - 1) * (B_fib.card - A_fib.card) := by
              have hle1 : A_fib.card ≤ s - 1 := by omega
              calc A_fib.card ≤ (s - 1) * 1 := by omega
                _ ≤ (s - 1) * (B_fib.card - A_fib.card) := Nat.mul_le_mul_left (s - 1) hexc
            have hBf_bound : B_fib.card ≤ s * (B_fib.card - A_fib.card) := by
              have hle1 : A_fib.card ≤ (s - 1) * (B_fib.card - A_fib.card) := hAf_bound
              have hsplit : B_fib.card = A_fib.card + (B_fib.card - A_fib.card) := by omega
              nlinarith
            have hsub_B_eq : (a₀_ub - B_fib.card) - B₁.card = a₀_ub - B₀.card := by omega
            have hsub_A_eq :
                ((a₀_ub - B_fib.card) - A₁.card) + (B_fib.card - A_fib.card) =
                  a₀_ub - A₀.card := by
              have hA₁_le : A₁.card + B_fib.card ≤ a₀_ub := by
                have hA₁_ind : A₁.card ≤ subIndepNum G (A₁ ∪ B₁) :=
                  card_le_subIndepNum_of_subset Finset.subset_union_left
                    (hA₀.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
                omega
              omega
            refine ⟨A_low, hAl₀, B_low, hBl₀, ?_, ?_, ?_, ?_⟩
            · rw [hdelA₀]
              rw [hsub_B_eq] at hdelA₁
              calc (A₁ \ A_low).card + A_fib.card
                  ≤ (s * (a₀_ub - B₀.card) + (s - 1) * ((a₀_ub - B_fib.card) - A₁.card)) +
                      (s - 1) * (B_fib.card - A_fib.card) := Nat.add_le_add hdelA₁ hAf_bound
                _ = s * (a₀_ub - B₀.card) +
                      (s - 1) * (((a₀_ub - B_fib.card) - A₁.card) + (B_fib.card - A_fib.card)) := by
                    ring
                _ = s * (a₀_ub - B₀.card) + (s - 1) * (a₀_ub - A₀.card) := by
                    rw [hsub_A_eq]
            · rw [hdelB₀]
              rw [hsub_B_eq] at hdelB₁
              calc (B₁ \ B_low).card + B_fib.card
                  ≤ (s * ((a₀_ub - B_fib.card) - A₁.card) + (s - 1) * (a₀_ub - B₀.card)) +
                      s * (B_fib.card - A_fib.card) := Nat.add_le_add hdelB₁ hBf_bound
                _ = s * (((a₀_ub - B_fib.card) - A₁.card) + (B_fib.card - A_fib.card)) +
                      (s - 1) * (a₀_ub - B₀.card) := by ring
                _ = s * (a₀_ub - A₀.card) + (s - 1) * (a₀_ub - B₀.card) := by
                    rw [hsub_A_eq]
            · intro x hx
              rw [hfib.2.2.2.2.2.1 x (hAl₁ hx)]
              exact hdegAl x hx
            · intro y hy
              rw [hfib.2.2.2.2.2.2.1 y (hBl₁ hy)]
              exact hdegBl y hy
      · by_cases hexB : ∃ y ∈ B₀, s ≤ (A₀.filter (fun x => G.Adj y x)).card
        · obtain ⟨y₀, hy₀, hdeg_y₀⟩ := hexB
          have hAfib_ne : (A₀.filter (fun x => G.Adj y₀ x)).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨x₀, hx₀_filt⟩ := hAfib_ne
          obtain ⟨hx₀, hyx₀⟩ := Finset.mem_filter.mp hx₀_filt
          have hfib := isCompletePair_and_anticompleteComplement_of_bipartite_p4Free
            G hdisj₀ hA₀ hB₀ hp4₀ hx₀ hy₀ hyx₀.symm
          let A_fib := A₀.filter (fun a => G.Adj a y₀)
          let B_fib := B₀.filter (fun b => G.Adj x₀ b)
          let A₁ := A₀ \ A_fib
          let B₁ := B₀ \ B_fib
          have hAfib_eq : A_fib.card = (A₀.filter (fun x => G.Adj y₀ x)).card := by
            congr 1; ext a; simp [A_fib, G.adj_comm]
          have hAfib_ge : s ≤ A_fib.card := by omega
          by_cases hBfib_ge : s ≤ B_fib.card
          · left
            exact ⟨A_fib, Finset.filter_subset _ A₀, B_fib, Finset.filter_subset _ B₀,
              hAfib_ge, hBfib_ge, hfib.2.2.1⟩
          · have hBfib_pos : 1 ≤ B_fib.card := Finset.card_pos.mpr ⟨y₀, hfib.2.1⟩
            have hA₁_card : A₁.card + A_fib.card = A₀.card :=
              Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A₀)
            have hB₁_card : B₁.card + B_fib.card = B₀.card :=
              Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B₀)
            have hmax_eq : max A_fib.card B_fib.card = A_fib.card :=
              Nat.max_eq_left (by omega)
            have hind_step : subIndepNum G (A₁ ∪ B₁) + A_fib.card ≤ a₀_ub := by
              have h1 := hfib.2.2.2.2.2.2.2
              rw [hmax_eq] at h1
              exact h1.trans hub₀
            have hp4₁ : ¬ HasInducedP4 G (A₁ ∪ B₁) := fun h =>
              hp4₀ (h.mono (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset))
            rcases ih (A₁.card + B₁.card) (by omega) A₁ B₁ (a₀_ub - A_fib.card) rfl
              (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj₀)
              (hA₀.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
              (hB₀.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
              hp4₁ (by omega) with
              ⟨A', hA'₁, B', hB'₁, hsA', hsB', hcp'⟩ |
              ⟨A_low, hAl₁, B_low, hBl₁, hdelA₁, hdelB₁, hdegAl, hdegBl⟩
            · exact Or.inl ⟨A', hA'₁.trans Finset.sdiff_subset,
                B', hB'₁.trans Finset.sdiff_subset, hsA', hsB', hcp'⟩
            · right
              have hAl₀ : A_low ⊆ A₀ := hAl₁.trans Finset.sdiff_subset
              have hBl₀ : B_low ⊆ B₀ := hBl₁.trans Finset.sdiff_subset
              have hdelA₀ : (A₀ \ A_low).card = (A₁ \ A_low).card + A_fib.card := by
                have hc1 := Finset.card_sdiff_add_card_eq_card hAl₀
                have hc2 := Finset.card_sdiff_add_card_eq_card hAl₁
                omega
              have hdelB₀ : (B₀ \ B_low).card = (B₁ \ B_low).card + B_fib.card := by
                have hc1 := Finset.card_sdiff_add_card_eq_card hBl₀
                have hc2 := Finset.card_sdiff_add_card_eq_card hBl₁
                omega
              have hexc : 1 ≤ A_fib.card - B_fib.card := by omega
              have hBf_bound : B_fib.card ≤ (s - 1) * (A_fib.card - B_fib.card) := by
                calc B_fib.card ≤ (s - 1) * 1 := by omega
                  _ ≤ (s - 1) * (A_fib.card - B_fib.card) := Nat.mul_le_mul_left (s - 1) hexc
              have hAf_bound : A_fib.card ≤ s * (A_fib.card - B_fib.card) := by
                have hle1 : B_fib.card ≤ (s - 1) * (A_fib.card - B_fib.card) := hBf_bound
                have hsplit : A_fib.card = B_fib.card + (A_fib.card - B_fib.card) := by omega
                nlinarith
              have hsub_A_eq : (a₀_ub - A_fib.card) - A₁.card = a₀_ub - A₀.card := by omega
              have hsub_B_eq :
                  ((a₀_ub - A_fib.card) - B₁.card) + (A_fib.card - B_fib.card) =
                    a₀_ub - B₀.card := by
                have hB₁_le : B₁.card + A_fib.card ≤ a₀_ub := by
                  have hB₁_ind : B₁.card ≤ subIndepNum G (A₁ ∪ B₁) :=
                    card_le_subIndepNum_of_subset Finset.subset_union_right
                      (hB₀.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
                  omega
                omega
              refine ⟨A_low, hAl₀, B_low, hBl₀, ?_, ?_, ?_, ?_⟩
              · rw [hdelA₀]
                rw [hsub_A_eq] at hdelA₁
                calc (A₁ \ A_low).card + A_fib.card
                    ≤ (s * ((a₀_ub - A_fib.card) - B₁.card) + (s - 1) * (a₀_ub - A₀.card)) +
                        s * (A_fib.card - B_fib.card) := Nat.add_le_add hdelA₁ hAf_bound
                  _ = s * (((a₀_ub - A_fib.card) - B₁.card) + (A_fib.card - B_fib.card)) +
                        (s - 1) * (a₀_ub - A₀.card) := by ring
                  _ = s * (a₀_ub - B₀.card) + (s - 1) * (a₀_ub - A₀.card) := by
                      rw [hsub_B_eq]
              · rw [hdelB₀]
                rw [hsub_A_eq] at hdelB₁
                calc (B₁ \ B_low).card + B_fib.card
                    ≤ (s * (a₀_ub - A₀.card) + (s - 1) * ((a₀_ub - A_fib.card) - B₁.card)) +
                        (s - 1) * (A_fib.card - B_fib.card) := Nat.add_le_add hdelB₁ hBf_bound
                  _ = s * (a₀_ub - A₀.card) +
                        (s - 1) * (((a₀_ub - A_fib.card) - B₁.card) + (A_fib.card - B_fib.card)) := by
                      ring
                  _ = s * (a₀_ub - A₀.card) + (s - 1) * (a₀_ub - B₀.card) := by
                      rw [hsub_B_eq]
              · intro x hx
                rw [hfib.2.2.2.2.2.1 x (hAl₁ hx)]
                exact hdegAl x hx
              · intro y hy
                rw [hfib.2.2.2.2.2.2.1 y (hBl₁ hy)]
                exact hdegBl y hy
        · right
          push Not at hexA hexB
          refine ⟨A₀, Finset.Subset.refl A₀, B₀, Finset.Subset.refl B₀, ?_, ?_, ?_, ?_⟩
          · simp
          · simp
          · intro x hx; have hlt := hexA x hx; omega
          · intro y hy; have hlt := hexB y hy; omega
  exact hrec (A.card + B.card) A B a rfl hdisj hA hB hp4
    ((subIndepNum_mono (Finset.union_subset hAW hBW)).trans ha)

/-- **Constructive Bipartite `G`-Matching Lower Bound Between Near-Maximum Independent Sets**:
Between any two disjoint independent sets `A, B ⊆ W` in a graph `G`, there exists a vertex-disjoint
`G`-matching `M : Fin m → V × V` (`(M i).1 ∈ A`, `(M i).2 ∈ B`, `G.Adj (M i).1 (M i).2`, injective
on both coordinates) of size `m` satisfying `A.card + B.card ≤ subIndepNum G W + 2 * m` (and hence
`m ≤ bipEdges G A B`). In particular, when `A.card = B.card = k` and `15 * subIndepNum G W < 16 * k`,
`7 * k < 16 * m` vertex-disjoint `G`-edges cross between `A` and `B` unconditionally. -/
theorem bipartite_matching_ge_of_indepSets
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W A B : Finset V}
    (hAW : A ⊆ W) (hBW : B ⊆ W) (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    ∃ (m : ℕ) (M : Fin m → V × V),
      (∀ i : Fin m, (M i).1 ∈ A ∧ (M i).2 ∈ B ∧ G.Adj (M i).1 (M i).2) ∧
      Function.Injective (fun i : Fin m => (M i).1) ∧
      Function.Injective (fun i : Fin m => (M i).2) ∧
      A.card + B.card ≤ subIndepNum G W + 2 * m := by
  have hrec : ∀ (n : ℕ) (A₀ B₀ : Finset V),
      A₀.card + B₀.card = n → A₀ ⊆ A → B₀ ⊆ B →
      ∃ (m : ℕ) (M : Fin m → V × V),
        (∀ i : Fin m, (M i).1 ∈ A₀ ∧ (M i).2 ∈ B₀ ∧ G.Adj (M i).1 (M i).2) ∧
        Function.Injective (fun i : Fin m => (M i).1) ∧
        Function.Injective (fun i : Fin m => (M i).2) ∧
        A₀.card + B₀.card ≤ subIndepNum G W + 2 * m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A₀ B₀ hcard hA₀ hB₀
      by_cases hex : ∃ x ∈ A₀, ∃ y ∈ B₀, G.Adj x y
      · obtain ⟨x, hx, y, hy, hxy⟩ := hex
        let A₁ := A₀.erase x
        let B₁ := B₀.erase y
        have hA₁_card : A₁.card + 1 = A₀.card := Finset.card_erase_add_one hx
        have hB₁_card : B₁.card + 1 = B₀.card := Finset.card_erase_add_one hy
        obtain ⟨m', M', hM'_mem, hinj1, hinj2, hbound'⟩ :=
          ih (A₁.card + B₁.card) (by omega) A₁ B₁ rfl
            ((Finset.erase_subset x A₀).trans hA₀)
            ((Finset.erase_subset y B₀).trans hB₀)
        let M : Fin (m' + 1) → V × V := Fin.cases (x, y) M'
        refine ⟨m' + 1, M, ?_, ?_, ?_, by omega⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact ⟨hx, hy, hxy⟩
          · intro j
            obtain ⟨hjA, hjB, hjadj⟩ := hM'_mem j
            exact ⟨Finset.erase_subset x A₀ hjA, Finset.erase_subset y B₀ hjB, hjadj⟩
        · intro i₁ i₂ heq
          cases i₁ using Fin.cases with
          | zero =>
            cases i₂ using Fin.cases with
            | zero => rfl
            | succ j₂ =>
              exfalso
              exact (Finset.mem_erase.mp (hM'_mem j₂).1).1 heq.symm
          | succ j₁ =>
            cases i₂ using Fin.cases with
            | zero =>
              exfalso
              exact (Finset.mem_erase.mp (hM'_mem j₁).1).1 heq
            | succ j₂ =>
              exact congrArg Fin.succ (hinj1 heq)
        · intro i₁ i₂ heq
          cases i₁ using Fin.cases with
          | zero =>
            cases i₂ using Fin.cases with
            | zero => rfl
            | succ j₂ =>
              exfalso
              exact (Finset.mem_erase.mp (hM'_mem j₂).2.1).1 heq.symm
          | succ j₁ =>
            cases i₂ using Fin.cases with
            | zero =>
              exfalso
              exact (Finset.mem_erase.mp (hM'_mem j₁).2.1).1 heq
            | succ j₂ =>
              exact congrArg Fin.succ (hinj2 heq)
      · push Not at hex
        have hanti : IsAnticompletePair G A₀ B₀ :=
          ⟨Disjoint.mono hA₀ hB₀ hdisj, fun x hx y hy => hex x hx y hy⟩
        have hA₀_ind : G.IsIndepSet (A₀ : Set V) := hA.mono (Finset.coe_subset.mpr hA₀)
        have hB₀_ind : G.IsIndepSet (B₀ : Set V) := hB.mono (Finset.coe_subset.mpr hB₀)
        have hun := isIndepSet_union_of_isAnticompletePair hA₀_ind hB₀_ind hanti
        have hle : A₀.card + B₀.card ≤ subIndepNum G W := by
          rw [← hun.2]
          exact card_le_subIndepNum_of_subset
            (Finset.union_subset (hA₀.trans hAW) (hB₀.trans hBW)) hun.1
        exact ⟨0, Fin.elim0, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, by omega⟩
  exact hrec (A.card + B.card) A B rfl (Finset.Subset.refl A) (Finset.Subset.refl B)

/-! ## Part 3: Triangle Biclique-Holonomy Untwisting & Induced-`P_4` / `P_5` Third-Block Anticomplete Forcing -/

/-- Helper producing a certified 3-clique of cardinality 3 from three pairwise-adjacent vertices
in pairwise-disjoint sets. -/
private lemma isThreeClique_of_disjoint_blocks
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {J₀ J₁ J₂ : Finset V}
    (hd01 : Disjoint J₀ J₁) (hd12 : Disjoint J₁ J₂) (hd02 : Disjoint J₀ J₂)
    {x y z : V} (hx : x ∈ J₀) (hy : y ∈ J₁) (hz : z ∈ J₂)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    G.IsClique (({x, y, z} : Finset V) : Set V) ∧ ({x, y, z} : Finset V).card = 3 ∧
      3 ≤ subCliqueNum G (J₀ ∪ J₁ ∪ J₂) := by
  have hne_xy : x ≠ y := fun h => Finset.disjoint_left.mp hd01 hx (h ▸ hy)
  have hne_yz : y ≠ z := fun h => Finset.disjoint_left.mp hd12 hy (h ▸ hz)
  have hne_xz : x ≠ z := fun h => Finset.disjoint_left.mp hd02 hx (h ▸ hz)
  have hcl : G.IsClique (({x, y, z} : Finset V) : Set V) := by
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hxy
    · exact hxz
    · exact hxy.symm
    · exact (huv rfl).elim
    · exact hyz
    · exact hxz.symm
    · exact hyz.symm
    · exact (huv rfl).elim
  have hcard : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_yz]
    · simp [hne_xy, hne_xz]
  have hsub : ({x, y, z} : Finset V) ⊆ J₀ ∪ J₁ ∪ J₂ := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hy)
    · exact Finset.mem_union_right _ hz
  have hle : 3 ≤ subCliqueNum G (J₀ ∪ J₁ ∪ J₂) := by
    rw [← hcard]
    exact card_le_subCliqueNum_of_subset hsub hcl
  exact ⟨hcl, hcard, hle⟩

/-- **Triangle Biclique-Holonomy Untwisting Theorem for Single-Forbidden `C_6`**:
Across **any** three pairwise-disjoint independent sets `J₀, J₁, J₂` in an
`InducedFree (cycleGraph 6)` graph `G` such that the two incident bipartite graphs `G[J₀ ∪ J₁]`
and `G[J₁ ∪ J₂]` are `P_4`-free (`¬ HasInducedP4 G (J₀ ∪ J₁)` and `¬ HasInducedP4 G (J₁ ∪ J₂)`,
with zero `P_4`-freeness assumption needed on `G[J₀ ∪ J₂]`!), **every** closed 6-walk
`x₀ ~ y₁ ~ z₂ ~ x'₀ ~ y'₁ ~ z'₂ ~ x₀` (`x₀, x'₀ ∈ J₀`, `y₁, y'₁ ∈ J₁`, `z₂, z'₂ ∈ J₂`) forces a
**transversal `3`-clique (`K_3`)** among `{x₀, y₁, z₂}`, `{x'₀, y₁, z₂}`, `{x₀, y₁, z'₂}`, or
`{x'₀, y'₁, z'₂}` (and hence `3 ≤ subCliqueNum G (J₀ ∪ J₁ ∪ J₂)`).
This eliminates odd-holonomy twisted `d · K_{h, h}` triangles and twisted partial-matching triangles. -/
theorem triangle_p4Free_sixWalk_forces_transversalTriangle_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : InducedFree (cycleGraph 6) G)
    {J₀ J₁ J₂ : Finset V}
    (hd01 : Disjoint J₀ J₁) (hd12 : Disjoint J₁ J₂) (hd02 : Disjoint J₀ J₂)
    (hJ₀ : G.IsIndepSet (J₀ : Set V))
    (hJ₁ : G.IsIndepSet (J₁ : Set V))
    (hJ₂ : G.IsIndepSet (J₂ : Set V))
    (hp4_01 : ¬ HasInducedP4 G (J₀ ∪ J₁))
    (hp4_12 : ¬ HasInducedP4 G (J₁ ∪ J₂))
    {x₀ x'₀ y₁ y'₁ z₂ z'₂ : V}
    (hx₀ : x₀ ∈ J₀) (hx'₀ : x'₀ ∈ J₀)
    (hy₁ : y₁ ∈ J₁) (hy'₁ : y'₁ ∈ J₁)
    (hz₂ : z₂ ∈ J₂) (hz'₂ : z'₂ ∈ J₂)
    (he1 : G.Adj x₀ y₁) (he2 : G.Adj y₁ z₂) (he3 : G.Adj z₂ x'₀)
    (he4 : G.Adj x'₀ y'₁) (he5 : G.Adj y'₁ z'₂) (he6 : G.Adj z'₂ x₀) :
    ((G.IsClique (({x₀, y₁, z₂} : Finset V) : Set V) ∧ ({x₀, y₁, z₂} : Finset V).card = 3) ∨
     (G.IsClique (({x'₀, y₁, z₂} : Finset V) : Set V) ∧ ({x'₀, y₁, z₂} : Finset V).card = 3) ∨
     (G.IsClique (({x₀, y₁, z'₂} : Finset V) : Set V) ∧ ({x₀, y₁, z'₂} : Finset V).card = 3) ∨
     (G.IsClique (({x'₀, y'₁, z'₂} : Finset V) : Set V) ∧ ({x'₀, y'₁, z'₂} : Finset V).card = 3)) ∧
    3 ≤ subCliqueNum G (J₀ ∪ J₁ ∪ J₂) := by
  by_cases h_x0_z2 : G.Adj x₀ z₂
  · have h := isThreeClique_of_disjoint_blocks hd01 hd12 hd02 hx₀ hy₁ hz₂ he1 he2 h_x0_z2
    exact ⟨Or.inl ⟨h.1, h.2.1⟩, h.2.2⟩
  · by_cases h_x'0_y1 : G.Adj x'₀ y₁
    · have h := isThreeClique_of_disjoint_blocks hd01 hd12 hd02 hx'₀ hy₁ hz₂ h_x'0_y1 he2 he3.symm
      exact ⟨Or.inr (Or.inl ⟨h.1, h.2.1⟩), h.2.2⟩
    · by_cases h_y1_z'2 : G.Adj y₁ z'₂
      · have h := isThreeClique_of_disjoint_blocks hd01 hd12 hd02 hx₀ hy₁ hz'₂ he1 h_y1_z'2 he6.symm
        exact ⟨Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1⟩)), h.2.2⟩
      · by_cases h_x'0_z'2 : G.Adj x'₀ z'₂
        · have h := isThreeClique_of_disjoint_blocks hd01 hd12 hd02 hx'₀ hy'₁ hz'₂ he4 he5 h_x'0_z'2
          exact ⟨Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1⟩)), h.2.2⟩
        · exfalso
          have h3_01 := (bipartite_p4Free_iff_threeStep_closure G hd01 hJ₀ hJ₁).mp hp4_01
          have h3_12 := (bipartite_p4Free_iff_threeStep_closure G hd12 hJ₁ hJ₂).mp hp4_12
          have hn_x0_y'1 : ¬ G.Adj x₀ y'₁ := fun hadj =>
            h_x'0_y1 (h3_01 x'₀ hx'₀ x₀ hx₀ y'₁ hy'₁ y₁ hy₁ he4 hadj he1)
          have hn_z2_y'1 : ¬ G.Adj z₂ y'₁ := fun hadj =>
            h_y1_z'2 (h3_12 y₁ hy₁ y'₁ hy'₁ z₂ hz₂ z'₂ hz'₂ he2 hadj.symm he5)
          have hne_x : x'₀ ≠ x₀ := fun heq => h_x0_z2 (heq ▸ he3.symm)
          have hne_y : y₁ ≠ y'₁ := fun heq => h_x'0_y1 (heq ▸ he4)
          have hne_z : z₂ ≠ z'₂ := fun heq => h_x0_z2 (heq ▸ he6).symm
          have hn_xx : ¬ G.Adj x'₀ x₀ := hJ₀ hx'₀ hx₀ hne_x
          have hn_yy : ¬ G.Adj y₁ y'₁ := hJ₁ hy₁ hy'₁ hne_y
          have hn_zz : ¬ G.Adj z₂ z'₂ := hJ₂ hz₂ hz'₂ hne_z
          let v : Fin 6 → V := ![x'₀, z₂, y₁, x₀, z'₂, y'₁]
          have emb : cycleGraph 6 ↪g G :=
            embedding_cycleGraph_six_of_spec v (by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp_all [v, SimpleGraph.adj_comm])
          exact hfree.false emb

/-- **Bipartite Induced-`P_4` External Anticomplete Wings & Induced-`P_5` Common-Neighbor Obstruction**:
For any disjoint independent sets `J₀, J₁` in an `InducedFree (cycleGraph 6)` graph `G`:
1. Around **every** cross-block induced `P_4` `(a₁, b₁, a₂, b₂)` (`a₁, a₂ ∈ J₀`, `b₁, b₂ ∈ J₁`,
   `a₁ ~ b₁ ~ a₂ ~ b₂`, `a₁ ≁ b₂`) and any vertex subset `U` disjoint from `{a₁, b₁, a₂, b₂}`,
   the external private `a₁`-wing `X_U = {x ∈ U | x ~ a₁ ∧ x ≁ b₁ ∧ x ≁ a₂ ∧ x ≁ b₂}` and external
   private `b₂`-wing `Y_U = {y ∈ U | y ~ b₂ ∧ y ≁ a₁ ∧ y ≁ b₁ ∧ y ≁ a₂}` form an **exact
   anticomplete pair** `IsAnticompletePair G X_U Y_U`.
2. Around **every** cross-block induced `P_5` `(b₀, a₁, b₁, a₂, b₂)` (`a₁, a₂ ∈ J₀`,
   `b₀, b₁, b₂ ∈ J₁`, `b₀ ~ a₁ ~ b₁ ~ a₂ ~ b₂`, `a₁ ≁ b₂`, `b₀ ≁ a₂`), **no** vertex `z : V`
   can be adjacent to `{b₀, b₂}` while non-adjacent to `{a₁, b₁, a₂}` — directly explaining why
   3-block generalized quadrangles (`GQ(2, 2)`) always contain induced `C_6`. -/
theorem bipartite_inducedP4_thirdSet_anticomplete_and_p5_no_common_neighbor_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {J₀ J₁ : Finset V}
    (hJ₀ : G.IsIndepSet (J₀ : Set V)) (hJ₁ : G.IsIndepSet (J₁ : Set V))
    {a₁ a₂ b₁ b₂ : V}
    (ha₁ : a₁ ∈ J₀) (ha₂ : a₂ ∈ J₀) (hb₁ : b₁ ∈ J₁) (hb₂ : b₂ ∈ J₁)
    (he1 : G.Adj a₁ b₁) (he2 : G.Adj b₁ a₂) (he3 : G.Adj a₂ b₂)
    (hn_a1_b2 : ¬ G.Adj a₁ b₂) :
    (∀ U : Finset V,
      let Q : Finset V := {a₁, b₁, a₂, b₂}
      let X_U := U.filter (fun x => x ∉ Q ∧ G.Adj x a₁ ∧ ¬ G.Adj x b₁ ∧ ¬ G.Adj x a₂ ∧ ¬ G.Adj x b₂)
      let Y_U := U.filter (fun y => y ∉ Q ∧ G.Adj y b₂ ∧ ¬ G.Adj y a₁ ∧ ¬ G.Adj y b₁ ∧ ¬ G.Adj y a₂)
      IsAnticompletePair G X_U Y_U) ∧
    (∀ {b₀ z : V}, b₀ ∈ J₁ → G.Adj b₀ a₁ → ¬ G.Adj b₀ a₂ →
      G.Adj z b₀ → G.Adj z b₂ → ¬ G.Adj z a₁ → ¬ G.Adj z b₁ → ¬ G.Adj z a₂ → False) := by
  have hne_a : a₁ ≠ a₂ := fun h => hn_a1_b2 (h ▸ he3)
  have hne_b : b₁ ≠ b₂ := fun h => hn_a1_b2 (h ▸ he1)
  have hn_aa : ¬ G.Adj a₁ a₂ := hJ₀ ha₁ ha₂ hne_a
  have hn_bb : ¬ G.Adj b₁ b₂ := hJ₁ hb₁ hb₂ hne_b
  refine ⟨fun U =>
    isAnticompletePair_privateNeighbors_of_induced_P4_of_inducedFree_cycleGraph_six
      hfree he1 he2 he3 hn_aa hn_a1_b2 hn_bb U, ?_⟩
  intro b₀ z hb₀ he0 hn_b0_a2 hzb0 hzb2 hza1 hzb1 hza2
  have hne_b01 : b₀ ≠ b₁ := fun h => hn_b0_a2 (h ▸ he2)
  have hne_b02 : b₀ ≠ b₂ := fun h => hn_b0_a2 (h ▸ he3.symm)
  have hn_b01 : ¬ G.Adj b₀ b₁ := hJ₁ hb₀ hb₁ hne_b01
  have hn_b02 : ¬ G.Adj b₀ b₂ := hJ₁ hb₀ hb₂ hne_b02
  let v : Fin 6 → V := ![b₀, a₁, b₁, a₂, b₂, z]
  have emb : cycleGraph 6 ↪g G :=
    embedding_cycleGraph_six_of_spec v (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [v, SimpleGraph.adj_comm])
  exact hfree.false emb

/-! ## Part 4: Quarter-Core Potential Step, Unified Median-Half-Core Reduction for `cycleGraph 6`, and `Fin 12` Holonomy Witness -/

/-- **Quarter-Covering Multiplicative Independence-Drop Potential Closure**:
If a nonempty subset `U_cov ⊆ W` covers at least `1 / 4` of `W` (`W.card ≤ 4 * U_cov.card`,
`U_cov.card < W.card`) and satisfies `(subIndepNum G U_cov : ℝ) ≤ ρ * (subIndepNum G W : ℝ)`
(`0 < ρ < 1`), then for every exponent `E ≥ (c * Real.log 4) / (- Real.log ρ)` (`0 < c`),
`(W.card : ℝ) ^ c * (subIndepNum G U_cov : ℝ) ^ E ≤ (U_cov.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E`. -/
theorem quarterCore_mulIndepDrop_closes_scaleFree_potential
    {V : Type*} (G : SimpleGraph V)
    {c ρ E : ℝ} (hc_pos : 0 < c) (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hE_ge : (c * Real.log 4) / (- Real.log ρ) ≤ E)
    {W U_cov : Finset V} (hcov : W.card ≤ 4 * U_cov.card)
    (hdrop : (subIndepNum G U_cov : ℝ) ≤ ρ * (subIndepNum G W : ℝ)) :
    (W.card : ℝ) ^ c * (subIndepNum G U_cov : ℝ) ^ E ≤
      (U_cov.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
  let E₀ : ℝ := (c * Real.log 4) / (- Real.log ρ)
  have hE₀_pos : 0 < E₀ :=
    div_pos (mul_pos hc_pos (Real.log_pos (by norm_num))) (neg_pos.mpr hlogρ_neg)
  have hE_pos : 0 < E := lt_of_lt_of_le hE₀_pos hE_ge
  have h4c_ρE : (4 : ℝ) ^ c * (ρ ^ E) ≤ 1 := by
    have hρ_le : ρ ^ E ≤ ρ ^ E₀ :=
      Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt1.le hE_ge
    have hprod_eq1 : (4 : ℝ) ^ c * (ρ ^ E₀) = 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hρ_pos,
        ← Real.exp_add]
      have hlogρ_ne : Real.log ρ ≠ 0 := hlogρ_neg.ne
      have hzero : Real.log 4 * c + Real.log ρ * E₀ = 0 := by
        dsimp only [E₀]
        rw [mul_div_assoc', div_neg, mul_comm (Real.log ρ), mul_div_cancel_right₀ _ hlogρ_ne]
        ring
      rw [hzero, Real.exp_zero]
    calc
      (4 : ℝ) ^ c * (ρ ^ E) ≤ (4 : ℝ) ^ c * (ρ ^ E₀) :=
        mul_le_mul_of_nonneg_left hρ_le (by positivity)
      _ = 1 := hprod_eq1
  have hWc_le : (W.card : ℝ) ^ c ≤ (4 : ℝ) ^ c * (U_cov.card : ℝ) ^ c := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hcov) hc_pos.le
  have hUα_le : (subIndepNum G U_cov : ℝ) ^ E ≤
      (ρ ^ E) * (subIndepNum G W : ℝ) ^ E := by
    rw [← Real.mul_rpow hρ_pos.le (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hdrop hE_pos.le
  calc
    (W.card : ℝ) ^ c * (subIndepNum G U_cov : ℝ) ^ E
        ≤ ((4 : ℝ) ^ c * (U_cov.card : ℝ) ^ c) *
            ((ρ ^ E) * (subIndepNum G W : ℝ) ^ E) :=
          mul_le_mul hWc_le hUα_le (by positivity) (by positivity)
    _ = ((4 : ℝ) ^ c * (ρ ^ E)) *
          ((U_cov.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) := by ring
    _ ≤ 1 * ((U_cov.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) :=
          mul_le_mul_of_nonneg_right h4c_ρE (by positivity)
    _ = (U_cov.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := one_mul _

/-- **Unified Median-Half-Core & Two-Level Hard-Conflict Reduction for
`HasErdosHajnalProperty (cycleGraph 6)`**:
Combines `exists_median_coDegeneracy_dualCore`, `median_halfCore_quarterPacking_or_indepDrop_or_clique`,
`activeNode_purePair_closes_scaleFree_potential`, `quarterCore_mulIndepDrop_closes_scaleFree_potential`,
and `no_hardCycle_modNonDiag_of_inducedFree_cycleGraph_six` inside the active-potential engine:
to prove `HasErdosHajnalProperty (cycleGraph 6)` unconditionally, it suffices to close active nodes
`W` (`M₁ ≤ W.card`, `3 ≤ subIndepNum H W`, `M₁ ^ c * (subIndepNum H W) ^ E < W.card ^ c`) that are
locally `(1 / K₀)`-pure-pair-free and carry **simultaneously**:
* a median co-degeneracy threshold `1 ≤ D_star` with `W.card ≤ 2 * (D_star + 1) * subCliqueNum H W`,
* a `D_star`-co-degenerate half-core `P_star ⊆ W` (`W.card ≤ 2 * P_star.card`,
  `E_non(P_star) ≤ 2 * D_star * P_star.card`),
* a `D_star`-minimum-non-degree half-core `S_star ⊆ W` (`W.card < 2 * S_star.card`,
  `∀ u ∈ S_star, D_star ≤ nondeg_{S_star}(u)`), and
* a `> 1 / 4`-covering packing of `T ≥ 1` pairwise-disjoint `k`-independent blocks
  `J : Fin T → Finset (Fin m)` inside `P_star` (`k = ⌊(15 / 16) * subIndepNum H W⌋ + 1`,
  `E_cross(J) + T * k * (k - 1) ≤ 2 * D_star * P_star.card`) whose two-level conflict pair
  `(hardConflictGraph H k J, modConflictGraph H k J)` forbids cross-`C_4` non-diagonals. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_medianHalfCore_hardConflict_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 2 ≤ K₀) (hM₁ : 8 ≤ M₁)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hclose :
      let E : ℝ := max ((c * Real.log 4) / (- Real.log (15 / 16)))
                       ((c * Real.log (K₀ : ℝ)) / Real.log 2)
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
          (¬ ∃ A B : Finset (Fin m), A ⊆ W ∧ B ⊆ W ∧
            W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair H A B) →
          let k := Nat.floor ((15 / 16 : ℝ) * (subIndepNum H W : ℝ)) + 1
          ∀ (D_star T : ℕ) (P_star S_star : Finset (Fin m)) (J : Fin T → Finset (Fin m)),
            1 ≤ D_star → 1 ≤ T →
            P_star ⊆ W → W.card ≤ 2 * P_star.card →
            W.card ≤ 2 * (D_star + 1) * subCliqueNum H W →
            (P_star.sum (fun u => (P_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card)) ≤
              2 * D_star * P_star.card →
            S_star ⊆ W → W.card < 2 * S_star.card →
            (∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card) →
            ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J →
            W.card < 4 * (Finset.univ.biUnion J).card →
            (∀ t : Fin T, J t ⊆ P_star ∧ H.IsIndepSet ((J t) : Set (Fin m)) ∧ (J t).card = k) →
            (Finset.univ.offDiag.sum (fun p => bipNonedges H (J p.1) (J p.2))) +
              T * (k * (k - 1)) ≤ 2 * D_star * P_star.card →
            (∀ u₀ u₁ u₂ u₃ : Fin T, u₀ ≠ u₂ → u₁ ≠ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₁ →
              (hardConflictGraph H k J).Adj u₁ u₂ →
              (hardConflictGraph H k J).Adj u₂ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₃ →
              (modConflictGraph H k J).Adj u₀ u₂ ∨ (modConflictGraph H k J).Adj u₁ u₃) →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
              2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
              IsCompleteBlockade H D' ∧
              (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
            (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
              (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
                (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  let ρ₁ : ℝ := 15 / 16
  have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; norm_num
  have hρ₁_lt1 : ρ₁ < 1 := by dsimp only [ρ₁]; norm_num
  have hlogρ₁_neg : Real.log ρ₁ < 0 := Real.log_neg hρ₁_pos hρ₁_lt1
  let E₁ : ℝ := (c * Real.log 4) / (- Real.log ρ₁)
  let E₂ : ℝ := (c * Real.log (K₀ : ℝ)) / Real.log 2
  let E : ℝ := max E₁ E₂
  have hE₁_pos : 0 < E₁ :=
    div_pos (mul_pos hc_pos (Real.log_pos (by norm_num))) (neg_pos.mpr hlogρ₁_neg)
  have hE_pos : 0 < E := lt_of_lt_of_le hE₁_pos (le_max_left E₁ E₂)
  let δ : ℝ := min (1 / 4) (c / (2 * E))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let d_nat : ℕ := Nat.ceil (4 / c) + 1
  have h4c_le : 4 / c ≤ (d_nat : ℝ) := by
    have h1 : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil (4 / c)
    dsimp only [d_nat]; push_cast; linarith
  let M₀ : ℕ := M₁ ^ d_nat + 2
  have hKc_halfE : (K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E) ≤ 1 := by
    have hE_ge_E₂ : E₂ ≤ E := le_max_right E₁ E₂
    have hhalf_le : (1 / 2 : ℝ) ^ E ≤ (1 / 2 : ℝ) ^ E₂ :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hE_ge_E₂
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hprod_eq1 : (K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E₂) = 1 := by
      rw [Real.rpow_def_of_pos hK₀_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ← Real.exp_add]
      have hlog_half : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
        rw [one_div, Real.log_inv]
      have hzero : Real.log (K₀ : ℝ) * c + Real.log (1 / 2 : ℝ) * E₂ = 0 := by
        dsimp only [E₂]; rw [hlog_half]
        field_simp [hlog2_pos.ne']; ring
      rw [hzero, Real.exp_zero]
    calc
      (K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E)
          ≤ (K₀ : ℝ) ^ c * ((1 / 2 : ℝ) ^ E₂) :=
            mul_le_mul_of_nonneg_left hhalf_le (by positivity)
      _ = 1 := hprod_eq1
  refine hasErdosHajnalProperty_cycleGraph_six_of_arbitraryScale_purePairFree_core
    hK hδ_pos hδ_lt (c₀ := c / 4) (by positivity) (M₀ := M₀) ?_
  intro m H hdec_H hm hfree hα hno_pure hp4 h2k2 hc4
  have hm_pos : 1 ≤ m := by dsimp only [M₀] at hm; omega
  have hstep : ∀ W : Finset (Fin m), W ⊆ Finset.univ → M₁ ≤ W.card → 3 ≤ subIndepNum H W →
      (M₁ : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E < (W.card : ℝ) ^ c →
      (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
      (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
        2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
        IsCompleteBlockade H D' ∧
        (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
      (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E) := by
    intro W _ hW_M₁ hW_ind hW_act
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hloc_pure : ∃ A B : Finset (Fin m), A ⊆ W ∧ B ⊆ W ∧
        W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair H A B
    · obtain ⟨A, B, hAW, hBW, hA_big, hB_big, hpure⟩ := hloc_pure
      rcases activeNode_purePair_closes_scaleFree_potential H hK₀ hW_ne hc_pos hE_pos
        hKc_le2 hKc_halfE hAW hBW hA_big hB_big hpure with
        ⟨D', hD'_sub, hD'_blk, hD'_rpow⟩ | hZ
      · exact Or.inr (Or.inl ⟨2, D', by decide, hD'_sub, hD'_blk, hD'_rpow⟩)
      · exact Or.inr (Or.inr hZ)
    · let k := Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) + 1
      have hk_pos : 1 ≤ k := by dsimp only [k]; omega
      have hk_le_α : k ≤ subIndepNum H W := by
        have hfl_le : (Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) : ℝ) ≤
            ρ₁ * (subIndepNum H W : ℝ) :=
          Nat.floor_le (mul_nonneg hρ₁_pos.le (Nat.cast_nonneg _))
        have hα3 : (3 : ℝ) ≤ (subIndepNum H W : ℝ) := by exact_mod_cast hW_ind
        have hstrict : (Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) : ℝ) < (subIndepNum H W : ℝ) := by
          dsimp only [ρ₁] at hfl_le; linarith
        have hlt_nat : Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) < subIndepNum H W := by
          exact_mod_cast hstrict
        dsimp only [k]; omega
      have h15_16 : 15 * subIndepNum H W < 16 * k := by
        have hlt_fl : ρ₁ * (subIndepNum H W : ℝ) <
            (Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h16 : (15 : ℝ) * (subIndepNum H W : ℝ) < 16 * (k : ℝ) := by
          dsimp only [k, ρ₁] at hlt_fl ⊢; push_cast; linarith
        exact_mod_cast h16
      rcases median_halfCore_quarterPacking_or_indepDrop_or_clique H (W := W) (k := k)
        (by omega) hk_pos with
        hcl_half | ⟨U'', hU''_W, hU''_cov, hU''_ind⟩ |
        ⟨D_star, T, P_star, S_star, J, hD_pos, hT_pos, hPW, hP_half, hW_cl, hEnon_P,
          hSW, hS_half, hS_min, hdisj, _, hW_cov, hJ_props, hEnon_cross⟩
      · left
        have hW8 : (8 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast (hM₁.trans hW_M₁)
        have hW_rpow_le : (W.card : ℝ) ^ c ≤ (W.card : ℝ) / 2 := by
          have hc3 : (W.card : ℝ) ^ c ≤ (W.card : ℝ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hc_le
          have hcube : ((W.card : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (W.card : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
          have hle_half : (W.card : ℝ) ^ (1 / 3 : ℝ) ≤ (W.card : ℝ) / 2 := by
            by_contra hgt
            push Not at hgt
            have hnn : (0 : ℝ) ≤ (W.card : ℝ) / 2 := by linarith
            have hc_gt : ((W.card : ℝ) / 2) ^ (3 : ℕ) <
                ((W.card : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
              pow_lt_pow_left₀ hgt hnn (by decide)
            rw [hcube] at hc_gt
            have hpow3 : ((W.card : ℝ) / 2) ^ (3 : ℕ) =
                (W.card : ℝ) * ((W.card : ℝ) * (W.card : ℝ)) / 8 := by ring
            have hsq64 : (64 : ℝ) ≤ (W.card : ℝ) * (W.card : ℝ) := by nlinarith
            rw [hpow3] at hc_gt
            nlinarith
          exact hc3.trans hle_half
        have hcl_r : (W.card : ℝ) / 2 ≤ (subCliqueNum H W : ℝ) := by
          have : (W.card : ℝ) ≤ 2 * (subCliqueNum H W : ℝ) := by exact_mod_cast hcl_half
          linarith
        exact hW_rpow_le.trans hcl_r
      · right; right
        have hU''_ne : U''.Nonempty := Finset.card_pos.mp (by omega)
        have hU''_lt : U''.card < W.card := by
          by_contra hge
          have heq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W (by omega)
          subst heq
          omega
        have hU''_drop_r : (subIndepNum H U'' : ℝ) ≤ ρ₁ * (subIndepNum H W : ℝ) := by
          have h1 : (subIndepNum H U'' : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hU''_ind
          have h2 : ((k - 1 : ℕ) : ℝ) ≤ ρ₁ * (subIndepNum H W : ℝ) := by
            dsimp only [k]
            rw [Nat.add_sub_cancel]
            exact Nat.floor_le (mul_nonneg hρ₁_pos.le (Nat.cast_nonneg _))
          exact h1.trans h2
        exact ⟨U'', hU''_W, hU''_ne, hU''_lt,
          quarterCore_mulIndepDrop_closes_scaleFree_potential H hc_pos hρ₁_pos hρ₁_lt1
            (le_max_left E₁ E₂) hU''_cov hU''_drop_r⟩
      · have hno_c4 : ∀ u₀ u₁ u₂ u₃ : Fin T, u₀ ≠ u₂ → u₁ ≠ u₃ →
            (hardConflictGraph H k J).Adj u₀ u₁ →
            (hardConflictGraph H k J).Adj u₁ u₂ →
            (hardConflictGraph H k J).Adj u₂ u₃ →
            (hardConflictGraph H k J).Adj u₀ u₃ →
            (modConflictGraph H k J).Adj u₀ u₂ ∨ (modConflictGraph H k J).Adj u₁ u₃ := by
          intro u₀ u₁ u₂ u₃ h02 h13 ha01 ha12 ha23 ha03
          by_contra hnor
          push Not at hnor
          exact no_hardCycle_modNonDiag_of_inducedFree_cycleGraph_six hfree hk_pos h15_16 J
            (fun t => (hJ_props t).1.trans hPW) hdisj
            (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2)
            h02 h13 ha01 ha12 ha23 ha03 hnor.1 hnor.2
        exact @hclose m hm_pos H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4
  have hroot :=
    @subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop_of_activePotential
      (Fin m) _ H hdec_H M₁ (by omega) c E hc_pos hc_le hE_pos Finset.univ hstep
      Finset.univ (Finset.Subset.refl _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hcard_univ : (Finset.univ : Finset (Fin m)).card = m := by simp
  rw [hcard_univ] at hroot
  have hcl_le_homog : (subCliqueNum H Finset.univ : ℝ) ≤ (homogNum H : ℝ) := by
    have h1 : subCliqueNum H Finset.univ ≤ H.cliqueNum := subCliqueNum_le_cliqueNum H Finset.univ
    have h2 : H.cliqueNum ≤ homogNum H := le_max_left _ _
    exact_mod_cast (h1.trans h2)
  have hα_univ_le : (subIndepNum H Finset.univ : ℝ) ≤ (m : ℝ) ^ δ := by
    have h1 : subIndepNum H Finset.univ ≤ H.indepNum := subIndepNum_le_indepNum H Finset.univ
    exact (by exact_mod_cast h1 : (subIndepNum H Finset.univ : ℝ) ≤ (H.indepNum : ℝ)).trans hα
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hαE_le : (subIndepNum H Finset.univ : ℝ) ^ E ≤ (m : ℝ) ^ (c / 2) := by
    calc
      (subIndepNum H Finset.univ : ℝ) ^ E
          ≤ ((m : ℝ) ^ δ) ^ E :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hα_univ_le hE_pos.le
      _ = (m : ℝ) ^ (δ * E) := (Real.rpow_mul (by positivity) δ E).symm
      _ ≤ (m : ℝ) ^ (c / 2) := by
            refine Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_
            have : δ ≤ c / (2 * E) := min_le_right _ _
            have : δ * E ≤ (c / (2 * E)) * E := mul_le_mul_of_nonneg_right this hE_pos.le
            have hcancel : (c / (2 * E)) * E = c / 2 := by field_simp [hE_pos.ne']
            linarith
  have hM₁_le_mc4 : (M₁ : ℝ) ^ c ≤ (m : ℝ) ^ (c / 4) := by
    have hM₁_d : M₁ ^ d_nat ≤ m := by dsimp only [M₀] at hm; omega
    have hM₁_r : ((M₁ : ℝ) ^ (d_nat : ℝ)) ≤ (m : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hM₁_d
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
    have h1 : (M₁ : ℝ) ^ (4 / c) ≤ (M₁ : ℝ) ^ (d_nat : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M₁)) h4c_le
    have h2 : (M₁ : ℝ) ^ (4 / c) ≤ (m : ℝ) := h1.trans hM₁_r
    calc
      (M₁ : ℝ) ^ c = ((M₁ : ℝ) ^ (4 / c)) ^ (c ^ 2 / 4) := by
        rw [← Real.rpow_mul hM₁_pos.le]
        congr 1; field_simp [hc_pos.ne']
      _ ≤ (m : ℝ) ^ (c ^ 2 / 4) :=
        Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ ≤ (m : ℝ) ^ (c / 4) := by
        refine Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_
        have hc1 : c ≤ 1 := by linarith
        nlinarith
  have hmc_le : (m : ℝ) ^ c ≤ (m : ℝ) ^ (3 * c / 4) * (homogNum H : ℝ) := by
    calc
      (m : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum H Finset.univ : ℝ) ^ E *
            (subCliqueNum H Finset.univ : ℝ) := hroot
      _ ≤ ((m : ℝ) ^ (c / 4) * (m : ℝ) ^ (c / 2)) * (homogNum H : ℝ) := by
            refine mul_le_mul (mul_le_mul hM₁_le_mc4 hαE_le (by positivity) (by positivity))
              hcl_le_homog (by positivity) (by positivity)
      _ = (m : ℝ) ^ (3 * c / 4) * (homogNum H : ℝ) := by
            rw [← Real.rpow_add (by positivity)]
            ring_nf
  have hmc_split : (m : ℝ) ^ c = (m : ℝ) ^ (3 * c / 4) * (m : ℝ) ^ (c / 4) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  rw [hmc_split] at hmc_le
  have hpos_3c4 : (0 : ℝ) < (m : ℝ) ^ (3 * c / 4) := Real.rpow_pos_of_pos (by positivity) _
  exact le_of_mul_le_mul_left hmc_le hpos_3c4

/-! ### Non-Vacuity Witness on `Fin 12`: Untwisted vs. Twisted 3-Block `2 · K_{2, 2}` -/

private def untwistedTwoK22Adj (x y : Fin 12) : Prop :=
  x.1 / 4 ≠ y.1 / 4 ∧ (x.1 % 4) / 2 = (y.1 % 4) / 2

private def untwistedTwoK22Graph : SimpleGraph (Fin 12) where
  Adj := untwistedTwoK22Adj
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def twistedTwoK22Adj (x y : Fin 12) : Prop :=
  x.1 / 4 ≠ y.1 / 4 ∧
    (((x.1 / 4 = 0 ∧ y.1 / 4 = 2) ∨ (x.1 / 4 = 2 ∧ y.1 / 4 = 0)) ∧
        (x.1 % 4) / 2 ≠ (y.1 % 4) / 2 ∨
      ¬ ((x.1 / 4 = 0 ∧ y.1 / 4 = 2) ∨ (x.1 / 4 = 2 ∧ y.1 / 4 = 0)) ∧
        (x.1 % 4) / 2 = (y.1 % 4) / 2)

private def twistedTwoK22Graph : SimpleGraph (Fin 12) where
  Adj := twistedTwoK22Adj
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨h02, hne⟩ | ⟨hn02, heq⟩
    · exact Or.inl ⟨by tauto, hne.symm⟩
    · exact Or.inr ⟨by tauto, heq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem untwistedTwoK22_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) untwistedTwoK22Graph := by
  refine ⟨fun emb => ?_⟩
  have ha01 : untwistedTwoK22Adj (emb 0) (emb 1) := emb.map_rel_iff.mpr (by decide)
  have ha12 : untwistedTwoK22Adj (emb 1) (emb 2) := emb.map_rel_iff.mpr (by decide)
  have ha23 : untwistedTwoK22Adj (emb 2) (emb 3) := emb.map_rel_iff.mpr (by decide)
  have hn02 : ¬ untwistedTwoK22Adj (emb 0) (emb 2) :=
    fun h => (by decide : ¬ (cycleGraph 6).Adj 0 2) (emb.map_rel_iff.mp h)
  have hn03 : ¬ untwistedTwoK22Adj (emb 0) (emb 3) :=
    fun h => (by decide : ¬ (cycleGraph 6).Adj 0 3) (emb.map_rel_iff.mp h)
  have hf02 : ((emb 0).1 % 4) / 2 = ((emb 2).1 % 4) / 2 := ha01.2.trans ha12.2
  have hf03 : ((emb 0).1 % 4) / 2 = ((emb 3).1 % 4) / 2 := hf02.trans ha23.2
  have hb02 : (emb 0).1 / 4 = (emb 2).1 / 4 := by
    by_contra hne; exact hn02 ⟨hne, hf02⟩
  have hb03 : (emb 0).1 / 4 = (emb 3).1 / 4 := by
    by_contra hne; exact hn03 ⟨hne, hf03⟩
  exact ha23.1 (hb02.symm.trans hb03)

private theorem twistedTwoK22_not_inducedFree_cycleGraph_six :
    ¬ InducedFree (cycleGraph 6) twistedTwoK22Graph := by
  intro hfree
  let v : Fin 6 → Fin 12 := ![0, 4, 8, 2, 6, 10]
  have emb : cycleGraph 6 ↪g twistedTwoK22Graph :=
    embedding_cycleGraph_six_of_spec v (by
      intro i j hij
      revert hij
      fin_cases i <;> fin_cases j <;>
        (dsimp only [v];
          change _ < _ → (twistedTwoK22Adj _ _ ↔ _);
          unfold twistedTwoK22Adj; decide))
  exact hfree.false emb

private theorem twistedTwoK22_threeStep {u v : Fin 3} (huv : u ≠ v)
    {a₁ a₂ b₁ b₂ : Fin 12}
    (hba₁ : a₁.1 / 4 = u.1) (hba₂ : a₂.1 / 4 = u.1)
    (hbb₁ : b₁.1 / 4 = v.1) (hbb₂ : b₂.1 / 4 = v.1)
    (h11 : twistedTwoK22Adj a₁ b₁)
    (h21 : twistedTwoK22Adj a₂ b₁)
    (h22 : twistedTwoK22Adj a₂ b₂) :
    twistedTwoK22Adj a₁ b₂ := by
  have huv_val : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
  have hf1 : (a₁.1 % 4) / 2 < 2 := by omega
  have hf2 : (a₂.1 % 4) / 2 < 2 := by omega
  have hf3 : (b₁.1 % 4) / 2 < 2 := by omega
  have hf4 : (b₂.1 % 4) / 2 < 2 := by omega
  unfold twistedTwoK22Adj at h11 h21 h22 ⊢
  rw [hba₁, hbb₁] at h11
  rw [hba₂, hbb₁] at h21
  rw [hba₂, hbb₂] at h22
  rw [hba₁, hbb₂]
  rcases h11.2 with ⟨h02, hne1⟩ | ⟨hn02, heq1⟩
  · rcases h21.2 with ⟨_, hne2⟩ | ⟨hn, _⟩
    · rcases h22.2 with ⟨_, hne3⟩ | ⟨hn', _⟩
      · exact ⟨huv_val, Or.inl ⟨h02, by omega⟩⟩
      · exact (hn' h02).elim
    · exact (hn h02).elim
  · rcases h21.2 with ⟨h02', _⟩ | ⟨_, heq2⟩
    · exact (hn02 h02').elim
    · rcases h22.2 with ⟨h02'', _⟩ | ⟨_, heq3⟩
      · exact (hn02 h02'').elim
      · exact ⟨huv_val, Or.inr ⟨hn02, by omega⟩⟩

private theorem twistedTwoK22_triFree :
    ∀ x y z : Fin 12,
      ¬ (twistedTwoK22Adj x y ∧ twistedTwoK22Adj y z ∧ twistedTwoK22Adj x z) := by
  intro x y z ⟨hxy, hyz, hxz⟩
  have hbx : x.1 / 4 < 3 := by omega
  have hby : y.1 / 4 < 3 := by omega
  have hbz : z.1 / 4 < 3 := by omega
  have hfx : (x.1 % 4) / 2 < 2 := by omega
  have hfy : (y.1 % 4) / 2 < 2 := by omega
  have hfz : (z.1 % 4) / 2 < 2 := by omega
  unfold twistedTwoK22Adj at hxy hyz hxz
  obtain ⟨hneq_xy, hxy2⟩ := hxy
  obtain ⟨hneq_yz, hyz2⟩ := hyz
  obtain ⟨hneq_xz, hxz2⟩ := hxz
  rcases hxy2 with ⟨h02_xy, hne_xy⟩ | ⟨hn02_xy, heq_xy⟩ <;>
    rcases hyz2 with ⟨h02_yz, hne_yz⟩ | ⟨hn02_yz, heq_yz⟩ <;>
    rcases hxz2 with ⟨h02_xz, hne_xz⟩ | ⟨hn02_xz, heq_xz⟩ <;> omega

/-- **Non-Vacuity Satisfiability Witness Comparing Untwisted vs. Twisted 3-Block `2 · K_{2, 2}`
on `Fin 12`**:
Constructs two 12-vertex graphs across three pairwise-disjoint 4-independent blocks
`J₀ = {0,1,2,3}, J₁ = {4,5,6,7}, J₂ = {8,9,10,11}` where **all three pairwise bipartite graphs**
are isomorphic to `2 · K_{2, 2}` (`P_4`-free with `8 = 4 ^ 2 / 2` cross-edges):
* **Untwisted `2 · K_{2, 2, 2}`** (`G_untwist`) satisfies `InducedFree (cycleGraph 6) G_untwist`
  and contains transversal `3`-cliques (`3 ≤ subCliqueNum G_untwist univ`).
* **Odd-holonomy twisted `2 · K_{2, 2}`** (`G_twist`) has `¬ HasInducedP4 G_twist (J_u ∪ J_v)`
  for all three block pairs and is triangle-free (`∀ x y z, ¬ (G_twist.Adj x y ∧ G_twist.Adj y z ∧
  G_twist.Adj x z)`), forcing `¬ InducedFree (cycleGraph 6) G_twist` directly as predicted by
  `triangle_p4Free_sixWalk_forces_transversalTriangle_of_inducedFree_cycleGraph_six`. -/
theorem triangle_twoK22_holonomy_satisfiability_witness :
    ∃ (G_untwist G_twist : SimpleGraph (Fin 12))
      (_ : DecidableRel G_untwist.Adj) (_ : DecidableRel G_twist.Adj)
      (J : Fin 3 → Finset (Fin 12)),
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint J ∧
      (∀ t : Fin 3, G_untwist.IsIndepSet ((J t) : Set (Fin 12)) ∧
        G_twist.IsIndepSet ((J t) : Set (Fin 12)) ∧ (J t).card = 4) ∧
      (∀ u v : Fin 3, u ≠ v →
        ¬ HasInducedP4 G_untwist (J u ∪ J v) ∧ ¬ HasInducedP4 G_twist (J u ∪ J v)) ∧
      InducedFree (cycleGraph 6) G_untwist ∧
      3 ≤ subCliqueNum G_untwist Finset.univ ∧
      (∀ x y z : Fin 12, ¬ (G_twist.Adj x y ∧ G_twist.Adj y z ∧ G_twist.Adj x z)) ∧
      ¬ InducedFree (cycleGraph 6) G_twist := by
  let G_u := untwistedTwoK22Graph
  let G_t := twistedTwoK22Graph
  let instDecU : DecidableRel G_u.Adj := fun x y => by
    change Decidable (untwistedTwoK22Adj x y); unfold untwistedTwoK22Adj; infer_instance
  let instDecT : DecidableRel G_t.Adj := fun x y => by
    change Decidable (twistedTwoK22Adj x y); unfold twistedTwoK22Adj; infer_instance
  let J : Fin 3 → Finset (Fin 12) := fun t =>
    Finset.univ.filter (fun x : Fin 12 => x.1 / 4 = t.1)
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint J := by
    intro t₁ _ t₂ _ hne
    change Disjoint (J t₁) (J t₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne (Fin.ext ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
  have hJ_props : ∀ t : Fin 3,
      G_u.IsIndepSet ((J t) : Set (Fin 12)) ∧
      G_t.IsIndepSet ((J t) : Set (Fin 12)) ∧ (J t).card = 4 := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy _ h
      exact h.1 ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · intro x hx y hy _ h
      exact h.1 ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · fin_cases t <;> decide
  have hp4_pairs : ∀ u v : Fin 3, u ≠ v →
      ¬ HasInducedP4 G_u (J u ∪ J v) ∧ ¬ HasInducedP4 G_t (J u ∪ J v) := by
    intro u v huv
    have hduv : Disjoint (J u) (J v) := hdisj (Finset.mem_univ u) (Finset.mem_univ v) huv
    refine ⟨(bipartite_p4Free_iff_threeStep_closure G_u hduv (hJ_props u).1 (hJ_props v).1).mpr ?_,
      (bipartite_p4Free_iff_threeStep_closure G_t hduv (hJ_props u).2.1 (hJ_props v).2.1).mpr ?_⟩
    · intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ h11 h21 h22
      have hba₁ : a₁.1 / 4 = u.1 := (Finset.mem_filter.mp ha₁).2
      have hbb₂ : b₂.1 / 4 = v.1 := (Finset.mem_filter.mp hb₂).2
      have hne_blk : a₁.1 / 4 ≠ b₂.1 / 4 := by
        rw [hba₁, hbb₂]; exact fun h => huv (Fin.ext h)
      exact ⟨hne_blk, h11.2.trans (h21.2.symm.trans h22.2)⟩
    · intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ h11 h21 h22
      exact twistedTwoK22_threeStep huv
        (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
        (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2
        h11 h21 h22
  have hcl3 : 3 ≤ subCliqueNum G_u Finset.univ := by
    let C₃ : Finset (Fin 12) := {0, 4, 8}
    have hcl : G_u.IsClique (C₃ : Set (Fin 12)) := by
      intro x hx y hy hxy
      have hx3 : x = 0 ∨ x = 4 ∨ x = 8 := by simpa [C₃] using hx
      have hy3 : y = 0 ∨ y = 4 ∨ y = 8 := by simpa [C₃] using hy
      rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | (change untwistedTwoK22Adj _ _; unfold untwistedTwoK22Adj; decide)
    have hc : C₃.card = 3 := by decide
    rw [← hc]
    exact card_le_subCliqueNum_of_subset (Finset.subset_univ _) hcl
  exact ⟨G_u, G_t, instDecU, instDecT, J, hdisj, hJ_props, hp4_pairs,
    untwistedTwoK22_inducedFree_cycleGraph_six, hcl3, twistedTwoK22_triFree,
    twistedTwoK22_not_inducedFree_cycleGraph_six⟩

end TruthMines.ErdosHajnal
