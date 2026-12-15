/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6ActiveCrossHalfAndDualL2Obstruction

/-!
# Direct `P_good` `(7 / 8)`-Drop / Hub-Pivot Dichotomy, Transition-Tail Multi-Slice Operadic Hub Extension, and `r`-Stage Cascade into True `512`-Constant Co-Density for Single-Forbidden `C_6`

This module connects `threeEighthsConflictGraph` hub pinning (`C6ThreeEighthsConflictAndHubPinning.lean`)
and operadic complete-blockade flattening (`C6TransitionTailSpernerClosure.lean`) directly to the
Regime-I quarter-core `P_good` and the transition-tail core `(D_last, P_last, S_last)`:

1. **Direct `P_good` `(7 / 8)`-Drop Potential Closure vs. `> 9 / 4096` Hub-Pivot Theorem**
   (`coGood_sevenEighthsDrop_closes_or_hubPivot_of_inducedFree_cycleGraph_six`):
   * Whenever `1536 * D_star ≤ W.card` (`W.card < 4 * P_good.card`,
     `∀ u ∈ P_good, nondeg_{P_good}(u) ≤ 4 * D_star`, `8 ≤ a`, `subIndepNum G W = a`), any
     half-covering `((7 * a) / 8 + 1)`-packing inside `P_good` automatically has non-edge density
     `< 1 / 48`, ruling out ultra-dense `threeEighthsConflictGraph` completely.
   * Consequently, **either** `W` closes its scale-free active potential immediately under unchanged
     `hE_pivot` (`W.card < 456 * Z.card ≤ 8192 * Z.card`, `8 * subIndepNum G Z ≤ 7 * a`), **or**
     `P_good` pins a hub vertex `x₀ ∈ P_good` whose `P_good`-neighborhood
     `N₁ = P_good.filter (fun w => G.Adj x₀ w)` satisfies **`9 * W.card < 4096 * N₁.card`**,
     `1 + subCliqueNum G N₁ ≤ subCliqueNum G P_good`, **`7 * a < 8 * subIndepNum G N₁`**, and
     hereditary `≤ 4 * D_star` non-degree.
2. **Transition-Tail `S_last` Multi-Slice `(7 / 8)`-Drop / Operadic `(s + 2)`-Block Hub Extension /
   `> 1 / 48` Constant-Co-Density Subcore Trichotomy**
   (`transitionTail_slices_drop_or_operadicHub_or_denseSubcore_of_inducedFree_cycleGraph_six`):
   * Applies `((7 * a) / 8 + 1)`-packing and `threeEighthsConflictGraph` to the `> D_last / 4`
     disjoint slice union `U_cov = Finset.univ.biUnion Z_last ⊆ S_last ⊆ B_blk (Fin.last s)` from
     `C6TransitionTailSpernerClosure.lean`, yielding **either** a `D_last < 8 * U''.card`
     `(7 / 8)`-independence-drop subcore `U'' ⊆ S_last`, **or** an operadic flattening of `B_blk`
     into an **`(s + 2)`-block complete blockade** `B_ext : Fin (s + 2) → Finset V` inside `W`
     (`9 * D_last < 4096 * N_tail.card`, `s + 1 + subCliqueNum G N_tail ≤ subCliqueNum G W`), **or**
     a subcore `U_J ⊆ S_last` (`D_last < 8 * U_J.card`) with **true constant internal non-edge
     density `> 1 / 48`** (`U_J.card ^ 2 < 48 * E_non(U_J)`) and `U_J.card < 192 * D_star`.
3. **Single-Step & `r`-Stage Transition-Tail Cascade into True `512`-Constant Co-Density
   (`U_tail.card < 512 * D_tail`)**
   (`transitionTail_trueConstCoDensity_or_extendBlockade`,
   `iterated_transitionTail_cascade_to_trueConstCoDensity`,
   `transitionCascade12_operadic_witness`):
   * Whenever a transition tail `U_tail = B_blk (Fin.last s)` still has sublinear internal median
     co-degeneracy (`512 * D_tail ≤ U_tail.card`), re-applies `coGood_iterated_completeBlockade_to_constCoDensity`
     at rescaled exponent `c' = 2 * c` (`(W.card : ℝ) ^ (1 / 2) ≤ (U_tail.card : ℝ)`) and flattens via
     `completeBlockade_extend_last`, iterating for `r` stages (`((r + 1 : ℕ) : ℝ) * c ≤ 1 / 2`,
     `((r + 3 : ℕ) : ℝ) * c ≤ 1`) until **either** `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`
     closes, **or** `U_tail` reaches **true `512`-constant co-density `U_tail.card < 512 * D_tail`**
     (eliminating the `|W|^c` gap between `U_tail.card` and `D_tail`), **or** `B_blk` grows by at
     least `r` additional complete-blockade blocks (`s + r ≤ s'`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Direct `P_good` `(7 / 8)`-Drop Closure vs. `> 9 / 4096` Hub-Pivot Dichotomy -/

section ClassicalTransitionCascadeSection

open Classical

/-- **Direct Regime-I `P_good` `(7 / 8)`-Drop Potential Closure vs. `> 9 / 4096` Hub-Pivot Theorem**:
On any active node `W` (`1 ≤ D_star`, `1536 * D_star ≤ W.card`, `8 ≤ a`, `subIndepNum G W = a`,
`0 < c`, `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`) with quarter-core `P_good ⊆ W`
(`W.card < 4 * P_good.card`, `∀ u ∈ P_good, nondeg_{P_good}(u) ≤ 4 * D_star`) in an
`InducedFree (cycleGraph 6)` graph `G`, **either**:
1. **Immediate Scale-Free Potential Closure**:
   `∃ Z ⊆ P_good, Z.Nonempty ∧ Z.card < W.card ∧ W.card < 456 * Z.card ∧ 8 * subIndepNum G Z ≤ 7 * a`
   closing `(W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`, **or**
2. **Macroscopic `(7 / 8)`-Persisting Co-Bounded Hub Neighborhood Inside `P_good`**:
   `∃ x₀ ∈ P_good`, setting `N₁ := P_good.filter (fun w => G.Adj x₀ w)`,
   `9 * W.card < 4096 * N₁.card` (`W.card < 456 * N₁.card`),
   `1 + subCliqueNum G N₁ ≤ subCliqueNum G P_good`,
   `7 * a < 8 * subIndepNum G N₁`, and
   `∀ u ∈ N₁, (N₁.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star`. -/
theorem coGood_sevenEighthsDrop_closes_or_hubPivot_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W P_good : Finset V} {D_star a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hD_pos : 1 ≤ D_star)
    (h1536 : 1536 * D_star ≤ W.card)
    (ha_ge8 : 8 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hPg_W : P_good ⊆ W)
    (hW_lt_4Pg : W.card < 4 * P_good.card)
    (hPg_4D : ∀ u ∈ P_good, (P_good.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star) :
    (∃ Z ⊆ P_good, Z.Nonempty ∧ Z.card < W.card ∧ W.card < 456 * Z.card ∧
      8 * subIndepNum G Z ≤ 7 * a ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ x₀ ∈ P_good,
      let N₁ := P_good.filter (fun w => G.Adj x₀ w)
      9 * W.card < 4096 * N₁.card ∧
      1 + subCliqueNum G N₁ ≤ subCliqueNum G P_good ∧
      7 * a < 8 * subIndepNum G N₁ ∧
      (∀ u ∈ N₁, (N₁.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star)) := by
  have hPg_pos : 1 ≤ P_good.card := by omega
  let k_78 := (7 * a) / 8 + 1
  rcases greedy_halfCovering_indepDrop_or_disjoint_indepPacking G hPg_pos
      (k := k_78) (by dsimp only [k_78]; omega) with
    ⟨U'', hU''_Pg, hPg_2U'', hU''_ind⟩ |
    ⟨T_pg, J_pg, hT_pos, hJ_disj, hPg_lt_2J, hJ_props⟩
  · left
    have hU''_W : U'' ⊆ W := hU''_Pg.trans hPg_W
    have h8_7 : 8 * subIndepNum G U'' ≤ 7 * a := by
      change subIndepNum G U'' ≤ (7 * a) / 8 + 1 - 1 at hU''_ind
      omega
    have hU''_lt_W : U''.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hU''_W) (fun heq => ?_)
      have h_eq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W heq.ge
      rw [h_eq, hW_ind] at h8_7; omega
    have hdropW : 8 * subIndepNum G U'' ≤ 7 * subIndepNum G W := by rwa [hW_ind]
    have hpot := sevenEighthsDrop_8192_closes_scaleFree_potential G hc_pos hE_pivot
      (by omega) hdropW
    rw [hW_ind] at hpot
    exact ⟨U'', hU''_Pg, Finset.card_pos.mp (by omega), hU''_lt_W, by omega, h8_7, hpot⟩
  · set U_J := Finset.univ.biUnion J_pg
    have hUJ_Pg : U_J ⊆ P_good := Finset.biUnion_subset.mpr (fun t _ => (hJ_props t).1)
    have h192_lt : 192 * D_star < U_J.card := by omega
    have hcoSparse :
        48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) ≤ U_J.card ^ 2 := by
      have hsum_le :
          ∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card ≤
            U_J.card * (4 * D_star) := by
        calc ∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card
            ≤ ∑ _u ∈ U_J, (4 * D_star) := by
                refine Finset.sum_le_sum (fun u hu => ?_)
                exact (Finset.card_le_card (Finset.filter_subset_filter _ hUJ_Pg)).trans
                  (hPg_4D u (hUJ_Pg hu))
          _ = U_J.card * (4 * D_star) := by rw [Finset.sum_const, smul_eq_mul]
      calc 48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)
          ≤ 48 * (U_J.card * (4 * D_star)) := Nat.mul_le_mul_left 48 hsum_le
        _ = U_J.card * (192 * D_star) := by ring
        _ ≤ U_J.card * U_J.card := Nat.mul_le_mul_left _ h192_lt.le
        _ = U_J.card ^ 2 := (sq _).symm
    obtain ⟨u₀, x₀, S_good, B_sub, hx₀, _, _, h9_512, hsub_NPg, _, hclq_NPg⟩ :=
      coSparse_sevenEighthsPacking_forces_hubPinning hfree hT_pos (by omega)
        (fun t => (hJ_props t).1) hJ_disj (fun t => (hJ_props t).2.1)
        (fun t => (hJ_props t).2.2) hcoSparse
    let N₁ := P_good.filter (fun w => G.Adj x₀ w)
    have hUJ_eq : U_J.card = (Finset.univ.biUnion J_pg).card := rfl
    have hx₀_Pg : x₀ ∈ P_good := (hJ_props u₀).1 hx₀
    have hN₁_Pg : N₁ ⊆ P_good := Finset.filter_subset _ P_good
    have hN₁_ge : (S_good.biUnion B_sub).card ≤ N₁.card := Finset.card_le_card hsub_NPg
    have h9W_4096 : 9 * W.card < 4096 * N₁.card := by omega
    by_cases hdrop : 8 * subIndepNum G N₁ ≤ 7 * a
    · left
      have hN₁_W : N₁ ⊆ W := hN₁_Pg.trans hPg_W
      have hN₁_lt_W : N₁.card < W.card := by
        refine lt_of_le_of_ne (Finset.card_le_card hN₁_W) (fun heq => ?_)
        have h_eq : N₁ = W := Finset.eq_of_subset_of_card_le hN₁_W heq.ge
        rw [h_eq, hW_ind] at hdrop; omega
      have hdropW : 8 * subIndepNum G N₁ ≤ 7 * subIndepNum G W := by rwa [hW_ind]
      have hpot := sevenEighthsDrop_8192_closes_scaleFree_potential G hc_pos hE_pivot
        (by omega) hdropW
      rw [hW_ind] at hpot
      exact ⟨N₁, hN₁_Pg, Finset.card_pos.mp (by omega), hN₁_lt_W, by omega, hdrop, hpot⟩
    · right
      refine ⟨x₀, hx₀_Pg, h9W_4096, hclq_NPg, Nat.lt_of_not_le hdrop, fun u hu => ?_⟩
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hN₁_Pg)).trans
        (hPg_4D u (hN₁_Pg hu))

/-! ## Part 2: Transition-Tail `S_last` Multi-Slice `(7 / 8)`-Drop / Operadic Hub / Constant-Co-Density Trichotomy -/

/-- **Transition-Tail `S_last` Multi-Slice `(7 / 8)`-Drop / Operadic `(s + 2)`-Block Hub Extension /
`> 1 / 48` Constant-Co-Density Subcore Trichotomy**:
Given an `(s + 1)`-block complete blockade `B_blk : Fin (s + 1) → Finset V` inside `W` whose tail
`U_last = B_blk (Fin.last s)` (`∀ u ∈ U_last, nondeg_{U_last}(u) ≤ 4 * D_star`) contains `S_last`
and a slice union `U_cov ⊆ S_last` with `1 ≤ D_last` and `D_last < 4 * U_cov.card` (`2 ≤ a`) in an
`InducedFree (cycleGraph 6)` graph `G`, **either**:
1. **Tail `(7 / 8)`-Independence-Drop Subcore**:
   `∃ U'' ⊆ U_cov, U''.Nonempty ∧ D_last < 8 * U''.card ∧ 8 * subIndepNum G U'' ≤ 7 * a`,
2. **Operadic `(s + 2)`-Block Complete-Blockade Hub Extension**:
   `∃ (x₀ : V) (N_tail : Finset V) (B_ext : Fin (s + 2) → Finset V)` with `x₀ ∈ U_cov`,
   `N_tail = U_last.filter (fun w => G.Adj x₀ w)`, `9 * D_last < 4096 * N_tail.card`,
   `(∀ i, B_ext i ⊆ W ∧ (B_ext i).Nonempty)`, `IsCompleteBlockade G B_ext`, and
   `s + 1 + subCliqueNum G N_tail ≤ subCliqueNum G W`, **or**
3. **True Constant-Co-Density `> 1 / 48` Subcore Inside `U_cov ⊆ S_last`**:
   `∃ (T_l : ℕ) (J_l : Fin T_l → Finset V)` (`1 ≤ T_l`) pairwise-disjoint `((7 * a) / 8 + 1)`-independent
   sets inside `U_cov` whose union `U_J := Finset.univ.biUnion J_l` satisfies `D_last < 8 * U_J.card`,
   **`U_J.card ^ 2 < 48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)`**, and
   `U_J.card < 192 * D_star`. -/
theorem transitionTail_slices_drop_or_operadicHub_or_denseSubcore_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W S_last U_cov : Finset V} {s D_star D_last a : ℕ}
    {B_blk : Fin (s + 1) → Finset V}
    (ha_ge2 : 2 ≤ a)
    (hDl_pos : 1 ≤ D_last)
    (hB_props : ∀ j : Fin (s + 1), B_blk j ⊆ W ∧ (B_blk j).Nonempty)
    (hB_blk : IsCompleteBlockade G B_blk)
    (hSl_Ul : S_last ⊆ B_blk (Fin.last s))
    (hUcov_Sl : U_cov ⊆ S_last)
    (hUl_4D : ∀ u ∈ B_blk (Fin.last s),
      ((B_blk (Fin.last s)).filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star)
    (hDl_cov : D_last < 4 * U_cov.card) :
    (∃ U'' ⊆ U_cov, U''.Nonempty ∧ D_last < 8 * U''.card ∧ 8 * subIndepNum G U'' ≤ 7 * a) ∨
    (∃ (x₀ : V) (N_tail : Finset V) (B_ext : Fin (s + 2) → Finset V),
      x₀ ∈ U_cov ∧
      N_tail = (B_blk (Fin.last s)).filter (fun w => G.Adj x₀ w) ∧
      9 * D_last < 4096 * N_tail.card ∧
      (∀ i : Fin (s + 2), B_ext i ⊆ W ∧ (B_ext i).Nonempty) ∧
      IsCompleteBlockade G B_ext ∧
      (∑ i : Fin (s + 2), subCliqueNum G (B_ext i)) ≤ subCliqueNum G W ∧
      s + 1 + subCliqueNum G N_tail ≤ subCliqueNum G W) ∨
    (∃ (T_l : ℕ) (J_l : Fin T_l → Finset V),
      1 ≤ T_l ∧
      ((Finset.univ : Finset (Fin T_l)) : Set (Fin T_l)).PairwiseDisjoint J_l ∧
      (∀ t : Fin T_l,
        J_l t ⊆ U_cov ∧ G.IsIndepSet ((J_l t) : Set V) ∧ (J_l t).card = (7 * a) / 8 + 1) ∧
      let U_J := Finset.univ.biUnion J_l
      D_last < 8 * U_J.card ∧
      U_J.card ^ 2 < 48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) ∧
      U_J.card < 192 * D_star) := by
  let U_last := B_blk (Fin.last s)
  have hUcov_Ul : U_cov ⊆ U_last := hUcov_Sl.trans hSl_Ul
  have hUcov_pos : 1 ≤ U_cov.card := by omega
  let k_78 := (7 * a) / 8 + 1
  rcases greedy_halfCovering_indepDrop_or_disjoint_indepPacking G hUcov_pos
      (k := k_78) (by dsimp only [k_78]; omega) with
    ⟨U'', hU''_cov, hcov_2U'', hU''_ind⟩ |
    ⟨T_l, J_l, hTl_pos, hJl_disj, hcov_lt_2Jl, hJl_props⟩
  · left
    have h8_7 : 8 * subIndepNum G U'' ≤ 7 * a := by
      change subIndepNum G U'' ≤ (7 * a) / 8 + 1 - 1 at hU''_ind
      omega
    exact ⟨U'', hU''_cov, Finset.card_pos.mp (by omega), by omega, h8_7⟩
  · set U_J := Finset.univ.biUnion J_l
    have hUJ_cov : U_J ⊆ U_cov := Finset.biUnion_subset.mpr (fun t _ => (hJl_props t).1)
    have hUJ_Ul : U_J ⊆ U_last := hUJ_cov.trans hUcov_Ul
    have hDl_8UJ : D_last < 8 * U_J.card := by omega
    by_cases hdense_non :
        T_l ^ 2 < 8 * ((Finset.univ : Finset (Fin T_l)).offDiag.filter
          (fun p => ¬ (threeEighthsConflictGraph G a J_l).Adj p.1 p.2)).card
    · right; left
      obtain ⟨u₀, x₀, S_good, B_sub, hx₀, _, _, _, h9_512, hsub_NUl, _, _⟩ :=
        positiveDensity_nonThreeEighthsConflict_hub_pinning G hTl_pos (D_q := 8) (by decide : 1 ≤ 8)
          (fun t => ((hJl_props t).1).trans hUcov_Ul) hJl_disj
          (fun t => (hJl_props t).2.2) hdense_non
      let N_tail := U_last.filter (fun w => G.Adj x₀ w)
      have hUJ_eq : U_J.card = (Finset.univ.biUnion J_l).card := rfl
      have hx₀_cov : x₀ ∈ U_cov := (hJl_props u₀).1 hx₀
      have hx₀_Ul : x₀ ∈ U_last := hUcov_Ul hx₀_cov
      have hN_ge : (S_good.biUnion B_sub).card ≤ N_tail.card := Finset.card_le_card hsub_NUl
      have h9Dl_4096 : 9 * D_last < 4096 * N_tail.card := by omega
      have hN_ne : N_tail.Nonempty := Finset.card_pos.mp (by omega)
      let X : Fin 2 → Finset V := ![{x₀}, N_tail]
      have hX_props : ∀ t : Fin 2, X t ⊆ U_last ∧ (X t).Nonempty := by
        intro t
        fin_cases t
        · exact ⟨Finset.singleton_subset_iff.mpr hx₀_Ul, Finset.singleton_nonempty x₀⟩
        · exact ⟨Finset.filter_subset _ U_last, hN_ne⟩
      have hcomp_xN : IsCompletePair G {x₀} N_tail := by
        refine ⟨Finset.disjoint_singleton_left.mpr
          (fun h => G.loopless.irrefl x₀ (Finset.mem_filter.mp h).2),
          fun x hx w hw => ?_⟩
        rw [Finset.mem_singleton.mp hx]
        exact (Finset.mem_filter.mp hw).2
      have hX_blk : IsCompleteBlockade G X := by
        intro t₁ t₂ hne
        fin_cases t₁ <;> fin_cases t₂
        · exact False.elim (hne rfl)
        · exact hcomp_xN
        · exact ⟨hcomp_xN.1.symm, fun u hu v hv => (hcomp_xN.2 v hv u hu).symm⟩
        · exact False.elim (hne rfl)
      obtain ⟨B_ext, hBext_props, _, _, hBext_blk, hsum_cl, hs_add⟩ :=
        completeBlockade_extend_last G hB_props hB_blk hX_props hX_blk
      have hsum_X : 1 + subCliqueNum G N_tail ≤ ∑ t : Fin 2, subCliqueNum G (X t) := by
        rw [Fin.sum_univ_two]
        have h1 : 1 ≤ subCliqueNum G ({x₀} : Finset V) :=
          one_le_subCliqueNum (Finset.singleton_nonempty x₀)
        simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      exact ⟨x₀, N_tail, B_ext, hx₀_cov, rfl, h9Dl_4096, hBext_props, hBext_blk, hsum_cl,
        by omega⟩
    · right; right
      have hultra := Nat.le_of_not_lt hdense_non
      obtain ⟨h48, _⟩ := ultraDense_threeEighthsConflict_nonedgeDensity_and_outHub
        hfree hTl_pos ha_ge2 (fun t => ((hJl_props t).1).trans hUcov_Ul) hJl_disj
        (fun t => (hJl_props t).2.1) (fun t => (hJl_props t).2.2) hultra
      have hsum_le :
          ∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card ≤
            U_J.card * (4 * D_star) := by
        calc ∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card
            ≤ ∑ _u ∈ U_J, (4 * D_star) := by
                refine Finset.sum_le_sum (fun u hu => ?_)
                exact (Finset.card_le_card (Finset.filter_subset_filter _ hUJ_Ul)).trans
                  (hUl_4D u (hUJ_Ul hu))
          _ = U_J.card * (4 * D_star) := by rw [Finset.sum_const, smul_eq_mul]
      have hUJ_pos : 0 < U_J.card := by omega
      have hUJ_lt_192 : U_J.card < 192 * D_star := by
        have hlt_mul : U_J.card * U_J.card < U_J.card * (192 * D_star) := by
          calc U_J.card * U_J.card
              = U_J.card ^ 2 := (sq _).symm
            _ < 48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) := h48
            _ ≤ 48 * (U_J.card * (4 * D_star)) := Nat.mul_le_mul_left 48 hsum_le
            _ = U_J.card * (192 * D_star) := by ring
        exact Nat.lt_of_mul_lt_mul_left hlt_mul
      exact ⟨T_l, J_l, hTl_pos, hJl_disj, hJl_props, hDl_8UJ, h48, hUJ_lt_192⟩

/-! ## Part 3: Single-Step & `r`-Stage Transition-Tail Cascade into True `512`-Constant Co-Density -/

/-- **Single-Step Transition-Tail Refinement into True `512`-Constant Co-Density vs. Blockade Extension**:
Given an `(s + 1)`-block complete blockade `B_blk : Fin (s + 1) → Finset V` inside `W` (`1 ≤ W.card`,
`0 < c`, `1 / 2 ≤ e`, `3 * c ≤ e`) whose tail `U_tail = B_blk (Fin.last s)` satisfies
`(5 / 2 : ℝ) * (W.card : ℝ) ^ e < (U_tail.card : ℝ)`, **either**:
1. **Polynomial Clique Closure**: `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`,
2. **True `512`-Constant Co-Density Tail Core Reached (`U_tail.card < 512 * D_tail`)**:
   `U_tail` admits a median dual core `(D_tail, P_tail, S_tail)` with **`U_tail.card < 512 * D_tail`**,
   `1 ≤ D_tail`, `U_tail.card < 2 * S_tail.card`, `∀ u ∈ S_tail, D_tail ≤ nondeg_{S_tail}(u)`, and
   `(5 / 8 : ℝ) * (W.card : ℝ) ^ (e - c) < (D_tail : ℝ)`, **or**
3. **Strict Operadic Blockade Growth (`s + 1 ≤ s'`)**:
   `B_blk` flattens into an `(s' + 1)`-block complete blockade `B_ext : Fin (s' + 1) → Finset V`
   (`s + 1 ≤ s'`) inside `W` satisfying
   `(5 / 2 : ℝ) * (W.card : ℝ) ^ (e - c) < ((B_ext (Fin.last s')).card : ℝ)` and
   `s' + subCliqueNum G (B_ext (Fin.last s')) ≤ subCliqueNum G W`. -/
theorem transitionTail_trueConstCoDensity_or_extendBlockade
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {s : ℕ} {c e : ℝ}
    {B_blk : Fin (s + 1) → Finset V}
    (hW_pos : 1 ≤ W.card)
    (hc_pos : 0 < c)
    (he_half : 1 / 2 ≤ e)
    (he_3c : 3 * c ≤ e)
    (hB_props : ∀ j : Fin (s + 1), B_blk j ⊆ W ∧ (B_blk j).Nonempty)
    (hB_blk : IsCompleteBlockade G B_blk)
    (he_card : (5 / 2 : ℝ) * (W.card : ℝ) ^ e < ((B_blk (Fin.last s)).card : ℝ)) :
    (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
    (∃ (D_tail : ℕ) (P_tail S_tail : Finset V),
      let U_tail := B_blk (Fin.last s)
      1 ≤ D_tail ∧
      U_tail.card < 512 * D_tail ∧
      P_tail ⊆ U_tail ∧ U_tail.card ≤ 2 * P_tail.card ∧
      IsCoDegenerate G D_tail P_tail ∧
      S_tail ⊆ U_tail ∧ U_tail.card < 2 * S_tail.card ∧
      (∀ u ∈ S_tail, D_tail ≤ (S_tail.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ∧
      (5 / 8 : ℝ) * (W.card : ℝ) ^ (e - c) < (D_tail : ℝ)) ∨
    (∃ (s' : ℕ) (B_ext : Fin (s' + 1) → Finset V),
      s + 1 ≤ s' ∧
      (∀ i : Fin (s' + 1), B_ext i ⊆ W ∧ (B_ext i).Nonempty) ∧
      IsCompleteBlockade G B_ext ∧
      (∑ i : Fin (s' + 1), subCliqueNum G (B_ext i)) ≤ subCliqueNum G W ∧
      s' + subCliqueNum G (B_ext (Fin.last s')) ≤ subCliqueNum G W ∧
      (5 / 2 : ℝ) * (W.card : ℝ) ^ (e - c) < ((B_ext (Fin.last s')).card : ℝ)) := by
  let U_tail := B_blk (Fin.last s)
  have hUt_W : U_tail ⊆ W := (hB_props (Fin.last s)).1
  have hUt_ne : U_tail.Nonempty := (hB_props (Fin.last s)).2
  have hUt_pos : 1 ≤ U_tail.card := Finset.card_pos.mpr hUt_ne
  have hW_pos_r : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW_pos
  have hW_ge1_r : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_pos
  rcases exists_median_coDegeneracy_dualCore G U_tail with
    ⟨_, _, _, _, hUt_2cl⟩ |
    ⟨D_tail, P_tail, S_tail, hDt_pos, hPt_Ut, hUt_2Pt, hPt_codeg, hUt_cl, hEnon_Pt,
      hSt_Ut, hUt_2St, hSt_min⟩
  · left
    have hWc_le_We : (W.card : ℝ) ^ c ≤ (W.card : ℝ) ^ e :=
      Real.rpow_le_rpow_of_exponent_le hW_ge1_r (by linarith)
    have hWe_pos : 0 < (W.card : ℝ) ^ e := Real.rpow_pos_of_pos hW_pos_r e
    have hUt_2cl_r : (U_tail.card : ℝ) ≤ 2 * (subCliqueNum G U_tail : ℝ) := by
      exact_mod_cast hUt_2cl
    have hcl_mono : (subCliqueNum G U_tail : ℝ) ≤ (subCliqueNum G W : ℝ) := by
      exact_mod_cast subCliqueNum_mono hUt_W
    linarith
  · by_cases hclq : (2 * ((D_tail + 1 : ℕ) : ℝ)) * (W.card : ℝ) ^ c ≤ (U_tail.card : ℝ)
    · left
      have hUt_cl_r : (U_tail.card : ℝ) ≤
          (2 * ((D_tail + 1 : ℕ) : ℝ)) * (subCliqueNum G U_tail : ℝ) := by
        exact_mod_cast hUt_cl
      have hpos : (0 : ℝ) < 2 * ((D_tail + 1 : ℕ) : ℝ) := by positivity
      have h1 : (2 * ((D_tail + 1 : ℕ) : ℝ)) * (W.card : ℝ) ^ c ≤
          (2 * ((D_tail + 1 : ℕ) : ℝ)) * (subCliqueNum G U_tail : ℝ) :=
        hclq.trans hUt_cl_r
      exact (le_of_mul_le_mul_left h1 hpos).trans
        (by exact_mod_cast subCliqueNum_mono hUt_W)
    · have hUt_lt : (U_tail.card : ℝ) < 4 * (D_tail : ℝ) * (W.card : ℝ) ^ c := by
        have hlt := not_le.mp hclq
        have h2_le_4 : 2 * ((D_tail + 1 : ℕ) : ℝ) ≤ 4 * (D_tail : ℝ) := by
          have : 2 * (D_tail + 1) ≤ 4 * D_tail := by omega
          exact_mod_cast this
        exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right h2_le_4 (by positivity))
      have h58_Dt : (5 / 8 : ℝ) * (W.card : ℝ) ^ (e - c) < (D_tail : ℝ) := by
        have hsplit : (W.card : ℝ) ^ e = (W.card : ℝ) ^ (e - c) * (W.card : ℝ) ^ c := by
          rw [← Real.rpow_add hW_pos_r]; ring_nf
        have hWc_pos : 0 < (W.card : ℝ) ^ c := Real.rpow_pos_of_pos hW_pos_r c
        have hmul : (5 / 8 : ℝ) * (W.card : ℝ) ^ (e - c) * (4 * (W.card : ℝ) ^ c) <
            (D_tail : ℝ) * (4 * (W.card : ℝ) ^ c) := by
          calc (5 / 8 : ℝ) * (W.card : ℝ) ^ (e - c) * (4 * (W.card : ℝ) ^ c)
              = (5 / 2 : ℝ) * ((W.card : ℝ) ^ (e - c) * (W.card : ℝ) ^ c) := by ring
            _ = (5 / 2 : ℝ) * (W.card : ℝ) ^ e := by rw [← hsplit]
            _ < (U_tail.card : ℝ) := he_card
            _ < 4 * (D_tail : ℝ) * (W.card : ℝ) ^ c := hUt_lt
            _ = (D_tail : ℝ) * (4 * (W.card : ℝ) ^ c) := by ring
        exact lt_of_mul_lt_mul_right hmul (by positivity)
      by_cases hconst : U_tail.card < 512 * D_tail
      · right; left
        exact ⟨D_tail, P_tail, S_tail, hDt_pos, hconst, hPt_Ut, hUt_2Pt, hPt_codeg,
          hSt_Ut, hUt_2St, hSt_min, h58_Dt⟩
      · have h512_Dt : 512 * D_tail ≤ U_tail.card := Nat.le_of_not_lt hconst
        obtain ⟨P_good_t, hPgt_Pt, _, hUt_lt_4Pgt, _, hPgt_4Dt⟩ :=
          exists_fourDstar_boundedCoDeg_quarterCore G hUt_pos hDt_pos hPt_Ut hUt_2Pt hEnon_Pt
        have hUt_le_W_r : (U_tail.card : ℝ) ≤ (W.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hUt_W
        have hUtc_le_4Dt : (U_tail.card : ℝ) ^ (2 * c) ≤ 4 * (D_tail : ℝ) := by
          have h1 : (U_tail.card : ℝ) ^ (2 * c) ≤ (W.card : ℝ) ^ (2 * c) :=
            Real.rpow_le_rpow (by positivity) hUt_le_W_r (by linarith)
          have h2 : (W.card : ℝ) ^ (2 * c) ≤ (W.card : ℝ) ^ (e - c) :=
            Real.rpow_le_rpow_of_exponent_le hW_ge1_r (by linarith)
          have hpos_ec : 0 < (W.card : ℝ) ^ (e - c) := Real.rpow_pos_of_pos hW_pos_r (e - c)
          linarith
        rcases coGood_iterated_completeBlockade_to_constCoDensity G hDt_pos h512_Dt
            (hPgt_Pt.trans hPt_Ut) hUt_lt_4Pgt hPgt_4Dt hUtc_le_4Dt with
          hclq_sub |
          ⟨s_sub, B_sub, hs_sub_pos, hBsub_props, hBsub_blk, _, _, h10_Dt, _⟩
        · left
          have hWhalf_le_Ut : (W.card : ℝ) ^ (1 / 2 : ℝ) ≤ (U_tail.card : ℝ) := by
            have h1 : (W.card : ℝ) ^ (1 / 2 : ℝ) ≤ (W.card : ℝ) ^ e :=
              Real.rpow_le_rpow_of_exponent_le hW_ge1_r he_half
            have hpos_e : 0 < (W.card : ℝ) ^ e := Real.rpow_pos_of_pos hW_pos_r e
            linarith
          have hWc_le_Ut2c : (W.card : ℝ) ^ c ≤ (U_tail.card : ℝ) ^ (2 * c) := by
            have heq : (W.card : ℝ) ^ c = ((W.card : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * c) := by
              rw [← Real.rpow_mul (by positivity)]; ring_nf
            rw [heq]
            exact Real.rpow_le_rpow (by positivity) hWhalf_le_Ut (by linarith)
          exact (hWc_le_Ut2c.trans hclq_sub).trans
            (by exact_mod_cast subCliqueNum_mono hUt_W)
        · right; right
          have hX_props : ∀ t : Fin (s_sub + 1), B_sub t ⊆ U_tail ∧ (B_sub t).Nonempty :=
            fun t => ⟨((hBsub_props t).1).trans (hPgt_Pt.trans hPt_Ut), (hBsub_props t).2⟩
          obtain ⟨B_raw, hBraw_props, _, hBraw_right, hBraw_blk, hsum_raw, _⟩ :=
            completeBlockade_extend_last G hB_props hB_blk hX_props hBsub_blk
          let s' := s + s_sub
          let e_fin : Fin (s' + 1) ≃ Fin (s + (s_sub + 1)) :=
            finCongr (by dsimp only [s']; omega)
          let B_ext : Fin (s' + 1) → Finset V := fun i => B_raw (e_fin i)
          have hBext_props : ∀ i : Fin (s' + 1), B_ext i ⊆ W ∧ (B_ext i).Nonempty :=
            fun i => hBraw_props (e_fin i)
          have hBext_blk : IsCompleteBlockade G B_ext :=
            fun i₁ i₂ hne => hBraw_blk (e_fin i₁) (e_fin i₂) (e_fin.injective.ne hne)
          have hBext_sum : (∑ i : Fin (s' + 1), subCliqueNum G (B_ext i)) ≤ subCliqueNum G W :=
            subCliqueNum_sum_le_of_isCompleteBlockade G (fun i => (hBext_props i).1) hBext_blk
          have hlast_eq : B_ext (Fin.last s') = B_sub (Fin.last s_sub) := by
            dsimp only [B_ext]
            have hidx : e_fin (Fin.last s') = ⟨s + s_sub, by omega⟩ := by
              ext; simp [e_fin, s']
            rw [hidx]
            exact hBraw_right (Fin.last s_sub)
          have hs'_cl : s' + subCliqueNum G (B_ext (Fin.last s')) ≤ subCliqueNum G W := by
            have hsplit_sum :
                (∑ i : Fin (s' + 1), subCliqueNum G (B_ext i)) =
                  (∑ j : Fin s', subCliqueNum G (B_ext j.castSucc)) +
                  subCliqueNum G (B_ext (Fin.last s')) := Fin.sum_univ_castSucc _
            have hge_s' : s' ≤ ∑ j : Fin s', subCliqueNum G (B_ext j.castSucc) := by
              calc s' = ∑ _j : Fin s', 1 := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
                _ ≤ ∑ j : Fin s', subCliqueNum G (B_ext j.castSucc) :=
                    Finset.sum_le_sum (fun j _ => one_le_subCliqueNum (hBext_props j.castSucc).2)
            omega
          have h52_next :
              (5 / 2 : ℝ) * (W.card : ℝ) ^ (e - c) < ((B_ext (Fin.last s')).card : ℝ) := by
            rw [hlast_eq]
            have h10_r : 10 * (D_tail : ℝ) < ((B_sub (Fin.last s_sub)).card : ℝ) := by
              exact_mod_cast h10_Dt
            have hpos_ec : 0 < (W.card : ℝ) ^ (e - c) := Real.rpow_pos_of_pos hW_pos_r (e - c)
            linarith
          exact ⟨s', B_ext, by dsimp only [s']; omega, hBext_props, hBext_blk, hBext_sum,
            hs'_cl, h52_next⟩

/-- **`r`-Stage Transition-Tail Cascade into True `512`-Constant Co-Density vs. `+ r` Block Growth**:
Iterating `transitionTail_trueConstCoDensity_or_extendBlockade` for `r` stages from an `(s + 1)`-block
complete blockade `B_blk` (`(5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) < ((B_blk (Fin.last s)).card : ℝ)`,
`1 ≤ W.card`, `0 < c`, `((r + 1 : ℕ) : ℝ) * c ≤ 1 / 2`, `((r + 3 : ℕ) : ℝ) * c ≤ 1`) proves that
**either**:
1. **Polynomial Clique Closure**: `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`,
2. **True `512`-Constant Co-Density Reached at Some Stage `j < r`**:
   `B_blk` flattens into an `(s' + 1)`-block complete blockade `B_ext` (`s ≤ s'`) whose tail
   `U_tail = B_ext (Fin.last s')` admits a median dual core `(D_tail, P_tail, S_tail)` satisfying
   **`U_tail.card < 512 * D_tail`** and `(5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - ((r + 1 : ℕ) : ℝ) * c) < (D_tail : ℝ)`, **or**
3. **`r`-Stage Strict Complete-Blockade Growth (`s + r ≤ s'`)**:
   `B_blk` flattens into an `(s' + 1)`-block complete blockade `B_ext` with **`s + r ≤ s'`**,
   `s' + subCliqueNum G (B_ext (Fin.last s')) ≤ subCliqueNum G W`, and
   `(5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - ((r + 1 : ℕ) : ℝ) * c) < ((B_ext (Fin.last s')).card : ℝ)`. -/
theorem iterated_transitionTail_cascade_to_trueConstCoDensity
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {s : ℕ} {c : ℝ}
    (r : ℕ)
    {B_blk : Fin (s + 1) → Finset V}
    (hW_pos : 1 ≤ W.card)
    (hc_pos : 0 < c)
    (hr_half : ((r + 1 : ℕ) : ℝ) * c ≤ 1 / 2)
    (hr_3c : ((r + 3 : ℕ) : ℝ) * c ≤ 1)
    (hB_props : ∀ j : Fin (s + 1), B_blk j ⊆ W ∧ (B_blk j).Nonempty)
    (hB_blk : IsCompleteBlockade G B_blk)
    (h_init : (5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) < ((B_blk (Fin.last s)).card : ℝ)) :
    (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
    (∃ (s' : ℕ) (B_ext : Fin (s' + 1) → Finset V) (D_tail : ℕ) (P_tail S_tail : Finset V),
      s ≤ s' ∧
      (∀ i : Fin (s' + 1), B_ext i ⊆ W ∧ (B_ext i).Nonempty) ∧
      IsCompleteBlockade G B_ext ∧
      (∑ i : Fin (s' + 1), subCliqueNum G (B_ext i)) ≤ subCliqueNum G W ∧
      let U_tail := B_ext (Fin.last s')
      1 ≤ D_tail ∧
      U_tail.card < 512 * D_tail ∧
      P_tail ⊆ U_tail ∧ U_tail.card ≤ 2 * P_tail.card ∧
      IsCoDegenerate G D_tail P_tail ∧
      S_tail ⊆ U_tail ∧ U_tail.card < 2 * S_tail.card ∧
      (∀ u ∈ S_tail, D_tail ≤ (S_tail.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ∧
      (5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - ((r + 1 : ℕ) : ℝ) * c) < (D_tail : ℝ)) ∨
    (∃ (s' : ℕ) (B_ext : Fin (s' + 1) → Finset V),
      s + r ≤ s' ∧
      (∀ i : Fin (s' + 1), B_ext i ⊆ W ∧ (B_ext i).Nonempty) ∧
      IsCompleteBlockade G B_ext ∧
      (∑ i : Fin (s' + 1), subCliqueNum G (B_ext i)) ≤ subCliqueNum G W ∧
      s' + subCliqueNum G (B_ext (Fin.last s')) ≤ subCliqueNum G W ∧
      (5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - ((r + 1 : ℕ) : ℝ) * c) <
        ((B_ext (Fin.last s')).card : ℝ)) := by
  have hW_ge1_r : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_pos
  induction r with
  | zero =>
    right; right
    have hsum : (∑ i : Fin (s + 1), subCliqueNum G (B_blk i)) ≤ subCliqueNum G W :=
      subCliqueNum_sum_le_of_isCompleteBlockade G (fun i => (hB_props i).1) hB_blk
    have hs_cl : s + subCliqueNum G (B_blk (Fin.last s)) ≤ subCliqueNum G W := by
      have hsplit_sum :
          (∑ i : Fin (s + 1), subCliqueNum G (B_blk i)) =
            (∑ j : Fin s, subCliqueNum G (B_blk j.castSucc)) +
            subCliqueNum G (B_blk (Fin.last s)) := Fin.sum_univ_castSucc _
      have hge_s : s ≤ ∑ j : Fin s, subCliqueNum G (B_blk j.castSucc) := by
        calc s = ∑ _j : Fin s, 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          _ ≤ ∑ j : Fin s, subCliqueNum G (B_blk j.castSucc) :=
              Finset.sum_le_sum (fun j _ => one_le_subCliqueNum (hB_props j.castSucc).2)
      omega
    refine ⟨s, B_blk, by omega, hB_props, hB_blk, hsum, hs_cl, ?_⟩
    simpa using h_init
  | succ r ih =>
    have hr_half_prev : ((r + 1 : ℕ) : ℝ) * c ≤ 1 / 2 := by
      push_cast at hr_half ⊢; linarith
    have hr_3c_prev : ((r + 3 : ℕ) : ℝ) * c ≤ 1 := by
      push_cast at hr_3c ⊢; linarith
    rcases ih hr_half_prev hr_3c_prev with
      hclq |
      ⟨s', B_ext, D_tail, P_tail, S_tail, hs_le, hBe_props, hBe_blk, hBe_sum,
        hDt_pos, hUt_512, hPt, hUt_2Pt, hPt_cod, hSt, hUt_2St, hSt_min, h58_prev⟩ |
      ⟨s₁, B₁, hs_r, hB₁_props, hB₁_blk, _, _, h52_prev⟩
    · exact Or.inl hclq
    · right; left
      have hpow_le :
          (W.card : ℝ) ^ (1 - ((r + 1 + 1 : ℕ) : ℝ) * c) ≤
            (W.card : ℝ) ^ (1 - ((r + 1 : ℕ) : ℝ) * c) :=
        Real.rpow_le_rpow_of_exponent_le hW_ge1_r (by push_cast; linarith)
      exact ⟨s', B_ext, D_tail, P_tail, S_tail, hs_le, hBe_props, hBe_blk, hBe_sum,
        hDt_pos, hUt_512, hPt, hUt_2Pt, hPt_cod, hSt, hUt_2St, hSt_min,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) h58_prev⟩
    · let e_cur : ℝ := 1 - ((r + 1 : ℕ) : ℝ) * c
      have he_half : 1 / 2 ≤ e_cur := by
        dsimp only [e_cur]; push_cast at hr_half ⊢; linarith
      have he_3c : 3 * c ≤ e_cur := by
        dsimp only [e_cur]; push_cast at hr_3c ⊢; linarith
      rcases transitionTail_trueConstCoDensity_or_extendBlockade G hW_pos hc_pos he_half he_3c
          hB₁_props hB₁_blk h52_prev with
        hclq |
        ⟨D_tail, P_tail, S_tail, hDt_pos, hUt_512, hPt, hUt_2Pt, hPt_cod, hSt, hUt_2St, hSt_min,
          h58_cur⟩ |
        ⟨s₂, B₂, hs₁_lt, hB₂_props, hB₂_blk, hB₂_sum, hs₂_cl, h52_cur⟩
      · exact Or.inl hclq
      · right; left
        have hB₁_sum : (∑ i : Fin (s₁ + 1), subCliqueNum G (B₁ i)) ≤ subCliqueNum G W :=
          subCliqueNum_sum_le_of_isCompleteBlockade G (fun i => (hB₁_props i).1) hB₁_blk
        have hexp_eq : e_cur - c = 1 - ((r + 1 + 1 : ℕ) : ℝ) * c := by
          dsimp only [e_cur]; push_cast; ring
        rw [hexp_eq] at h58_cur
        exact ⟨s₁, B₁, D_tail, P_tail, S_tail, by omega, hB₁_props, hB₁_blk, hB₁_sum,
          hDt_pos, hUt_512, hPt, hUt_2Pt, hPt_cod, hSt, hUt_2St, hSt_min, h58_cur⟩
      · right; right
        have hexp_eq : e_cur - c = 1 - ((r + 1 + 1 : ℕ) : ℝ) * c := by
          dsimp only [e_cur]; push_cast; ring
        rw [hexp_eq] at h52_cur
        exact ⟨s₂, B₂, by omega, hB₂_props, hB₂_blk, hB₂_sum, hs₂_cl, h52_cur⟩

end ClassicalTransitionCascadeSection

/-! ## Part 4: Concrete `Fin 12` (`K_{2, 2, 2, 2, 2, 2}`) Two-Stage Cascade Non-Vacuity Witness -/

private def sixPartite12Graph : SimpleGraph (Fin 12) where
  Adj u v := (u.1 / 2 != v.1 / 2) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableSixPartite12Adj : DecidableRel sixPartite12Graph.Adj :=
  fun u v => by
    change Decidable ((u.1 / 2 != v.1 / 2) = true)
    infer_instance

/-- **Concrete `Fin 12` (`K_{2, 2, 2, 2, 2, 2}`) Operadic Two-Stage Transition-Cascade Witness**:
Certifies a `12`-vertex `InducedFree (cycleGraph 6)` complete `6`-partite graph where a `2`-block
complete blockade `({0, 1}, {2, ..., 11})` extends via a second complete split `({2, 3}, {4, ..., 11})`
into a `3`-block complete blockade `B_ext : Fin 3 → Finset (Fin 12)` whose `8`-vertex tail
`B_ext (Fin.last 2) = {4, ..., 11}` (`1`-co-regular, `< 512 * 1`) attains
`2 + subCliqueNum G (B_ext (Fin.last 2)) = subCliqueNum G univ = 6`. -/
theorem transitionCascade12_operadic_witness :
    ∃ (G : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj)
      (B_blk : Fin 2 → Finset (Fin 12)) (B_ext : Fin 3 → Finset (Fin 12)),
      InducedFree (cycleGraph 6) G ∧
      IsCompleteBlockade G B_blk ∧
      IsCompleteBlockade G B_ext ∧
      (B_ext (Fin.last 2)).card = 8 ∧
      (∀ u ∈ B_ext (Fin.last 2),
        ((B_ext (Fin.last 2)).filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card = 1) ∧
      2 + subCliqueNum G (B_ext (Fin.last 2)) ≤ subCliqueNum G Finset.univ ∧
      subCliqueNum G Finset.univ = 6 := by
  let B_blk : Fin 2 → Finset (Fin 12) :=
    ![Finset.univ.filter (fun u : Fin 12 => u.1 < 2),
      Finset.univ.filter (fun u : Fin 12 => 2 ≤ u.1)]
  let X : Fin 2 → Finset (Fin 12) :=
    ![Finset.univ.filter (fun u : Fin 12 => 2 ≤ u.1 ∧ u.1 < 4),
      Finset.univ.filter (fun u : Fin 12 => 4 ≤ u.1)]
  have hnonadj_trans : ∀ a b c : Fin 12,
      ¬ sixPartite12Graph.Adj a b → ¬ sixPartite12Graph.Adj b c → ¬ sixPartite12Graph.Adj a c := by
    decide
  have hfree : InducedFree (cycleGraph 6) sixPartite12Graph := by
    refine ⟨fun emb => ?_⟩
    have hadj05 : (cycleGraph 6).Adj 0 5 := by decide
    have hnot03 : ¬ sixPartite12Graph.Adj (emb 0) (emb 3) :=
      fun h => (by decide : ¬ (cycleGraph 6).Adj 0 3) (emb.map_rel_iff.mp h)
    have hnot35 : ¬ sixPartite12Graph.Adj (emb 3) (emb 5) :=
      fun h => (by decide : ¬ (cycleGraph 6).Adj 3 5) (emb.map_rel_iff.mp h)
    exact hnonadj_trans (emb 0) (emb 3) (emb 5) hnot03 hnot35 (emb.map_rel_iff.mpr hadj05)
  have hB_props : ∀ j : Fin 2, B_blk j ⊆ Finset.univ ∧ (B_blk j).Nonempty := by
    intro j; fin_cases j <;> exact ⟨Finset.subset_univ _, by decide⟩
  have hB_blk : IsCompleteBlockade sixPartite12Graph B_blk := by
    intro i j hij
    refine ⟨?_, ?_⟩
    · revert i j hij; decide
    · intro u hu v hv; revert i j u v hij hu hv; decide
  have hX_props : ∀ t : Fin 2, X t ⊆ B_blk (Fin.last 1) ∧ (X t).Nonempty := by
    intro t; fin_cases t <;> decide
  have hX_blk : IsCompleteBlockade sixPartite12Graph X := by
    intro i j hij
    refine ⟨?_, ?_⟩
    · revert i j hij; decide
    · intro u hu v hv; revert i j u v hij hu hv; decide
  obtain ⟨B_ext, hBext_props, _, hright, hBext_blk, hsum_le, _⟩ :=
    completeBlockade_extend_last sixPartite12Graph (s := 1) (r := 2)
      hB_props hB_blk hX_props hX_blk
  have hlast_eq : B_ext (Fin.last 2) = X 1 := hright 1
  have hcard8 : (B_ext (Fin.last 2)).card = 8 := by rw [hlast_eq]; decide
  have hcodeg1 : ∀ u ∈ B_ext (Fin.last 2),
      ((B_ext (Fin.last 2)).filter (fun w => u ≠ w ∧ ¬ sixPartite12Graph.Adj u w)).card = 1 := by
    rw [hlast_eq]; decide
  have h2_add : 2 + subCliqueNum sixPartite12Graph (B_ext (Fin.last 2)) ≤
      subCliqueNum sixPartite12Graph Finset.univ := by
    have hsplit : (∑ i : Fin 3, subCliqueNum sixPartite12Graph (B_ext i)) =
        subCliqueNum sixPartite12Graph (B_ext 0) +
        subCliqueNum sixPartite12Graph (B_ext 1) +
        subCliqueNum sixPartite12Graph (B_ext (Fin.last 2)) := by
      rw [Fin.sum_univ_three]; rfl
    have h0 : 1 ≤ subCliqueNum sixPartite12Graph (B_ext 0) :=
      one_le_subCliqueNum (hBext_props 0).2
    have h1 : 1 ≤ subCliqueNum sixPartite12Graph (B_ext 1) :=
      one_le_subCliqueNum (hBext_props 1).2
    rw [hsplit] at hsum_le
    omega
  have hcl_eq6 : subCliqueNum sixPartite12Graph Finset.univ = 6 := by
    apply le_antisymm
    · obtain ⟨C, _, hC_cl, hC_eq⟩ :=
        exists_isClique_card_eq_subCliqueNum sixPartite12Graph Finset.univ
      rw [← hC_eq]
      let part6 : Fin 12 → Fin 6 := fun u => ⟨u.1 / 2, by omega⟩
      have hinj : Set.InjOn part6 (C : Set (Fin 12)) := by
        intro x hx y hy hpart
        have hdiv : x.1 / 2 = y.1 / 2 := congrArg Fin.val hpart
        by_contra hne
        have hsame : ∀ a b : Fin 12, a.1 / 2 = b.1 / 2 →
            ¬ sixPartite12Graph.Adj a b := by decide
        exact hsame x y hdiv (hC_cl hx hy hne)
      calc C.card = (C.image part6).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 6 := by simp
    · let C6 : Finset (Fin 12) := {0, 2, 4, 6, 8, 10}
      have hC6_cl : sixPartite12Graph.IsClique (C6 : Set (Fin 12)) := by
        intro x hx y hy hne
        have hx' : x ∈ C6 := hx; have hy' : y ∈ C6 := hy
        revert x y hx' hy' hne; decide
      have hle := card_le_subCliqueNum_of_subset (Finset.subset_univ C6) hC6_cl
      have hc6 : C6.card = 6 := by decide
      omega
  exact ⟨sixPartite12Graph, instDecidableSixPartite12Adj, B_blk, B_ext,
    hfree, hB_blk, hBext_blk, hcard8, hcodeg1, h2_add, hcl_eq6⟩

end TruthMines.ErdosHajnal
