/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6SublinearModAndConstDensityLock

/-!
# Co-Sparse Dual `Gᶜ`-BFS & `G`-Clique Domination (`512 D_\star \le |W|`), Primal Radius-`3` BFS Shell Lock (`t \in \{2, 3\}`), and `512`-Threshold Automatic Active-Node Log-Free Supersaturation for Single-Forbidden `C_6`

This module advances the two-regime median co-degeneracy architecture of
`C6SublinearModAndConstDensityLock.lean` across both the sublinear non-edge-density regime and the
constant-density regime:

1. **Co-Sparse Dual `Gᶜ`-BFS, `G`-Clique Co-Radius-`2` Domination, and Co-Radius-`3` Shell Lock
   (`512 * D_star ≤ W.card`)**
   (`isAnticompletePair_compl_iff`,
   `orderedEdges_compl_le_of_sublinear_coDegeneracy`,
   `coSparse_completePair_or_dualBfs_cliqueDomination`,
   `coSparse_dualBfs_completePair_or_clique_or_coRadiusThree`):
   * Lowers the sublinear co-degeneracy boundary by `128×` from `65536 * D_star ≤ W.card` to
     **`512 * D_star ≤ W.card`**: on `P_star ⊆ W` (`W.card ≤ 2 * P_star.card`,
     `E_non(P_star) ≤ 2 * D_star * P_star.card`), proves `128 * E_{Gᶜ}(P_star) ≤ P_star.card ^ 2`.
   * Applies bounded-degree pruning, component coalescence, two-layer BFS concentration, and
     radius-`2` `2`-packing domination in the **complement graph `Gᶜ`** to prove that **either**
     `G[W]` already contains an exact `(1 / 32)`-linear **complete pure pair** `IsCompletePair G A B`
     (eliminating all co-disconnected / co-cluster graphs and non-concentrated co-BFS shells), **or**
     a min-`G`-degree `> (31 / 32)` core `U_co ⊆ P_star` (`W.card < 4 * U_co.card`) possesses a
     single giant `Gᶜ`-component `C_co` (`7 * U_co.card < 8 * C_co.card`), two-layer `Gᶜ`-BFS shell
     concentration (`t ≥ 2`) from every `r₀ ∈ C_co`, and a **`G`-clique** `P_clq ⊆ C_co`
     (`1 ≤ P_clq.card ≤ subCliqueNum G W`) with pairwise-disjoint `Gᶜ`-`1`-balls and heavy root
     `r_star ∈ P_clq` satisfying `C_co.card ≤ subCliqueNum G W * |B_2^{Gᶜ}({r_star})|`.
   * Testing the exact `G`-complete cut `(B_2^{Gᶜ}({r_star}), U_co \ B_3^{Gᶜ}({r_star}))` at any
     scale `8 ≤ k_b` forces either a `(1 / (4 * k_b))`-linear complete pure pair in `W`, a clique
     bound `7 * k_b < 8 * subCliqueNum G W`, or **co-radius-`3` concentration**
     `(k_b - 1) * U_co.card < k_b * |B_3^{Gᶜ}({r_star})|` locking the active co-shell to
     `t = 2 ∨ t = 3` (ruling out all deep co-BFS shells `t ≥ 4`).
2. **Primal Radius-`3` BFS Shell Lock (`t = 2 ∨ t = 3`) vs. Outer `(15 / 16)`-Drop vs. Cross-`2`-Ball
   Rebuilt `(⌊α / 2⌋ + 1)`-Packing on Giant Components**
   (`subIndepNum_add_le_of_isAnticompletePair`,
   `bfs_giant_radiusThreeLock_or_outerDrop_or_crossTwoBall_packing`):
   * Combines `IsAnticompletePair G (B_2({u})) (U' \ B_3({u}))` across all `u ∈ P_dom` with
     `α`-superadditivity and `halfCovering_indepDrop_or_crossSlice_indepPacking` on `C_star`
     (`7 * W.card < 64 * C_star.card`) to eliminate deep BFS layers `t ≥ 4`: either an outer
     complement `U' \ B_3({u})` gives a `(1 / 64)`-linear `(15 / 16)`-drop (closing active `W`), or
     some `u₀ ∈ P_dom` locks `> 7 / 8` of `U'` inside `B_3({u₀})` forcing **`t = 2 ∨ t = 3`**, or a
     `> (7 / 128)`-linear `(1 / 2)`-drop `U'' ⊆ C_star` closes active `W`, or `C_star` rebuilds a
     cross-`2`-ball `(⌊α(W) / 2⌋ + 1)`-independent packing where every block has `≤ (α(W) - 1) / 16`
     vertices in any `2`-ball slice.
3. **`512`-Threshold Automatic Active-Node Log-Free Supersaturation (`W.card < 512 * D_star`) and
   Sperner `d₀ = 2` Complete-Pair / Bounded-`α ≤ 31` Clique Dichotomy**
   (`activeNode_constDensity512_auto_thresholds`,
   `constDensity512_auto_supersaturated_dichotomy_of_inducedFree_cycleGraph_six`,
   `constDensity512_completePair_or_drop_of_inducedFree_cycleGraph_six`,
   `hasErdosHajnalProperty_cycleGraph_six_of_coSparseBfs_and_radiusThree_closure`,
   `coRing16_dualBfs_satisfiability_witness`):
   * Proves `2 * a < D_star` and `4 * a ^ 2 * S_star.card < D_star ^ 2` **automatically** on every
     active node `(M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c` in `W.card < 512 * D_star`
     (`1048576 ≤ M₁`, `2 * c ≤ E`), eliminating all unverified side thresholds while reducing `65536^3`
     to `512^3` (`2,097,152×` sharper) in `L_512 := Nat.log 2 (8 * 512 ^ 3 * a ^ 3) + 3`.
   * Establishes the `d₀ = 2, r = 2` Sperner complete-pair dichotomy (`W.card ≤ (ω + 1) ^ 31` vs.
     `(1 / 2)`-drop `A_star` vs. `Δ × Δ` complete pair `(X₀, X₁)` vs. `α - 2` drop `B_ge`), integrates
     all reductions into the master `512`-boundary closure theorem for `HasErdosHajnalProperty (cycleGraph 6)`,
     and certifies dual co-BFS `6 × 6` complete-pair extraction on `(C_8[K_2])ᶜ` (`Fin 16`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal
/-! ## Part 1: Co-Sparse Dual `Gᶜ`-BFS, `G`-Clique Domination, and Co-Radius-`3` Lock (`512 D_star ≤ |W|`) -/

/-- Dual complementation identity for anticomplete pairs:
an anticomplete pair in `Gᶜ` is an exact complete pair in `G`. -/
theorem isAnticompletePair_compl_iff {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    IsAnticompletePair Gᶜ A B ↔ IsCompletePair G A B := by
  have h := isCompletePair_compl_iff Gᶜ A B
  rw [compl_compl] at h
  exact h.symm

/-- **Sublinear Co-Degeneracy Forces `1 / 128` Complement Edge Sparsity (`512 * D_star ≤ W.card`)**:
Whenever a half-core `P_star ⊆ W` (`W.card ≤ 2 * P_star.card`) satisfies
`E_non(P_star) ≤ 2 * D_star * P_star.card` and `512 * D_star ≤ W.card`, the complement graph `Gᶜ`
has ordered edge density at most `1 / 128` on `P_star`:
`128 * E_{Gᶜ}(P_star) ≤ P_star.card ^ 2`. -/
theorem orderedEdges_compl_le_of_sublinear_coDegeneracy
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W P_star : Finset V} {D_star : ℕ}
    (hP_half : W.card ≤ 2 * P_star.card)
    (hEnon_P : (∑ u ∈ P_star, (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ≤
      2 * D_star * P_star.card)
    (h512 : 512 * D_star ≤ W.card) :
    128 * (∑ u ∈ P_star, (P_star.filter (fun w => Gᶜ.Adj u w)).card) ≤ P_star.card ^ 2 := by
  have h256 : 256 * D_star ≤ P_star.card := by omega
  have heq_sum :
      (∑ u ∈ P_star, (P_star.filter (fun w => Gᶜ.Adj u w)).card) =
        ∑ u ∈ P_star, (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    congr 1
  rw [heq_sum]
  calc
    128 * (∑ u ∈ P_star, (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)
        ≤ 128 * (2 * D_star * P_star.card) := Nat.mul_le_mul_left 128 hEnon_P
    _ = (256 * D_star) * P_star.card := by ring
    _ ≤ P_star.card * P_star.card := Nat.mul_le_mul_right P_star.card h256
    _ = P_star.card ^ 2 := (sq P_star.card).symm

/-- **Co-Sparse Dual `Gᶜ`-BFS & `G`-Clique Co-Radius-`2` Domination Theorem (`512 * D_star ≤ W.card`)**:
For *any* graph `G`, subset `W` (`64 ≤ W.card`), and co-degenerate half-core `P_star ⊆ W`
(`W.card ≤ 2 * P_star.card`, `E_non(P_star) ≤ 2 * D_star * P_star.card`) in the sublinear
non-edge-density regime `512 * D_star ≤ W.card`, **either**:
1. **Direct `(1 / 32)`-Linear Complete Pure Pair in `P_star ⊆ W`**:
   `∃ A B : Finset V, A ⊆ P_star ∧ B ⊆ P_star ∧ W.card ≤ 32 * A.card ∧ W.card ≤ 32 * B.card ∧ IsCompletePair G A B`
   (unconditionally eliminating all co-disconnected / co-cluster structures and non-concentrated
   co-BFS shells!), **or**
2. **Co-Sparse Giant `Gᶜ`-Component + Two-Layer Co-BFS (`t ≥ 2`) + `G`-Clique Co-Radius-`2` Domination**:
   there exist `U_co C_co P_clq : Finset V` and `r_star : V` such that:
   * `C_co ⊆ U_co ⊆ P_star`, `W.card < 4 * U_co.card`, `7 * U_co.card < 8 * C_co.card`,
   * every vertex `u ∈ U_co` has `G`-non-degree `< U_co.card / 32` in `U_co`,
   * `IsCompletePair G C_co (U_co \ C_co)`,
   * from every `r₀ ∈ C_co`, `> 3 / 4` of `U_co` concentrates into two consecutive `Gᶜ`-BFS layers
     `L_t^{Gᶜ}(r₀) ∪ L_{t+1}^{Gᶜ}(r₀)` at co-depth `2 ≤ t`, and
   * `P_clq ⊆ C_co` is a **`G`-clique** (`1 ≤ P_clq.card ≤ subCliqueNum G W`) with pairwise-disjoint
     `Gᶜ`-`1`-balls in `U_co`, `Gᶜ`-`2`-ball cover of `C_co`, and heavy root `r_star ∈ P_clq`
     satisfying `C_co.card ≤ subCliqueNum G W * (iteratedBall Gᶜ U_co {r_star} 2).card`. -/
theorem coSparse_completePair_or_dualBfs_cliqueDomination
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W P_star : Finset V} {D_star : ℕ}
    (hW64 : 64 ≤ W.card) (hPW : P_star ⊆ W) (hP_half : W.card ≤ 2 * P_star.card)
    (hEnon_P : (∑ u ∈ P_star, (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ≤
      2 * D_star * P_star.card)
    (h512 : 512 * D_star ≤ W.card) :
    (∃ A B : Finset V, A ⊆ P_star ∧ B ⊆ P_star ∧
      W.card ≤ 32 * A.card ∧ W.card ≤ 32 * B.card ∧ IsCompletePair G A B) ∨
    (∃ (U_co C_co P_clq : Finset V) (r_star : V),
      C_co ⊆ U_co ∧ U_co ⊆ P_star ∧
      W.card < 4 * U_co.card ∧ 7 * U_co.card < 8 * C_co.card ∧
      (∀ u ∈ U_co, 32 * (U_co.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card < U_co.card) ∧
      IsCompletePair G C_co (U_co \ C_co) ∧
      (∀ r₀ ∈ C_co, ∃ t : ℕ, 2 ≤ t ∧ t ≤ U_co.card ∧
        8 * (iteratedBall Gᶜ U_co {r₀} (t - 1)).card < U_co.card ∧
        8 * (U_co \ iteratedBall Gᶜ U_co {r₀} (t + 1)).card < U_co.card ∧
        3 * U_co.card <
          4 * (iteratedBall Gᶜ U_co {r₀} (t + 1) \ iteratedBall Gᶜ U_co {r₀} (t - 1)).card) ∧
      P_clq ⊆ C_co ∧ r_star ∈ P_clq ∧
      1 ≤ P_clq.card ∧ P_clq.card ≤ subCliqueNum G W ∧
      G.IsClique (P_clq : Set V) ∧
      ((P_clq : Set V).PairwiseDisjoint (fun u => iteratedBall Gᶜ U_co {u} 1)) ∧
      C_co ⊆ P_clq.biUnion (fun u => iteratedBall Gᶜ U_co {u} 2) ∧
      C_co.card ≤ subCliqueNum G W * (iteratedBall Gᶜ U_co {r_star} 2).card) := by
  have hP_ne : P_star.Nonempty := Finset.card_pos.mp (by omega)
  have h128_co := orderedEdges_compl_le_of_sublinear_coDegeneracy G hP_half hEnon_P h512
  obtain ⟨U_co, hU_P, hP_lt_2U, hU_deg_co⟩ :=
    exists_boundedDeg_halfCore_of_sparse_orderedEdges Gᶜ hP_ne h128_co
  have hW_lt_4U : W.card < 4 * U_co.card := by omega
  have hU_ge8 : 8 ≤ U_co.card := by omega
  by_cases hex_anti : ∃ A B : Finset V, A ⊆ U_co ∧ B ⊆ U_co ∧
      U_co.card ≤ 8 * A.card ∧ U_co.card ≤ 8 * B.card ∧ IsAnticompletePair Gᶜ A B
  · left
    obtain ⟨A, B, hAU, hBU, hA8, hB8, hanti⟩ := hex_anti
    exact ⟨A, B, hAU.trans hU_P, hBU.trans hU_P, by omega, by omega,
      (isAnticompletePair_compl_iff G A B).mp hanti⟩
  · rcases anticompletePair_or_giantComponent Gᶜ (U := U_co) hU_ge8 with hanti1 |
      ⟨C_co, hC_U, h7_8, hC_anti_co, hC_ball⟩
    · exact (hex_anti hanti1).elim
    · right
      have hU_nondeg : ∀ u ∈ U_co,
          32 * (U_co.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card < U_co.card := by
        intro u hu
        simpa only [compl_adj] using hU_deg_co u hu
      have hC_comp : IsCompletePair G C_co (U_co \ C_co) :=
        (isAnticompletePair_compl_iff G C_co (U_co \ C_co)).mp hC_anti_co
      have htwo_layer : ∀ r₀ ∈ C_co, ∃ t : ℕ, 2 ≤ t ∧ t ≤ U_co.card ∧
          8 * (iteratedBall Gᶜ U_co {r₀} (t - 1)).card < U_co.card ∧
          8 * (U_co \ iteratedBall Gᶜ U_co {r₀} (t + 1)).card < U_co.card ∧
          3 * U_co.card <
            4 * (iteratedBall Gᶜ U_co {r₀} (t + 1) \ iteratedBall Gᶜ U_co {r₀} (t - 1)).card := by
        intro r₀ hr₀C
        have hr₀U : r₀ ∈ U_co := hC_U hr₀C
        have hB1_sub : iteratedBall Gᶜ U_co {r₀} 1 ⊆
            insert r₀ (U_co.filter (fun w => Gᶜ.Adj r₀ w)) := by
          intro y hy
          obtain ⟨hyU, rfl | hadj⟩ := (mem_iteratedBall_one_singleton_iff Gᶜ hr₀U).mp hy
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyU, hadj⟩)
        have hB1_le : (iteratedBall Gᶜ U_co {r₀} 1).card ≤
            1 + (U_co.filter (fun w => Gᶜ.Adj r₀ w)).card :=
          (Finset.card_le_card hB1_sub).trans ((Finset.card_insert_le _ _).trans (by omega))
        have hdeg32 := hU_deg_co r₀ hr₀U
        have h8B1 : 8 * (iteratedBall Gᶜ U_co {r₀} 1).card < U_co.card := by omega
        have h7_ball : 7 * U_co.card < 8 * (iteratedBall Gᶜ U_co {r₀} U_co.card).card := by
          rwa [hC_ball r₀ hr₀C]
        rcases bfs_anticompletePair_or_twoLayer_concentration Gᶜ hU_ge8 hr₀U h8B1 h7_ball with
          hanti2 | ht
        · exact (hex_anti hanti2).elim
        · exact ht
      have hC_ne : C_co.Nonempty := Finset.card_pos.mp (by omega)
      have h_ind_co : subIndepNum Gᶜ U_co ≤ subCliqueNum G W := by
        rw [subIndepNum_compl]
        exact subCliqueNum_mono (hU_P.trans hPW)
      obtain ⟨P_clq, r_star, hP_C, hr_P, hP_ge1, hP_le_cl, hP_ind_co, _,
        hP_disj1, _, hC_cov2, _, hC_le_cl⟩ :=
        exists_radiusTwo_dominating_indepSet_and_heavy_twoBall Gᶜ hC_U hC_ne h_ind_co
      have hP_clq : G.IsClique (P_clq : Set V) := by
        intro x hx y hy hxy
        by_contra hnot
        exact hP_ind_co hx hy hxy ⟨hxy, hnot⟩
      exact ⟨U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_nondeg, hC_comp,
        htwo_layer, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl⟩

/-- **Co-Radius-`3` Lock at Heavy `G`-Clique Root `r_star` (Eliminating Deep Co-BFS Shells `t ≥ 4`)**:
Given a co-sparse core `C_co ⊆ U_co ⊆ W` (`W.card < 4 * U_co.card`, `7 * U_co.card < 8 * C_co.card`,
`1 ≤ U_co.card`), a heavy root `r_star ∈ C_co` satisfying
`C_co.card ≤ subCliqueNum G W * (iteratedBall Gᶜ U_co {r_star} 2).card` and two-layer `Gᶜ`-BFS
concentration at co-depth `t ≥ 2`, and any cut parameter `8 ≤ k_b` (e.g. `k_b = 16` at `K₀ ≥ 64`),
testing the exact `G`-complete cut
`(iteratedBall Gᶜ U_co {r_star} 2, U_co \ iteratedBall Gᶜ U_co {r_star} 3)` proves **at least one**
of:
1. **`(1 / (4 * k_b))`-Linear Complete Pure Pair in `W`**:
   `∃ A B : Finset V, A ⊆ U_co ∧ B ⊆ U_co ∧ W.card ≤ 4 * k_b * A.card ∧ W.card ≤ 4 * k_b * B.card ∧ IsCompletePair G A B`,
2. **Clique Lower Bound from Small Co-`2`-Ball**: `7 * k_b < 8 * subCliqueNum G W`, **or**
3. **Co-Radius-`3` Concentration & Active Co-Shell Lock (`t = 2 ∨ t = 3`)**:
   `(k_b - 1) * U_co.card < k_b * (iteratedBall Gᶜ U_co {r_star} 3).card` **and** every `t ≥ 2`
   with `8 * (iteratedBall Gᶜ U_co {r_star} (t - 1)).card < U_co.card` satisfies `t = 2 ∨ t = 3`. -/
theorem coSparse_dualBfs_completePair_or_clique_or_coRadiusThree
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U_co C_co : Finset V} {r_star : V} {k_b : ℕ}
    (hW_lt_4U : W.card < 4 * U_co.card)
    (h7_8 : 7 * U_co.card < 8 * C_co.card)
    (hC_dom : C_co.card ≤ subCliqueNum G W * (iteratedBall Gᶜ U_co {r_star} 2).card)
    (hkb : 8 ≤ k_b) :
    (∃ A B : Finset V, A ⊆ U_co ∧ B ⊆ U_co ∧
      W.card ≤ 4 * k_b * A.card ∧ W.card ≤ 4 * k_b * B.card ∧ IsCompletePair G A B) ∨
    7 * k_b < 8 * subCliqueNum G W ∨
    ((k_b - 1) * U_co.card < k_b * (iteratedBall Gᶜ U_co {r_star} 3).card ∧
      ∀ t : ℕ, 2 ≤ t → 8 * (iteratedBall Gᶜ U_co {r_star} (t - 1)).card < U_co.card →
        t = 2 ∨ t = 3) := by
  let B₂ := iteratedBall Gᶜ U_co {r_star} 2
  let B₃ := iteratedBall Gᶜ U_co {r_star} 3
  let Y₃ := U_co \ B₃
  have hB₂_U : B₂ ⊆ U_co := iteratedBall_subset Gᶜ U_co {r_star} 2
  have hB₃_U : B₃ ⊆ U_co := iteratedBall_subset Gᶜ U_co {r_star} 3
  have hY₃_U : Y₃ ⊆ U_co := Finset.sdiff_subset
  have hcomp_cut : IsCompletePair G B₂ Y₃ :=
    (isAnticompletePair_compl_iff G B₂ Y₃).mp
      (isAnticompletePair_iteratedBall_sdiff_succ Gᶜ U_co {r_star} 2)
  by_cases hB₂_small : k_b * B₂.card < U_co.card
  · right; left
    have h1 : 7 * k_b * U_co.card < (8 * subCliqueNum G W) * U_co.card := by
      calc
        7 * k_b * U_co.card = k_b * (7 * U_co.card) := by ring
        _ < k_b * (8 * C_co.card) := Nat.mul_lt_mul_of_pos_left h7_8 (by omega)
        _ ≤ k_b * (8 * (subCliqueNum G W * B₂.card)) :=
            Nat.mul_le_mul_left k_b (Nat.mul_le_mul_left 8 hC_dom)
        _ = (8 * subCliqueNum G W) * (k_b * B₂.card) := by ring
        _ ≤ (8 * subCliqueNum G W) * U_co.card :=
            Nat.mul_le_mul_left _ hB₂_small.le
    exact Nat.lt_of_mul_lt_mul_right h1
  · push Not at hB₂_small
    by_cases hY₃_big : U_co.card ≤ k_b * Y₃.card
    · left
      have hW_A : W.card ≤ 4 * k_b * B₂.card := by
        calc W.card ≤ 4 * U_co.card := hW_lt_4U.le
          _ ≤ 4 * (k_b * B₂.card) := Nat.mul_le_mul_left 4 hB₂_small
          _ = 4 * k_b * B₂.card := by ring
      have hW_B : W.card ≤ 4 * k_b * Y₃.card := by
        calc W.card ≤ 4 * U_co.card := hW_lt_4U.le
          _ ≤ 4 * (k_b * Y₃.card) := Nat.mul_le_mul_left 4 hY₃_big
          _ = 4 * k_b * Y₃.card := by ring
      exact ⟨B₂, Y₃, hB₂_U, hY₃_U, hW_A, hW_B, hcomp_cut⟩
    · push Not at hY₃_big
      right; right
      have hpart : B₃.card + Y₃.card = U_co.card := by
        dsimp only [Y₃]
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hB₃_U]
      have hB₃_heavy : (k_b - 1) * U_co.card < k_b * B₃.card := by
        have hsum : k_b * U_co.card = k_b * B₃.card + k_b * Y₃.card := by
          rw [← hpart]; ring
        have hsub : k_b * U_co.card = (k_b - 1) * U_co.card + U_co.card := by
          cases k_b with
          | zero => omega
          | succ m => simp [add_mul]
        omega
      refine ⟨hB₃_heavy, fun t ht2 h8Bt => ?_⟩
      by_contra hnot23
      have ht4 : 4 ≤ t := by omega
      have h3_le : 3 ≤ t - 1 := by omega
      have hB₃_le_Bt : B₃.card ≤ (iteratedBall Gᶜ U_co {r_star} (t - 1)).card :=
        Finset.card_le_card (iteratedBall_mono Gᶜ U_co {r_star} h3_le)
      have h7U_lt : 7 * U_co.card < 8 * B₃.card := by
        -- From `(k_b - 1) * U_co.card < k_b * B₃.card` (`Y₃.card * k_b < U_co.card` and `8 ≤ k_b`):
        have hY8 : 8 * Y₃.card ≤ k_b * Y₃.card := Nat.mul_le_mul_right Y₃.card hkb
        omega
      omega
/-! ## Part 2: Primal Radius-`3` BFS Shell Lock (`t = 2 ∨ t = 3`) vs. Outer Drop vs. Cross-`2`-Ball Rebuilding -/

/-- Superadditivity of `subIndepNum` across an anticomplete pair `(X, Y)` inside `U`:
`subIndepNum G X + subIndepNum G Y ≤ subIndepNum G U`. -/
theorem subIndepNum_add_le_of_isAnticompletePair
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {U X Y : Finset V} (hXU : X ⊆ U) (hYU : Y ⊆ U) (hanti : IsAnticompletePair G X Y) :
    subIndepNum G X + subIndepNum G Y ≤ subIndepNum G U := by
  let B : Fin 2 → Finset V := fun i => if i = 0 then X else Y
  have hBU : ∀ i : Fin 2, B i ⊆ U := by
    intro i; fin_cases i <;> simp [B, hXU, hYU]
  have hB_anti : IsAnticompleteBlockade G B := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [B] using hanti
    · dsimp only [B]
      exact ⟨hanti.1.symm, fun y hy x hx hadj => hanti.2 x hx y hy hadj.symm⟩
    · exact (hij rfl).elim
  have hsum := sum_subIndepNum_le_of_isAnticompleteBlockade hBU hB_anti
  simpa [B, Fin.sum_univ_two] using hsum

/-- **Primal Giant-Component Radius-`3` Shell Lock (`t = 2 ∨ t = 3`) vs. Linear Multiplicative Drops vs.
Cross-`2`-Ball Rebuilt Packing**:
Let `C_star ⊆ U' ⊆ W` (`64 ≤ W.card`, `W.card < 8 * U'.card`, `7 * U'.card < 8 * C_star.card`,
`1 ≤ subIndepNum G W`) satisfy two-layer BFS concentration at `t ≥ 2` from every `r₀ ∈ C_star`, and
let `P_dom ⊆ C_star` (`1 ≤ P_dom.card ≤ subIndepNum G W`) be a radius-`2` dominating set
(`C_star ⊆ P_dom.biUnion (fun u => iteratedBall G U' {u} 2)`). Then **at least one** of the
following four outcomes holds unconditionally:
1. **Outer Radius-`3` Complement `(15 / 16)`-Drop (`> |W| / 64`, Closes Active Potential)**:
   `∃ Y ⊆ U', Y.Nonempty ∧ W.card < 64 * Y.card ∧ 16 * subIndepNum G Y ≤ 15 * subIndepNum G W`,
2. **Single-Root Radius-`3` Concentration & Shell Lock (`t = 2 ∨ t = 3`, Eliminating `t ≥ 4`)**:
   `∃ u₀ ∈ P_dom, 7 * U'.card < 8 * (iteratedBall G U' {u₀} 3).card` **and** there exists `t` with
   `(t = 2 ∨ t = 3)` concentrating `> 3 / 4` of `U'` in `L_t(u₀) ∪ L_{t+1}(u₀)`,
3. **Giant-Component `(1 / 2)`-Multiplicative Drop (`> (7 / 128) |W|`, Closes Active Potential)**:
   `∃ U'' ⊆ C_star, U''.Nonempty ∧ 7 * W.card < 128 * U''.card ∧ 2 * subIndepNum G U'' ≤ subIndepNum G W`, **or**
4. **Cross-`2`-Ball Rebuilt `(subIndepNum G W / 2 + 1)`-Independent Packing across `< α(W) / 16`
   Disjoint `2`-Ball Slices**:
   `C_star` partitions into `M = P_dom.card` pairwise-disjoint `2`-ball slices `Z : Fin M → Finset V`
   (`Finset.univ.biUnion Z = C_star`, `∀ j, 16 * subIndepNum G (Z j) < subIndepNum G W`) supporting
   `T_new ≥ 1` pairwise-disjoint `(subIndepNum G W / 2 + 1)`-independent sets `J_new` covering
   `> (7 / 256) |W|` vertices where every `J_new t` has `≤ (subIndepNum G W - 1) / 16` vertices in
   any slice `Z j`. -/
theorem bfs_giant_radiusThreeLock_or_outerDrop_or_crossTwoBall_packing
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U' C_star P_dom : Finset V}
    (hW64 : 64 ≤ W.card) (hU'_W : U' ⊆ W) (_hC_U' : C_star ⊆ U')
    (hW_lt_8U : W.card < 8 * U'.card) (h7_8 : 7 * U'.card < 8 * C_star.card)
    (hW_ind_pos : 1 ≤ subIndepNum G W)
    (htwo_layer : ∀ r₀ ∈ C_star, ∃ t : ℕ, 2 ≤ t ∧ t ≤ U'.card ∧
      8 * (iteratedBall G U' {r₀} (t - 1)).card < U'.card ∧
      8 * (U' \ iteratedBall G U' {r₀} (t + 1)).card < U'.card ∧
      3 * U'.card <
        4 * (iteratedBall G U' {r₀} (t + 1) \ iteratedBall G U' {r₀} (t - 1)).card)
    (hP_C : P_dom ⊆ C_star) (_hP_ge1 : 1 ≤ P_dom.card)
    (hC_cov : C_star ⊆ P_dom.biUnion (fun u => iteratedBall G U' {u} 2)) :
    (∃ Y ⊆ U', Y.Nonempty ∧ W.card < 64 * Y.card ∧
      16 * subIndepNum G Y ≤ 15 * subIndepNum G W) ∨
    (∃ u₀ ∈ P_dom, 7 * U'.card < 8 * (iteratedBall G U' {u₀} 3).card ∧
      ∃ t : ℕ, (t = 2 ∨ t = 3) ∧
        8 * (iteratedBall G U' {u₀} (t - 1)).card < U'.card ∧
        8 * (U' \ iteratedBall G U' {u₀} (t + 1)).card < U'.card ∧
        3 * U'.card <
          4 * (iteratedBall G U' {u₀} (t + 1) \ iteratedBall G U' {u₀} (t - 1)).card) ∨
    (∃ U'' ⊆ C_star, U''.Nonempty ∧ 7 * W.card < 128 * U''.card ∧
      2 * subIndepNum G U'' ≤ subIndepNum G W) ∨
    (∃ (Z : Fin P_dom.card → Finset V) (T_new : ℕ) (J_new : Fin T_new → Finset V),
      ((Finset.univ : Finset (Fin P_dom.card)) : Set (Fin P_dom.card)).PairwiseDisjoint Z ∧
      Finset.univ.biUnion Z = C_star ∧
      (∀ j : Fin P_dom.card, ∃ u ∈ P_dom, Z j ⊆ iteratedBall G U' {u} 2) ∧
      (∀ j : Fin P_dom.card, 16 * subIndepNum G (Z j) < subIndepNum G W) ∧
      1 ≤ T_new ∧
      ((Finset.univ : Finset (Fin T_new)) : Set (Fin T_new)).PairwiseDisjoint J_new ∧
      7 * W.card < 256 * (Finset.univ.biUnion J_new).card ∧
      let b := (subIndepNum G W - 1) / 16
      let k_new := subIndepNum G W / 2 + 1
      ∀ t : Fin T_new,
        J_new t ⊆ C_star ∧ G.IsIndepSet ((J_new t) : Set V) ∧ (J_new t).card = k_new ∧
        ∀ j : Fin P_dom.card, k_new - b ≤ (J_new t \ Z j).card) := by
  -- Step 1: Check whether any `u₀ ∈ P_dom` has `8 * |U' \ B_3(u₀)| < U'.card` (locking `B_3(u₀)`)
  by_cases hex_small_outer :
      ∃ u₀ ∈ P_dom, 8 * (U' \ iteratedBall G U' {u₀} 3).card < U'.card
  · right; left
    obtain ⟨u₀, hu₀P, hsmall⟩ := hex_small_outer
    have hB₃_U : iteratedBall G U' {u₀} 3 ⊆ U' := iteratedBall_subset G U' {u₀} 3
    have hpart : (iteratedBall G U' {u₀} 3).card + (U' \ iteratedBall G U' {u₀} 3).card = U'.card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hB₃_U]
    have h7B₃ : 7 * U'.card < 8 * (iteratedBall G U' {u₀} 3).card := by omega
    obtain ⟨t, ht2, _, h8Bt1, h8out, h3_4⟩ := htwo_layer u₀ (hP_C hu₀P)
    have ht23 : t = 2 ∨ t = 3 := by
      by_contra hnot
      have h3_le : 3 ≤ t - 1 := by omega
      have hle : (iteratedBall G U' {u₀} 3).card ≤ (iteratedBall G U' {u₀} (t - 1)).card :=
        Finset.card_le_card (iteratedBall_mono G U' {u₀} h3_le)
      omega
    exact ⟨u₀, hu₀P, h7B₃, t, ht23, h8Bt1, h8out, h3_4⟩
  · push Not at hex_small_outer
    -- Step 2: Every `u ∈ P_dom` has `U'.card ≤ 8 * |U' \ B_3(u)|` (`W.card < 64 * |U' \ B_3(u)|`).
    -- Check whether any outer complement `Y_u := U' \ B_3(u)` achieves a `(15 / 16)`-drop!
    by_cases hex_drop_outer :
        ∃ u ∈ P_dom, 16 * subIndepNum G (U' \ iteratedBall G U' {u} 3) ≤ 15 * subIndepNum G W
    · left
      obtain ⟨u, huP, hdrop⟩ := hex_drop_outer
      let Y := U' \ iteratedBall G U' {u} 3
      have hYU : Y ⊆ U' := Finset.sdiff_subset
      have h8Y : U'.card ≤ 8 * Y.card := hex_small_outer u huP
      have hW64Y : W.card < 64 * Y.card := by omega
      have hY_ne : Y.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨Y, hYU, hY_ne, hW64Y, hdrop⟩
    · push Not at hex_drop_outer
      -- Step 3: By `IsAnticompletePair G (B_2(u)) (U' \ B_3(u))` and `subIndepNum` superadditivity,
      -- EVERY `2`-ball `B_2(u)` (`u ∈ P_dom`) satisfies `16 * subIndepNum G (B_2(u)) < subIndepNum G W`!
      have hB₂_drop : ∀ u ∈ P_dom,
          16 * subIndepNum G (iteratedBall G U' {u} 2) < subIndepNum G W := by
        intro u huP
        have hY_high := hex_drop_outer u huP
        have hanti : IsAnticompletePair G (iteratedBall G U' {u} 2)
            (U' \ iteratedBall G U' {u} 3) :=
          isAnticompletePair_iteratedBall_sdiff_succ G U' {u} 2
        have hadd := subIndepNum_add_le_of_isAnticompletePair G
          (iteratedBall_subset G U' {u} 2) Finset.sdiff_subset hanti
        have hU_le_W : subIndepNum G U' ≤ subIndepNum G W := subIndepNum_mono hU'_W
        omega
      -- Step 4: Disjointify `{C_star ∩ B_2(u)}_{u ∈ P_dom}` into `Z : Fin P_dom.card → Finset V`
      let M := P_dom.card
      have hcard_P : Fintype.card {u // u ∈ P_dom} = M := Fintype.card_coe P_dom
      let eP : Fin M ≃ {u // u ∈ P_dom} :=
        (finCongr hcard_P.symm).trans (Fintype.equivFin {u // u ∈ P_dom}).symm
      let R : Fin M → Finset V := fun j => C_star ∩ iteratedBall G U' {(eP j).1} 2
      let Z : Fin M → Finset V := fun j =>
        R j \ ((Finset.univ.filter (fun i : Fin M => i < j)).biUnion R)
      have hZ_sub_R : ∀ j : Fin M, Z j ⊆ R j := fun _ => Finset.sdiff_subset
      have hZ_sub_C : ∀ j : Fin M, Z j ⊆ C_star :=
        fun j => (hZ_sub_R j).trans Finset.inter_subset_left
      have hZ_sub_B₂ : ∀ j : Fin M, ∃ u ∈ P_dom, Z j ⊆ iteratedBall G U' {u} 2 :=
        fun j => ⟨(eP j).1, (eP j).2, (hZ_sub_R j).trans Finset.inter_subset_right⟩
      have hZ_disj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z := by
        intro i _ j _ hij
        change Disjoint (Z i) (Z j)
        rw [Finset.disjoint_left]
        intro x hxi hxj
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hxRi : x ∈ R i := hZ_sub_R i hxi
          have hnot : x ∉ (Finset.univ.filter (fun r : Fin M => r < j)).biUnion R :=
            (Finset.mem_sdiff.mp hxj).2
          exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, hxRi⟩)
        · exact hij rfl
        · have hxRj : x ∈ R j := hZ_sub_R j hxj
          have hnot : x ∉ (Finset.univ.filter (fun r : Fin M => r < i)).biUnion R :=
            (Finset.mem_sdiff.mp hxi).2
          exact hnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩, hxRj⟩)
      have hZ_union : Finset.univ.biUnion Z = C_star := by
        apply Finset.Subset.antisymm
        · exact Finset.biUnion_subset.mpr (fun j _ => hZ_sub_C j)
        · intro x hxC
          obtain ⟨u, huP, hxu⟩ := Finset.mem_biUnion.mp (hC_cov hxC)
          let j₀ : Fin M := eP.symm ⟨u, huP⟩
          have heP_j₀ : (eP j₀).1 = u := by simp [j₀]
          have hxR₀ : x ∈ R j₀ := Finset.mem_inter.mpr ⟨hxC, by simpa [heP_j₀] using hxu⟩
          let S_x := (Finset.univ : Finset (Fin M)).filter (fun j => x ∈ R j)
          have hSx_ne : S_x.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hxR₀⟩⟩
          let j_min := S_x.min' hSx_ne
          have hj_mem : j_min ∈ S_x := Finset.min'_mem S_x hSx_ne
          have hxR_min : x ∈ R j_min := (Finset.mem_filter.mp hj_mem).2
          refine Finset.mem_biUnion.mpr ⟨j_min, Finset.mem_univ j_min, Finset.mem_sdiff.mpr ⟨hxR_min, ?_⟩⟩
          intro hprev
          obtain ⟨i, hi_lt, hxRi⟩ := Finset.mem_biUnion.mp hprev
          have hi_Sx : i ∈ S_x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxRi⟩
          have hmin_le : j_min ≤ i := Finset.min'_le S_x i hi_Sx
          exact not_lt_of_ge hmin_le (Finset.mem_filter.mp hi_lt).2
      have hZ_drop16 : ∀ j : Fin M, 16 * subIndepNum G (Z j) < subIndepNum G W := by
        intro j
        have hle : subIndepNum G (Z j) ≤ subIndepNum G (iteratedBall G U' {(eP j).1} 2) :=
          subIndepNum_mono ((hZ_sub_R j).trans Finset.inter_subset_right)
        have hlt := hB₂_drop (eP j).1 (eP j).2
        omega
      -- Step 5: Apply `halfCovering_indepDrop_or_crossSlice_indepPacking` on `C_star`!
      let b := (subIndepNum G W - 1) / 16
      let k_new := subIndepNum G W / 2 + 1
      have hC_ge2 : 2 ≤ C_star.card := by omega
      have h3_4_Z : 3 * C_star.card < 4 * (Finset.univ.biUnion Z).card := by
        rw [hZ_union]; omega
      have hZ_le_b : ∀ j : Fin M, subIndepNum G (Z j) ≤ b := by
        intro j; have := hZ_drop16 j; dsimp only [b]; omega
      have hb_lt_k : b < k_new := by dsimp only [b, k_new]; omega
      have h7W_64C : 7 * W.card < 64 * C_star.card := by omega
      rcases halfCovering_indepDrop_or_crossSlice_indepPacking G hC_ge2 hZ_sub_C h3_4_Z hZ_le_b hb_lt_k with
        ⟨U'', _, hU''_C, _, hC_le_2U'', hU''_ind⟩ |
        ⟨T_new, J_new, hT_pos, hJ_disj, hC_lt_4J, hJ_props⟩
      · right; right; left
        have h7W_128 : 7 * W.card < 128 * U''.card := by omega
        have hU''_ne : U''.Nonempty := Finset.card_pos.mp (by omega)
        have h2_drop : 2 * subIndepNum G U'' ≤ subIndepNum G W := by
          dsimp only [k_new] at hU''_ind; omega
        exact ⟨U'', hU''_C, hU''_ne, h7W_128, h2_drop⟩
      · right; right; right
        refine ⟨Z, T_new, J_new, hZ_disj, hZ_union, hZ_sub_B₂, hZ_drop16, hT_pos, hJ_disj,
          by omega, fun t => ?_⟩
        obtain ⟨hJt_U, hJt_ind, hJt_card, hJt_cross⟩ := hJ_props t
        rw [hZ_union] at hJt_U
        exact ⟨hJt_U, hJt_ind, hJt_card, hJt_cross⟩
/-! ## Part 3: `512`-Threshold Automatic Active-Node Log-Free Supersaturation & Sperner `d₀ = 2` Complete Pairs -/

/-- **Automatic Turán Supersaturation Thresholds on Active Nodes in `W.card < 512 * D_star`**:
Whenever `W` is an active potential node `(M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c` with
`0 < c`, `2 * c ≤ E`, `1 ≤ a`, and `1048576 ≤ M₁` (`1048576 = 4 * 512 ^ 2`), and `W` lies in the
constant-density regime `W.card < 512 * D_star` with `S_star ⊆ W`, **all three** supersaturation
preconditions hold **automatically**:
`1048576 * a ^ 2 < W.card`, `2 * a < D_star`, and `4 * a ^ 2 * S_star.card < D_star ^ 2`. -/
theorem activeNode_constDensity512_auto_thresholds
    {V : Type*} {W S_star : Finset V} {M₁ a D_star : ℕ} {c E : ℝ}
    (hc_pos : 0 < c) (h2c_le_E : 2 * c ≤ E) (ha_pos : 1 ≤ a) (hM₁ : 1048576 ≤ M₁)
    (hW_act : (M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c)
    (hSW : S_star ⊆ W) (hconst512 : W.card < 512 * D_star) :
    1048576 * a ^ 2 < W.card ∧ 2 * a < D_star ∧ 4 * a ^ 2 * S_star.card < D_star ^ 2 := by
  have hMa2_lt_W : 1048576 * a ^ 2 < W.card := by
    by_contra hge
    have hle_nat : W.card ≤ M₁ * a ^ 2 :=
      (not_lt.mp hge).trans (Nat.mul_le_mul_right (a ^ 2) hM₁)
    have hle_r : (W.card : ℝ) ≤ (M₁ : ℝ) * ((a : ℝ) ^ (2 : ℕ)) := by exact_mod_cast hle_nat
    have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
    have ha2c_eq : (((a : ℝ) ^ (2 : ℕ)) ^ c) = (a : ℝ) ^ (2 * c) := by
      rw [← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg a)]
      push_cast; rfl
    have ha_pow_le : (a : ℝ) ^ (2 * c) ≤ (a : ℝ) ^ E :=
      Real.rpow_le_rpow_of_exponent_le ha_ge1 h2c_le_E
    have hWc_le : (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (a : ℝ) ^ E := by
      calc (W.card : ℝ) ^ c
          ≤ ((M₁ : ℝ) * ((a : ℝ) ^ (2 : ℕ))) ^ c :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hle_r hc_pos.le
        _ = (M₁ : ℝ) ^ c * (((a : ℝ) ^ (2 : ℕ)) ^ c) :=
            Real.mul_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (M₁ : ℝ) ^ c * (a : ℝ) ^ (2 * c) := by rw [ha2c_eq]
        _ ≤ (M₁ : ℝ) ^ c * (a : ℝ) ^ E :=
            mul_le_mul_of_nonneg_left ha_pow_le (by positivity)
    linarith
  have ha_le_a2 : a ≤ a ^ 2 := by
    calc a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * a := Nat.mul_le_mul_left a ha_pos
      _ = a ^ 2 := (sq a).symm
  have h2a_lt_D : 2 * a < D_star := by
    have : 512 * (2 * a) < 512 * D_star := by
      calc 512 * (2 * a) = 1024 * a := by ring
        _ ≤ 1048576 * a ^ 2 := by omega
        _ < W.card := hMa2_lt_W
        _ < 512 * D_star := hconst512
    omega
  have hS_le_W : S_star.card ≤ W.card := Finset.card_le_card hSW
  have hW_pos : 1 ≤ W.card := by
    have : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha_pos
    omega
  have h4a2S_lt_D2 : 4 * a ^ 2 * S_star.card < D_star ^ 2 := by
    have hmul : 512 ^ 2 * (4 * a ^ 2 * S_star.card) < 512 ^ 2 * D_star ^ 2 := by
      calc 512 ^ 2 * (4 * a ^ 2 * S_star.card)
          = (1048576 * a ^ 2) * S_star.card := by ring
        _ ≤ (1048576 * a ^ 2) * W.card := Nat.mul_le_mul_left _ hS_le_W
        _ < W.card * W.card := Nat.mul_lt_mul_of_pos_right hMa2_lt_W hW_pos
        _ < (512 * D_star) * (512 * D_star) :=
            Nat.mul_lt_mul_of_lt_of_lt hconst512 hconst512
        _ = 512 ^ 2 * D_star ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hMa2_lt_W, h2a_lt_D, h4a2S_lt_D2⟩

/-- **Automatic `512`-Threshold Constant-Density Log-Free Supersaturation on Active Nodes**:
On any active node `W` (`(M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c`, `0 < c`, `2 * c ≤ E`,
`1048576 ≤ M₁`, `2 ≤ subIndepNum G W ≤ a`) of an `InducedFree (cycleGraph 6)` graph `G` with
`S_star ⊆ W`, `W.card < 2 * S_star.card`, `∀ u ∈ S_star, D_star ≤ nondeg_{S_star}(u)`, and
`W.card < 512 * D_star` (**with zero unverified `2 * a ≤ D_star` or `4 * a ^ 2 * |S_star| ≤ D_star ^ 2`
hypotheses!**), let `L_512 := Nat.log 2 (8 * 512 ^ 3 * a ^ 3) + 3`. Then **at least one** of:
1. `∃ A_star ⊆ W, A_star.Nonempty ∧ W.card ≤ 32 * 512 ^ 3 * a ^ 3 * L_512 * A_star.card ∧ 2 * subIndepNum G A_star ≤ subIndepNum G W`,
2. `subIndepNum G W ≤ 32 * (subCliqueNum G W) ^ 2`, **or**
3. `∃ Z ⊆ W, Z.Nonempty ∧ W.card ≤ 64 * 512 ^ 3 * a ^ 3 * L_512 * Z.card ∧ subIndepNum G Z + Nat.sqrt (subIndepNum G W / 2) ≤ subIndepNum G W`. -/
theorem constDensity512_auto_supersaturated_dichotomy_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W S_star : Finset V} {M₁ a D_star : ℕ} {c E : ℝ}
    (hc_pos : 0 < c) (h2c_le_E : 2 * c ≤ E) (hM₁ : 1048576 ≤ M₁)
    (hW_ge2 : 2 ≤ subIndepNum G W) (hW_ind : subIndepNum G W ≤ a)
    (hW_act : (M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c)
    (hSW : S_star ⊆ W) (hS_half : W.card < 2 * S_star.card)
    (hS_minD : ∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)
    (hconst512 : W.card < 512 * D_star) :
    let L_512 := Nat.log 2 (8 * 512 ^ 3 * a ^ 3) + 3
    (∃ A_star ⊆ W, A_star.Nonempty ∧
      W.card ≤ 32 * 512 ^ 3 * a ^ 3 * L_512 * A_star.card ∧
      2 * subIndepNum G A_star ≤ subIndepNum G W) ∨
    subIndepNum G W ≤ 32 * (subCliqueNum G W) ^ 2 ∨
    (∃ Z ⊆ W, Z.Nonempty ∧
      W.card ≤ 64 * 512 ^ 3 * a ^ 3 * L_512 * Z.card ∧
      subIndepNum G Z + Nat.sqrt (subIndepNum G W / 2) ≤ subIndepNum G W) := by
  intro L_512
  have ha_pos : 1 ≤ a := by omega
  obtain ⟨hW_gt, h2a_lt, h4a2S_lt⟩ :=
    activeNode_constDensity512_auto_thresholds hc_pos h2c_le_E ha_pos hM₁ hW_act hSW hconst512
  have hD_pos : 1 ≤ D_star := by omega
  have hS_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
  have hW2_pos : 1 ≤ W.card ^ 2 := Nat.one_le_pow 2 W.card (by omega)
  have hW3_le : W.card ^ 3 ≤ 512 ^ 3 * D_star ^ 3 := by
    calc W.card ^ 3 ≤ (512 * D_star) ^ 3 := Nat.pow_le_pow_left hconst512.le 3
      _ = 512 ^ 3 * D_star ^ 3 := by ring
  have hD3_pos : 1 ≤ D_star ^ 3 := Nat.one_le_pow 3 D_star hD_pos
  have hquot_le : (8 * a ^ 3 * W.card ^ 3) / D_star ^ 3 ≤ 8 * 512 ^ 3 * a ^ 3 := by
    refine (Nat.div_le_iff_le_mul_add_pred hD3_pos).mpr ?_
    have hmul : 8 * a ^ 3 * W.card ^ 3 ≤ D_star ^ 3 * (8 * 512 ^ 3 * a ^ 3) := by
      calc 8 * a ^ 3 * W.card ^ 3
          ≤ 8 * a ^ 3 * (512 ^ 3 * D_star ^ 3) := Nat.mul_le_mul_left _ hW3_le
        _ = D_star ^ 3 * (8 * 512 ^ 3 * a ^ 3) := by ring
    exact hmul.trans (Nat.le_add_right _ _)
  have hL_le : Nat.log 2 ((8 * a ^ 3 * W.card ^ 3) / D_star ^ 3) + 3 ≤ L_512 :=
    Nat.add_le_add_right (Nat.log_mono_right (b := 2) hquot_le) 3
  rcases logFree_supersaturated_sqrtClique_or_drop_of_inducedFree_cycleGraph_six
      hfree hSW hS_ne hW_ge2 hW_ind hS_minD h2a_lt.le h4a2S_lt.le with
    ⟨A_star, hAW, hAne, hA_bound, hA_drop⟩ | hmirsky | ⟨Z, hZW, hZne, hZ_bound, hZ_drop⟩
  · left
    refine ⟨A_star, hAW, hAne, ?_, hA_drop⟩
    have h1 : W.card * W.card ^ 2 ≤
        (32 * 512 ^ 3 * a ^ 3 * L_512 * A_star.card) * W.card ^ 2 := by
      calc W.card * W.card ^ 2 = W.card ^ 3 := by ring
        _ ≤ 512 ^ 3 * D_star ^ 3 := hW3_le
        _ ≤ 512 ^ 3 *
              (32 * a ^ 3 * (Nat.log 2 ((8 * a ^ 3 * W.card ^ 3) / D_star ^ 3) + 3) *
                W.card ^ 2 * A_star.card) :=
            Nat.mul_le_mul_left _ hA_bound
        _ ≤ 512 ^ 3 * (32 * a ^ 3 * L_512 * W.card ^ 2 * A_star.card) := by
            refine Nat.mul_le_mul_left _ ?_
            exact Nat.mul_le_mul_right A_star.card
              (Nat.mul_le_mul_right (W.card ^ 2) (Nat.mul_le_mul_left (32 * a ^ 3) hL_le))
        _ = (32 * 512 ^ 3 * a ^ 3 * L_512 * A_star.card) * W.card ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right h1 hW2_pos
  · exact Or.inr (Or.inl hmirsky)
  · right; right
    refine ⟨Z, hZW, hZne, ?_, hZ_drop⟩
    have h1 : W.card * W.card ^ 2 ≤
        (64 * 512 ^ 3 * a ^ 3 * L_512 * Z.card) * W.card ^ 2 := by
      calc W.card * W.card ^ 2 = W.card ^ 3 := by ring
        _ ≤ 512 ^ 3 * D_star ^ 3 := hW3_le
        _ ≤ 512 ^ 3 *
              (64 * a ^ 3 * (Nat.log 2 ((8 * a ^ 3 * W.card ^ 3) / D_star ^ 3) + 3) *
                W.card ^ 2 * Z.card) :=
            Nat.mul_le_mul_left _ hZ_bound
        _ ≤ 512 ^ 3 * (64 * a ^ 3 * L_512 * W.card ^ 2 * Z.card) := by
            refine Nat.mul_le_mul_left _ ?_
            exact Nat.mul_le_mul_right Z.card
              (Nat.mul_le_mul_right (W.card ^ 2) (Nat.mul_le_mul_left (64 * a ^ 3) hL_le))
        _ = (64 * 512 ^ 3 * a ^ 3 * L_512 * Z.card) * W.card ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right h1 hW2_pos

/-- **`512`-Threshold Constant-Density Sperner `d₀ = 2` Complete-Pair vs. Drop / Bounded-`α ≤ 31` Clique**:
Replaces the Mirsky `α ≤ 32 ω^2` branch in `W.card < 512 * D_star` with `d₀ = 2, r = 2` Sperner
antichain coalescence (`uniformLayer_completeBlockade_or_deep_chainDrop_of_inducedFree_cycleGraph_six`)
and fixed-degree `α ≤ 31` Ramsey clique extraction: for any `InducedFree (cycleGraph 6)` graph `G`
with `1 ≤ a`, `subIndepNum G W ≤ a`, `S_star ⊆ W`, `W.card < 2 * S_star.card`,
`∀ u ∈ S_star, D_star ≤ nondeg_{S_star}(u)`, `2 * a ≤ D_star`, `4 * a ^ 2 * S_star.card ≤ D_star ^ 2`,
and `W.card < 512 * D_star`, let `L_512 := Nat.log 2 (8 * 512 ^ 3 * a ^ 3) + 3`. Then **at least one**
of the following four outcomes holds:
1. **Bounded-`α ≤ 31` Fixed-Degree Polynomial Clique**: `W.card ≤ (subCliqueNum G W + 1) ^ 31`,
2. **Log-Free `(1 / 2)`-Multiplicative `α`-Drop**:
   `∃ A_star ⊆ W, A_star.Nonempty ∧ W.card ≤ 32 * 512 ^ 3 * a ^ 3 * L_512 * A_star.card ∧ 2 * subIndepNum G A_star ≤ subIndepNum G W`,
3. **Log-Free `Δ × Δ` Exact Complete Pair in `W` (`d = 1` Sperner Layer)**:
   `∃ X₀ X₁ : Finset V, X₀ ⊆ W ∧ X₁ ⊆ W ∧ X₀.Nonempty ∧ X₁.Nonempty ∧ W.card ≤ 16 * 512 ^ 3 * a ^ 3 * L_512 * X₀.card ∧ W.card ≤ 16 * 512 ^ 3 * a ^ 3 * L_512 * X₁.card ∧ subIndepNum G X₀ + 1 ≤ subIndepNum G W ∧ subIndepNum G X₁ + 1 ≤ subIndepNum G W ∧ IsCompletePair G X₀ X₁`, **or**
4. **Log-Free Co-Degree-`≥ 2` Drop Zone (`α - 2`, Zero Extra `a` Factor via `k`-Cancellation)**:
   `∃ B_ge ⊆ W, B_ge.Nonempty ∧ W.card ≤ 64 * 512 ^ 3 * a ^ 3 * L_512 * B_ge.card ∧ subIndepNum G B_ge + 2 ≤ subIndepNum G W`. -/
theorem constDensity512_completePair_or_drop_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W S_star : Finset V} {a D_star : ℕ}
    (ha_pos : 1 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (hSW : S_star ⊆ W) (hS_half : W.card < 2 * S_star.card)
    (hS_minD : ∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)
    (h2a_le_D : 2 * a ≤ D_star) (h4a2S_le_D2 : 4 * a ^ 2 * S_star.card ≤ D_star ^ 2)
    (hconst512 : W.card < 512 * D_star) :
    let L_512 := Nat.log 2 (8 * 512 ^ 3 * a ^ 3) + 3
    W.card ≤ (subCliqueNum G W + 1) ^ 31 ∨
    (∃ A_star ⊆ W, A_star.Nonempty ∧
      W.card ≤ 32 * 512 ^ 3 * a ^ 3 * L_512 * A_star.card ∧
      2 * subIndepNum G A_star ≤ subIndepNum G W) ∨
    (∃ X₀ X₁ : Finset V, X₀ ⊆ W ∧ X₁ ⊆ W ∧ X₀.Nonempty ∧ X₁.Nonempty ∧
      W.card ≤ 16 * 512 ^ 3 * a ^ 3 * L_512 * X₀.card ∧
      W.card ≤ 16 * 512 ^ 3 * a ^ 3 * L_512 * X₁.card ∧
      subIndepNum G X₀ + 1 ≤ subIndepNum G W ∧
      subIndepNum G X₁ + 1 ≤ subIndepNum G W ∧
      IsCompletePair G X₀ X₁) ∨
    (∃ B_ge ⊆ W, B_ge.Nonempty ∧
      W.card ≤ 64 * 512 ^ 3 * a ^ 3 * L_512 * B_ge.card ∧
      subIndepNum G B_ge + 2 ≤ subIndepNum G W) := by
  intro L_512
  by_cases hle31 : subIndepNum G W ≤ 31
  · left
    exact card_le_pow_subCliqueNum_add_one_of_subIndepNum_le G (subCliqueNum G W) 31 le_rfl hle31
  · push Not at hle31
    have hD_pos : 1 ≤ D_star := by omega
    have hS_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
    have hS_le_W : S_star.card ≤ W.card := Finset.card_le_card hSW
    have hS_ind : subIndepNum G S_star ≤ a := (subIndepNum_mono hSW).trans hW_ind
    obtain ⟨u, _, v, _, _, hnot_uv, hD3_cross⟩ :=
      exists_nonedge_crossNonedges_ge_of_minNondeg_core
        G hS_ne ha_pos hS_ind hS_minD h2a_le_D h4a2S_le_D2
    dsimp only at hD3_cross
    let A := S_star.filter (fun x => x ≠ u ∧ x ≠ v ∧ ¬ G.Adj u x ∧ G.Adj v x)
    let B := S_star.filter (fun y => y ≠ u ∧ y ≠ v ∧ G.Adj u y ∧ ¬ G.Adj v y)
    let degB : V → ℕ := fun x => (B.filter (fun y => ¬ G.Adj x y)).card
    let S_tot := ∑ x ∈ A, degB x
    have hD3_Stot : D_star ^ 3 ≤ 8 * a ^ 3 * S_star.card * S_tot := hD3_cross
    have hStot_pos : 1 ≤ S_tot := by
      by_contra h0
      have hs0 : S_tot = 0 := by omega
      rw [hs0, mul_zero] at hD3_Stot
      have : 1 ≤ D_star ^ 3 := Nat.one_le_pow 3 D_star hD_pos
      omega
    obtain ⟨A_star, Δ, hA_star_A, hA_star_ne, hΔ_pos, hΔ_le_2B, hA_star_bounds, hStot_le⟩ :=
      exists_truncated_dyadic_regularized_probe_zone A B.card degB
        (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)) hStot_pos
    have hA_le_W : A.card ≤ W.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_le_W
    have hB_le_W : B.card ≤ W.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_le_W
    have hAstar_le_W : A_star.card ≤ W.card := (Finset.card_le_card hA_star_A).trans hA_le_W
    have hA_star_W : A_star ⊆ W := (hA_star_A.trans (Finset.filter_subset _ _)).trans hSW
    have hB_W : B ⊆ W := (Finset.filter_subset _ _).trans hSW
    have hW3_le : W.card ^ 3 ≤ 512 ^ 3 * D_star ^ 3 := by
      calc W.card ^ 3 ≤ (512 * D_star) ^ 3 := Nat.pow_le_pow_left hconst512.le 3
        _ = 512 ^ 3 * D_star ^ 3 := by ring
    have hD3_pos : 1 ≤ D_star ^ 3 := Nat.one_le_pow 3 D_star hD_pos
    have hquot_le : (A.card * B.card) / S_tot ≤ 8 * 512 ^ 3 * a ^ 3 := by
      have h1 : ((A.card * B.card) / S_tot) * S_tot ≤ W.card ^ 2 := by
        calc ((A.card * B.card) / S_tot) * S_tot
            ≤ A.card * B.card := Nat.div_mul_le_self _ _
          _ ≤ W.card * W.card := Nat.mul_le_mul hA_le_W hB_le_W
          _ = W.card ^ 2 := (sq W.card).symm
      have h2 : D_star ^ 3 ≤ 8 * a ^ 3 * W.card * S_tot :=
        hD3_cross.trans (Nat.mul_le_mul_right S_tot (Nat.mul_le_mul_left (8 * a ^ 3) hS_le_W))
      have h3 : (((A.card * B.card) / S_tot) * D_star ^ 3) * S_tot ≤
          (8 * 512 ^ 3 * a ^ 3 * D_star ^ 3) * S_tot := by
        calc (((A.card * B.card) / S_tot) * D_star ^ 3) * S_tot
            = ((A.card * B.card) / S_tot) * S_tot * D_star ^ 3 := by ring
          _ ≤ W.card ^ 2 * (8 * a ^ 3 * W.card * S_tot) := Nat.mul_le_mul h1 h2
          _ = 8 * a ^ 3 * W.card ^ 3 * S_tot := by ring
          _ ≤ 8 * a ^ 3 * (512 ^ 3 * D_star ^ 3) * S_tot :=
              Nat.mul_le_mul_right S_tot (Nat.mul_le_mul_left (8 * a ^ 3) hW3_le)
          _ = (8 * 512 ^ 3 * a ^ 3 * D_star ^ 3) * S_tot := by ring
      have h4 : ((A.card * B.card) / S_tot) * D_star ^ 3 ≤ (8 * 512 ^ 3 * a ^ 3) * D_star ^ 3 := by
        have h3' := Nat.le_of_mul_le_mul_right h3 hStot_pos
        linarith
      exact Nat.le_of_mul_le_mul_right h4 hD3_pos
    have hL_ge : Nat.log 2 ((A.card * B.card) / S_tot) + 3 ≤ L_512 :=
      Nat.add_le_add_right (Nat.log_mono_right hquot_le) 3
    have hD3_Astar_Δ : D_star ^ 3 ≤ 16 * a ^ 3 * L_512 * W.card * A_star.card * Δ := by
      calc D_star ^ 3 ≤ 8 * a ^ 3 * S_star.card * S_tot := hD3_cross
        _ ≤ 8 * a ^ 3 * W.card *
              (2 * (Nat.log 2 ((A.card * B.card) / S_tot) + 3) * A_star.card * Δ) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (8 * a ^ 3) hS_le_W) hStot_le
        _ ≤ 8 * a ^ 3 * W.card * (2 * L_512 * A_star.card * Δ) := by
            refine Nat.mul_le_mul_left _ ?_
            exact Nat.mul_le_mul_right Δ
              (Nat.mul_le_mul_right A_star.card (Nat.mul_le_mul_left 2 hL_ge))
        _ = 16 * a ^ 3 * L_512 * W.card * A_star.card * Δ := by ring
    have hW_pos : 1 ≤ W.card := by have := hS_ne.card_pos; omega
    have hW2_pos : 1 ≤ W.card ^ 2 := Nat.one_le_pow 2 W.card hW_pos
    have hW_le_Δ : W.card ≤ 16 * 512 ^ 3 * a ^ 3 * L_512 * Δ := by
      have h1 : W.card * W.card ^ 2 ≤ (16 * 512 ^ 3 * a ^ 3 * L_512 * Δ) * W.card ^ 2 := by
        calc W.card * W.card ^ 2 = W.card ^ 3 := by ring
          _ ≤ 512 ^ 3 * D_star ^ 3 := hW3_le
          _ ≤ 512 ^ 3 * (16 * a ^ 3 * L_512 * W.card * A_star.card * Δ) :=
              Nat.mul_le_mul_left _ hD3_Astar_Δ
          _ ≤ 512 ^ 3 * (16 * a ^ 3 * L_512 * W.card * W.card * Δ) := by
              refine Nat.mul_le_mul_left _ ?_
              exact Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left _ hAstar_le_W)
          _ = (16 * 512 ^ 3 * a ^ 3 * L_512 * Δ) * W.card ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right h1 hW2_pos
    by_cases hhalf_drop : 2 * subIndepNum G A_star ≤ subIndepNum G W
    · right; left
      have hΔ_le_2W : Δ ≤ 2 * W.card := hΔ_le_2B.trans (Nat.mul_le_mul_left 2 hB_le_W)
      refine ⟨A_star, hA_star_W, hA_star_ne, ?_, hhalf_drop⟩
      have h1 : W.card * W.card ^ 2 ≤
          (32 * 512 ^ 3 * a ^ 3 * L_512 * A_star.card) * W.card ^ 2 := by
        calc W.card * W.card ^ 2 = W.card ^ 3 := by ring
          _ ≤ 512 ^ 3 * D_star ^ 3 := hW3_le
          _ ≤ 512 ^ 3 * (16 * a ^ 3 * L_512 * W.card * A_star.card * Δ) :=
              Nat.mul_le_mul_left _ hD3_Astar_Δ
          _ ≤ 512 ^ 3 * (16 * a ^ 3 * L_512 * W.card * A_star.card * (2 * W.card)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hΔ_le_2W)
          _ = (32 * 512 ^ 3 * a ^ 3 * L_512 * A_star.card) * W.card ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right h1 hW2_pos
    · let k := subIndepNum G A_star
      have hk_gt : subIndepNum G W < 2 * k := not_le.mp hhalf_drop
      have hk_ge17 : 17 ≤ k := by omega
      obtain ⟨JA, hJA_star, hJA_ind, hJA_card⟩ := exists_isIndepSet_card_eq_subIndepNum G A_star
      have hcard_eq : Fintype.card {x // x ∈ JA} = k := by rw [Fintype.card_coe, hJA_card]
      let eA : Fin k ≃ {x // x ∈ JA} :=
        (finCongr hcard_eq.symm).trans (Fintype.equivFin {x // x ∈ JA}).symm
      let I : Fin k → V := fun i => (eA i).1
      have hI_inj : Function.Injective I := fun i₁ i₂ h => eA.injective (Subtype.ext h)
      have hI_star : ∀ i : Fin k, I i ∈ A_star := fun i => hJA_star (eA i).2
      have hI_A : ∀ i : Fin k, I i ∈ A := fun i => hA_star_A (hI_star i)
      have hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j) :=
        fun i j hij => hJA_ind (eA i).2 (eA j).2 (fun h => hij (hI_inj h))
      have hI_upper : ∀ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card ≤ Δ := by
        intro i
        have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
            B.filter (fun y => ¬ G.Adj (I i) y) := by ext y; simp [G.adj_comm]
        rw [hsym]
        exact (hA_star_bounds (I i) (hI_star i)).1
      let S₁ := ∑ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card
      have hkΔ_le_2S₁ : k * Δ ≤ 2 * S₁ := by
        calc k * Δ = ∑ _i : Fin k, Δ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ i : Fin k, 2 * (B.filter (fun y => ¬ G.Adj y (I i))).card := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
                  B.filter (fun y => ¬ G.Adj (I i) y) := by ext y; simp [G.adj_comm]
              rw [hsym]
              exact (hA_star_bounds (I i) (hI_star i)).2
          _ = 2 * S₁ := by rw [← Finset.mul_sum]
      have h8Δ_le_S₁ : 4 * (2 - 1) ^ 2 * 2 * Δ ≤ S₁ := by
        have h16 : 16 * Δ ≤ k * Δ := Nat.mul_le_mul_right Δ (by omega)
        omega
      rcases uniformLayer_completeBlockade_or_deep_chainDrop_of_inducedFree_cycleGraph_six
        hfree (U := S_star) hnot_uv (d₀ := 2) (r := 2) (by decide) (by omega) hΔ_pos
        I hI_inj hI_A hI_ind hI_upper h8Δ_le_S₁ with
        ⟨d, X, hd1, hd_lt2, hX_props, hX_blk⟩ | ⟨hS₁_le_Bge, hBge_drop⟩
      · right; right; left
        have hd_eq : d = 1 := by omega
        subst hd_eq
        have hS_ind_le : subIndepNum G S_star ≤ subIndepNum G W := subIndepNum_mono hSW
        have hX0_p := hX_props 0
        have hX1_p := hX_props 1
        refine ⟨X 0, X 1, hX0_p.1.trans hB_W, hX1_p.1.trans hB_W,
          Finset.card_pos.mp (hΔ_pos.trans hX0_p.2.1),
          Finset.card_pos.mp (hΔ_pos.trans hX1_p.2.1),
          hW_le_Δ.trans (Nat.mul_le_mul_left _ hX0_p.2.1),
          hW_le_Δ.trans (Nat.mul_le_mul_left _ hX1_p.2.1),
          hX0_p.2.2.trans hS_ind_le,
          hX1_p.2.2.trans hS_ind_le,
          hX_blk 0 1 (by decide)⟩
      · right; right; right
        let B_ge := B.filter (fun b => 2 ≤ (probeNonNbrs G I b).card)
        have hk_Δ_4 : k * Δ ≤ k * (4 * B_ge.card) := by
          calc k * Δ ≤ 2 * S₁ := hkΔ_le_2S₁
            _ ≤ 2 * (2 * k * B_ge.card) := Nat.mul_le_mul_left 2 hS₁_le_Bge
            _ = k * (4 * B_ge.card) := by ring
        have hΔ_le_4B : Δ ≤ 4 * B_ge.card :=
          Nat.le_of_mul_le_mul_left hk_Δ_4 (by omega)
        have hBge_ne : B_ge.Nonempty := Finset.card_pos.mp (by omega)
        have hBge_W : B_ge ⊆ W := (Finset.filter_subset _ B).trans hB_W
        have hW_le_Bge : W.card ≤ 64 * 512 ^ 3 * a ^ 3 * L_512 * B_ge.card := by
          calc W.card ≤ 16 * 512 ^ 3 * a ^ 3 * L_512 * Δ := hW_le_Δ
            _ ≤ 16 * 512 ^ 3 * a ^ 3 * L_512 * (4 * B_ge.card) :=
                Nat.mul_le_mul_left _ hΔ_le_4B
            _ = 64 * 512 ^ 3 * a ^ 3 * L_512 * B_ge.card := by ring
        exact ⟨B_ge, hBge_W, hBge_ne, hW_le_Bge,
          hBge_drop.trans (subIndepNum_mono hSW)⟩
/-! ## Part 4: Master `512`-Boundary Co-Sparse Dual-BFS & Radius-`3` Lock Closure and `Fin 16` Co-Ring Witness -/

section ClassicalCoSparseLockSection

open Classical

/-- **Unified `512`-Boundary Co-Sparse Dual-BFS, Radius-`3` Shell Lock (`t ∈ {2, 3}`), and Automatic
Constant-Density Supersaturation Closure for `HasErdosHajnalProperty (cycleGraph 6)`**:
Splits every surviving active node `W` (`64 ≤ K₀`, `1048576 ≤ M₁`, zero extra `E` bounds beyond
`hE_drop`, `hE_pure`, `hE_hub`) at the `128×`-sharpened boundary `512 * D_star ≤ W.card`:
* **Regime I (`512 * D_star ≤ W.card`)**: eliminates `(1 / 32)`- and `(1 / 64)`-complete pure pairs
  automatically via `Gᶜ`-BFS, delivering a min-`H`-degree `> 31 / 32` core `U_co ⊆ P_star`
  (`W.card < 4 * U_co.card`), giant `Hᶜ`-component `C_co` (`7 * U_co.card < 8 * C_co.card`),
  `H`-clique co-radius-`2` domination `C_co.card ≤ subCliqueNum H W * |B_2^{Hᶜ}({r_star})|`, and
  either `112 < 8 * subCliqueNum H W` (`14 < subCliqueNum H W`) or **co-radius-`3` concentration
  `15 * U_co.card < 16 * |B_3^{Hᶜ}({r_star})|` with active co-shell locked to `t ∈ {2, 3}`**!
* **Regime II (`W.card < 512 * D_star`)**: **automatically** supplies both `2 * a < D_star`,
  `4 * a ^ 2 * S_star.card < D_star ^ 2`, the `512`-locked `|W|`-independent supersaturation
  dichotomy (`L_512`) and the `d₀ = 2` Sperner complete-pair / `(ω + 1) ^ 31` dichotomy, while in
  Branch A eliminates deep BFS layers `t ≥ 4`, outer `(15 / 16)`-drops, and giant `(1 / 2)`-drops so
  only **single-root radius-`3` concentration (`t ∈ {2, 3}`)** or **cross-`2`-ball rebuilt
  `(⌊α / 2⌋ + 1)`-independent packings** remain! -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_coSparseBfs_and_radiusThree_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 64 ≤ K₀) (hM₁ : 1048576 ≤ M₁)
    {c E : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hE_drop : (c * Real.log 4) / (- Real.log (15 / 16)) ≤ E)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hE_hub :
      let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
      (c * Real.log (1024 / c_c4 ^ (2 : ℕ))) / (- Real.log (15 / 16)) ≤ E)
    (hclose :
      let δ : ℝ := min (1 / 4) (c / (2 * E))
      let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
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
          let a := subIndepNum H W
          let k := Nat.floor ((15 / 16 : ℝ) * (a : ℝ)) + 1
          let L_512 := Nat.log 2 (8 * 512 ^ 3 * a ^ 3) + 3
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
            (∀ u : Fin 6 → Fin T, Function.Injective u →
              ¬ ((∀ i j : Fin 6, (cycleGraph 6).Adj i j →
                    ¬ (modConflictGraph H k J).Adj (u i) (u j)) ∧
                 (∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
                    (hardConflictGraph H k J).Adj (u i) (u j)))) →
            ((512 * D_star ≤ W.card ∧
              ∃ (U_co C_co P_clq : Finset (Fin m)) (r_star : Fin m),
                C_co ⊆ U_co ∧ U_co ⊆ P_star ∧
                W.card < 4 * U_co.card ∧ 7 * U_co.card < 8 * C_co.card ∧
                (∀ u ∈ U_co,
                  32 * (U_co.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card < U_co.card) ∧
                IsCompletePair H C_co (U_co \ C_co) ∧
                P_clq ⊆ C_co ∧ r_star ∈ P_clq ∧
                1 ≤ P_clq.card ∧ P_clq.card ≤ subCliqueNum H W ∧
                H.IsClique (P_clq : Set (Fin m)) ∧
                ((P_clq : Set (Fin m)).PairwiseDisjoint
                  (fun u => iteratedBall Hᶜ U_co {u} 1)) ∧
                C_co ⊆ P_clq.biUnion (fun u => iteratedBall Hᶜ U_co {u} 2) ∧
                C_co.card ≤ subCliqueNum H W * (iteratedBall Hᶜ U_co {r_star} 2).card ∧
                (14 < subCliqueNum H W ∨
                  (15 * U_co.card < 16 * (iteratedBall Hᶜ U_co {r_star} 3).card ∧
                    ∃ t : ℕ, (t = 2 ∨ t = 3) ∧
                      8 * (iteratedBall Hᶜ U_co {r_star} (t - 1)).card < U_co.card ∧
                      8 * (U_co \ iteratedBall Hᶜ U_co {r_star} (t + 1)).card < U_co.card ∧
                      3 * U_co.card <
                        4 * (iteratedBall Hᶜ U_co {r_star} (t + 1) \
                          iteratedBall Hᶜ U_co {r_star} (t - 1)).card))) ∨
             (W.card < 512 * D_star ∧
              2 * a < D_star ∧ 4 * a ^ 2 * S_star.card < D_star ^ 2 ∧
              ((∃ A_star ⊆ W, A_star.Nonempty ∧
                  W.card ≤ 32 * 512 ^ 3 * a ^ 3 * L_512 * A_star.card ∧
                  2 * subIndepNum H A_star ≤ a) ∨
               a ≤ 32 * (subCliqueNum H W) ^ 2 ∨
               (∃ Z ⊆ W, Z.Nonempty ∧
                  W.card ≤ 64 * 512 ^ 3 * a ^ 3 * L_512 * Z.card ∧
                  subIndepNum H Z + Nat.sqrt (a / 2) ≤ a)) ∧
              (W.card ≤ (subCliqueNum H W + 1) ^ 31 ∨
               (∃ A_star ⊆ W, A_star.Nonempty ∧
                  W.card ≤ 32 * 512 ^ 3 * a ^ 3 * L_512 * A_star.card ∧
                  2 * subIndepNum H A_star ≤ a) ∨
               (∃ X₀ X₁ : Finset (Fin m), X₀ ⊆ W ∧ X₁ ⊆ W ∧ X₀.Nonempty ∧ X₁.Nonempty ∧
                  W.card ≤ 16 * 512 ^ 3 * a ^ 3 * L_512 * X₀.card ∧
                  W.card ≤ 16 * 512 ^ 3 * a ^ 3 * L_512 * X₁.card ∧
                  subIndepNum H X₀ + 1 ≤ a ∧ subIndepNum H X₁ + 1 ≤ a ∧
                  IsCompletePair H X₀ X₁) ∨
               (∃ B_ge ⊆ W, B_ge.Nonempty ∧
                  W.card ≤ 64 * 512 ^ 3 * a ^ 3 * L_512 * B_ge.card ∧
                  subIndepNum H B_ge + 2 ≤ a)) ∧
              ((∃ (U' C_star P_dom : Finset (Fin m)) (r_star : Fin m),
                  C_star ⊆ U' ∧ U' ⊆ Finset.univ.biUnion J ∧
                  W.card < 8 * U'.card ∧ 7 * U'.card < 8 * C_star.card ∧
                  (∀ u ∈ U', 32 * (U'.filter (fun w => H.Adj u w)).card < U'.card) ∧
                  IsAnticompletePair H C_star (U' \ C_star) ∧
                  P_dom ⊆ C_star ∧ r_star ∈ P_dom ∧
                  1 ≤ P_dom.card ∧ P_dom.card ≤ a ∧
                  H.IsIndepSet (P_dom : Set (Fin m)) ∧
                  ((P_dom : Set (Fin m)).PairwiseDisjoint (fun u => iteratedBall H U' {u} 1)) ∧
                  C_star ⊆ P_dom.biUnion (fun u => iteratedBall H U' {u} 2) ∧
                  C_star.card ≤ a * (iteratedBall H U' {r_star} 2).card ∧
                  ((∃ u₀ ∈ P_dom, 7 * U'.card < 8 * (iteratedBall H U' {u₀} 3).card ∧
                      ∃ t : ℕ, (t = 2 ∨ t = 3) ∧
                        8 * (iteratedBall H U' {u₀} (t - 1)).card < U'.card ∧
                        8 * (U' \ iteratedBall H U' {u₀} (t + 1)).card < U'.card ∧
                        3 * U'.card <
                          4 * (iteratedBall H U' {u₀} (t + 1) \
                            iteratedBall H U' {u₀} (t - 1)).card) ∨
                   (∃ (Z : Fin P_dom.card → Finset (Fin m)) (T_new : ℕ)
                      (J_new : Fin T_new → Finset (Fin m)),
                      ((Finset.univ : Finset (Fin P_dom.card)) :
                        Set (Fin P_dom.card)).PairwiseDisjoint Z ∧
                      Finset.univ.biUnion Z = C_star ∧
                      (∀ j : Fin P_dom.card, ∃ u ∈ P_dom, Z j ⊆ iteratedBall H U' {u} 2) ∧
                      (∀ j : Fin P_dom.card, 16 * subIndepNum H (Z j) < a) ∧
                      1 ≤ T_new ∧
                      ((Finset.univ : Finset (Fin T_new)) :
                        Set (Fin T_new)).PairwiseDisjoint J_new ∧
                      7 * W.card < 256 * (Finset.univ.biUnion J_new).card ∧
                      ∀ t : Fin T_new,
                        J_new t ⊆ C_star ∧ H.IsIndepSet ((J_new t) : Set (Fin m)) ∧
                        (J_new t).card = a / 2 + 1 ∧
                        ∀ j : Fin P_dom.card,
                          (a / 2 + 1) - ((a - 1) / 16) ≤ (J_new t \ Z j).card))) ∨
               (T ^ 2 < 256 * (((Finset.univ : Finset (Fin T)).offDiag).filter
                    (fun p : Fin T × Fin T => ¬ (hardConflictGraph H k J).Adj p.1 p.2)).card ∧
                ∃ (u₀ : Fin T) (x₀ : Fin m) (A_hub : Finset (Fin m)) (S_good : Finset (Fin T))
                  (B_sub : Fin T → Finset (Fin m)),
                  x₀ ∈ J u₀ ∧ A_hub ⊆ J u₀ ∧ u₀ ∉ S_good ∧
                  (c_c4 / 2) * (k : ℝ) ≤ (A_hub.card : ℝ) ∧
                  (c_c4 / 256) * (T : ℝ) < (S_good.card : ℝ) ∧
                  (∀ v ∈ S_good, ¬ (hardConflictGraph H k J).Adj u₀ v ∧
                    B_sub v ⊆ J v ∧ (B_sub v).Nonempty ∧
                    c_c4 * (k : ℝ) ≤ ((B_sub v).card : ℝ) ∧
                    B_sub v ⊆ W.filter (fun w => H.Adj x₀ w)) ∧
                  (c_c4 ^ (2 : ℕ) / 256) * ((T * k : ℕ) : ℝ) < ((S_good.biUnion B_sub).card : ℝ) ∧
                  1 + subCliqueNum H (S_good.biUnion B_sub) ≤ subCliqueNum H W ∧
                  15 * a < 16 * subIndepNum H (W.filter (fun w => H.Adj x₀ w)))))) →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
              2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
              IsCompleteBlockade H D' ∧
              (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
            (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
              (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
                (Z.card : ℝ) ^ c * (a : ℝ) ^ E)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  have hM₁_256 : 256 ≤ M₁ := by omega
  refine hasErdosHajnalProperty_cycleGraph_six_of_radiusTwoBfs_and_hubPersistence_closure
    hK (K₀ := K₀) (M₁ := M₁) hK₀ hM₁_256 hc_pos hc_le hKc_le2 hE_drop hE_pure hE_hub ?_
  intro _δ _c_c4 m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ hW_ind hW_act hloc_pure _k D_star T P_star S_star J
    hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
    hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 hdich22
  have hW64 : 64 ≤ W.card := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2c_le_E : 2 * c ≤ E := by
    have h4_le_K₀ : (4 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 4 ≤ K₀)
    have hlog4 : 2 * Real.log 2 ≤ Real.log (K₀ : ℝ) := by
      have heq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have h1 : Real.log 4 = 2 * Real.log 2 := by rw [heq, Real.log_pow]; norm_num
      rw [← h1]
      exact Real.log_le_log (by norm_num) h4_le_K₀
    calc 2 * c = (c * (2 * Real.log 2)) / Real.log 2 := by
          field_simp [hlog2_pos.ne']
      _ ≤ (c * Real.log (K₀ : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4 hc_pos.le) hlog2_pos.le
      _ ≤ E := hE_pure
  by_cases h512 : 512 * D_star ≤ W.card
  · -- Regime I (`512 * D_star ≤ W.card`): run Co-Sparse Dual `Hᶜ`-BFS on `P_star`!
    rcases coSparse_completePair_or_dualBfs_cliqueDomination H hW64 hPW hP_half hEnon_P h512 with
      ⟨A, B, hAP, hBP, hA32, hB32, hcomp32⟩ |
      ⟨U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_nondeg, hC_comp,
        htwo_co, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl⟩
    · exfalso
      exact hloc_pure ⟨A, B, hAP.trans hPW, hBP.trans hPW,
        hA32.trans (Nat.mul_le_mul_right A.card (by omega : 32 ≤ K₀)),
        hB32.trans (Nat.mul_le_mul_right B.card (by omega : 32 ≤ K₀)),
        Or.inl hcomp32⟩
    · rcases coSparse_dualBfs_completePair_or_clique_or_coRadiusThree H
          hW_lt_4U h7_8 hC_le_cl (k_b := 16) (by decide) with
        ⟨A, B, hAU, hBU, hA64, hB64, hcomp64⟩ | h112_cl | ⟨h15_16_B3, ht_lock⟩
      · exfalso
        exact hloc_pure ⟨A, B, (hAU.trans hU_P).trans hPW, (hBU.trans hU_P).trans hPW,
          hA64.trans (Nat.mul_le_mul_right A.card hK₀),
          hB64.trans (Nat.mul_le_mul_right B.card hK₀),
          Or.inl hcomp64⟩
      · have h14_cl : 14 < subCliqueNum H W := by omega
        exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8,
            hU_nondeg, hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1,
            hC_cov2, hC_le_cl, Or.inl h14_cl⟩)
      · obtain ⟨t_co, ht2, _, h8Bt1, h8out, h3_4⟩ := htwo_co r_star (hP_C hr_P)
        have ht23 := ht_lock t_co ht2 h8Bt1
        exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8,
            hU_nondeg, hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1,
            hC_cov2, hC_le_cl, Or.inr ⟨h15_16_B3, t_co, ht23, h8Bt1, h8out, h3_4⟩⟩)
  · -- Regime II (`W.card < 512 * D_star`): automatic `L_512` supersaturation + radius-`3` BFS lock!
    push Not at h512
    let a := subIndepNum H W
    have ha_pos : 1 ≤ a := by dsimp only [a]; omega
    have ha_ge2 : 2 ≤ a := by dsimp only [a]; omega
    obtain ⟨_, h2a_lt, h4a2S_lt⟩ :=
      activeNode_constDensity512_auto_thresholds hc_pos h2c_le_E ha_pos hM₁ hW_act hSW h512
    have hsup1 := constDensity512_auto_supersaturated_dichotomy_of_inducedFree_cycleGraph_six
      hfree hc_pos h2c_le_E hM₁ ha_ge2 (le_refl a) hW_act hSW hS_half hS_min h512
    have hsup2 := constDensity512_completePair_or_drop_of_inducedFree_cycleGraph_six
      hfree ha_pos (le_refl a) hSW hS_half hS_min h2a_lt.le h4a2S_lt.le h512
    rcases hdich22 with
      ⟨U', C_star, P_dom, r_star, hC_U', hU'_J, hW_lt_8U, h7_8, hU'_deg, hC_anti,
        htwo_pr, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1, hC_cov2, hC_le_a⟩ |
      hbranchB
    · have hJW : ∀ t : Fin T, J t ⊆ W := fun t => (hJ_props t).1.trans hPW
      have hU'_W : U' ⊆ W := hU'_J.trans (Finset.biUnion_subset.mpr (fun t _ => hJW t))
      rcases bfs_giant_radiusThreeLock_or_outerDrop_or_crossTwoBall_packing H
          hW64 hU'_W hC_U' hW_lt_8U h7_8 ha_pos htwo_pr hP_C hP_ge1 hC_cov2 with
        ⟨Y, hYU', hY_ne, hW64Y, hY_drop16⟩ |
        hr3_lock |
        ⟨U'', hU''_C, hU''_ne, h7W_128, hU''_drop2⟩ |
        hcross_pack
      · -- Outer `(15 / 16)`-drop on `Y` (`W.card < 64 * Y.card`) closes active potential!
        right; right
        have hYW : Y ⊆ W := hYU'.trans hU'_W
        have hY_lt_W : Y.card < W.card := by
          refine lt_of_le_of_ne (Finset.card_le_card hYW) (fun heq => ?_)
          have hY_eq_W : Y = W := Finset.eq_of_subset_of_card_le hYW heq.ge
          rw [hY_eq_W] at hY_drop16
          omega
        let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
        have hlog_neg : Real.log (15 / 16 : ℝ) < 0 :=
          Real.log_neg (by norm_num) (by norm_num)
        have hE_64 : (c * Real.log (1 / (1 / 64 : ℝ))) / (- Real.log (15 / 16)) ≤ E := by
          have h64_le : (1 / (1 / 64 : ℝ)) ≤ 1024 / c_c4 ^ (2 : ℕ) := by
            dsimp only [c_c4]; norm_num
          have hlog_le : Real.log (1 / (1 / 64 : ℝ)) ≤ Real.log (1024 / c_c4 ^ (2 : ℕ)) :=
            Real.log_le_log (by norm_num) h64_le
          calc (c * Real.log (1 / (1 / 64 : ℝ))) / (- Real.log (15 / 16))
              ≤ (c * Real.log (1024 / c_c4 ^ (2 : ℕ))) / (- Real.log (15 / 16)) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_le hc_pos.le) (neg_pos.mpr hlog_neg).le
            _ ≤ E := hE_hub
        have hY_big_r : (1 / 64 : ℝ) * (W.card : ℝ) ≤ (Y.card : ℝ) := by
          have : (W.card : ℝ) ≤ 64 * (Y.card : ℝ) := by exact_mod_cast hW64Y.le
          linarith
        have hY_drop_r : (subIndepNum H Y : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum H W : ℝ) := by
          have : (16 : ℝ) * (subIndepNum H Y : ℝ) ≤ 15 * (subIndepNum H W : ℝ) := by
            exact_mod_cast hY_drop16
          linarith
        exact ⟨Y, hYW, hY_ne, hY_lt_W,
          linearSlice_mulIndepDrop_closes_scaleFree_potential H hc_pos
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_64 hY_big_r hY_drop_r⟩
      · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inr ⟨h512, h2a_lt, h4a2S_lt, hsup1, hsup2,
            Or.inl ⟨U', C_star, P_dom, r_star, hC_U', hU'_J, hW_lt_8U, h7_8, hU'_deg,
              hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1, hC_cov2, hC_le_a,
              Or.inl hr3_lock⟩⟩)
      · -- Giant-component `(1 / 2)`-drop on `U''` (`7 * W.card < 128 * U''.card`) closes potential!
        right; right
        have hU''_W : U'' ⊆ W := (hU''_C.trans hC_U').trans hU'_W
        have hU''_lt_W : U''.card < W.card := by
          refine lt_of_le_of_ne (Finset.card_le_card hU''_W) (fun heq => ?_)
          have h_eq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W heq.ge
          rw [h_eq] at hU''_drop2
          omega
        have hE_128_7 : (c * Real.log (1 / (7 / 128 : ℝ))) / (- Real.log (1 / 2)) ≤ E := by
          have hneg_log : - Real.log (1 / 2 : ℝ) = Real.log 2 := by
            rw [one_div, Real.log_inv, neg_neg]
          rw [hneg_log]
          have hle_K₀ : (1 / (7 / 128 : ℝ)) ≤ (K₀ : ℝ) := by
            have h64 : (64 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
            linarith
          have hlog_le : Real.log (1 / (7 / 128 : ℝ)) ≤ Real.log (K₀ : ℝ) :=
            Real.log_le_log (by norm_num) hle_K₀
          calc (c * Real.log (1 / (7 / 128 : ℝ))) / Real.log 2
              ≤ (c * Real.log (K₀ : ℝ)) / Real.log 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_le hc_pos.le) hlog2_pos.le
            _ ≤ E := hE_pure
        have hU''_big_r : (7 / 128 : ℝ) * (W.card : ℝ) ≤ (U''.card : ℝ) := by
          have : (7 : ℝ) * (W.card : ℝ) ≤ 128 * (U''.card : ℝ) := by exact_mod_cast h7W_128.le
          linarith
        have hU''_drop_r : (subIndepNum H U'' : ℝ) ≤ (1 / 2 : ℝ) * (subIndepNum H W : ℝ) := by
          have : (2 : ℝ) * (subIndepNum H U'' : ℝ) ≤ (subIndepNum H W : ℝ) := by
            exact_mod_cast hU''_drop2
          linarith
        exact ⟨U'', hU''_W, hU''_ne, hU''_lt_W,
          linearSlice_mulIndepDrop_closes_scaleFree_potential H hc_pos
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_128_7 hU''_big_r hU''_drop_r⟩
      · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inr ⟨h512, h2a_lt, h4a2S_lt, hsup1, hsup2,
            Or.inl ⟨U', C_star, P_dom, r_star, hC_U', hU'_J, hW_lt_8U, h7_8, hU'_deg,
              hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1, hC_cov2, hC_le_a,
              Or.inr hcross_pack⟩⟩)
    · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
        W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
        hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
        hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
        (Or.inr ⟨h512, h2a_lt, h4a2S_lt, hsup1, hsup2, Or.inr hbranchB⟩)

end ClassicalCoSparseLockSection

/-! ### Concrete Non-Vacuity Witness on `Fin 16`: Co-Connected Co-Ring `(C_8[K_2])ᶜ` (`6 × 6` Dual-BFS Complete Pair) -/

private def near8 (a b : Fin 8) : Prop :=
  a = b ∨ (a.1 + 1) % 8 = b.1 ∨ (b.1 + 1) % 8 = a.1

private instance instDecidableNear8 : DecidableRel near8 :=
  fun a b => by change Decidable (a = b ∨ (a.1 + 1) % 8 = b.1 ∨ (b.1 + 1) % 8 = a.1); infer_instance

private def next8 (t : Fin 8) : Fin 8 :=
  ⟨(t.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩

private def coRing16Graph : SimpleGraph (Fin 16) where
  Adj x y := ¬ near8 ⟨x.1 / 2, by omega⟩ ⟨y.1 / 2, by omega⟩
  symm := ⟨fun _ _ h h' => h (by rcases h' with h1 | h2 | h3; exacts [Or.inl h1.symm, Or.inr (Or.inr h2), Or.inr (Or.inl h3)])⟩
  loopless := ⟨fun _ h => h (Or.inl rfl)⟩

private instance instDecidableCoRing16Adj : DecidableRel coRing16Graph.Adj :=
  fun x y => by change Decidable (¬ near8 ⟨x.1 / 2, by omega⟩ ⟨y.1 / 2, by omega⟩); infer_instance

private theorem near8_triple_consecutive :
    ∀ x y z : Fin 8, near8 x y → near8 y z → near8 x z →
      ∃ t : Fin 8, (x = t ∨ x = next8 t) ∧ (y = t ∨ y = next8 t) ∧ (z = t ∨ z = next8 t) := by
  decide

private theorem no_c6_hom_to_coRing8 :
    ∀ (t s : Fin 8) (b0 b2 b4 b1 b3 b5 : Bool),
      let b : Fin 6 → Fin 8 := fun i =>
        if i = 0 then (if b0 then next8 t else t)
        else if i = 1 then (if b1 then next8 s else s)
        else if i = 2 then (if b2 then next8 t else t)
        else if i = 3 then (if b3 then next8 s else s)
        else if i = 4 then (if b4 then next8 t else t)
        else (if b5 then next8 s else s)
      ¬ (∀ i j : Fin 6, i ≠ j → ((cycleGraph 6).Adj i j ↔ ¬ near8 (b i) (b j))) := by
  decide

private theorem coRing16_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) coRing16Graph := by
  refine ⟨fun emb => ?_⟩
  let f : Fin 6 → Fin 8 := fun i => ⟨(emb i).1 / 2, by have := (emb i).2; omega⟩
  have hiff : ∀ i j : Fin 6, i ≠ j → ((cycleGraph 6).Adj i j ↔ ¬ near8 (f i) (f j)) := by
    intro i j _
    exact emb.map_rel_iff.symm
  have hn02 : near8 (f 0) (f 2) :=
    not_not.mp (mt (hiff 0 2 (by decide)).mpr (by decide : ¬ (cycleGraph 6).Adj 0 2))
  have hn24 : near8 (f 2) (f 4) :=
    not_not.mp (mt (hiff 2 4 (by decide)).mpr (by decide : ¬ (cycleGraph 6).Adj 2 4))
  have hn04 : near8 (f 0) (f 4) :=
    not_not.mp (mt (hiff 0 4 (by decide)).mpr (by decide : ¬ (cycleGraph 6).Adj 0 4))
  have hn13 : near8 (f 1) (f 3) :=
    not_not.mp (mt (hiff 1 3 (by decide)).mpr (by decide : ¬ (cycleGraph 6).Adj 1 3))
  have hn35 : near8 (f 3) (f 5) :=
    not_not.mp (mt (hiff 3 5 (by decide)).mpr (by decide : ¬ (cycleGraph 6).Adj 3 5))
  have hn15 : near8 (f 1) (f 5) :=
    not_not.mp (mt (hiff 1 5 (by decide)).mpr (by decide : ¬ (cycleGraph 6).Adj 1 5))
  obtain ⟨t, ht0, ht2, ht4⟩ := near8_triple_consecutive (f 0) (f 2) (f 4) hn02 hn24 hn04
  obtain ⟨s, hs1, hs3, hs5⟩ := near8_triple_consecutive (f 1) (f 3) (f 5) hn13 hn35 hn15
  let b0 : Bool := decide (f 0 ≠ t)
  let b2 : Bool := decide (f 2 ≠ t)
  let b4 : Bool := decide (f 4 ≠ t)
  let b1 : Bool := decide (f 1 ≠ s)
  let b3 : Bool := decide (f 3 ≠ s)
  let b5 : Bool := decide (f 5 ≠ s)
  have hsel : ∀ (x u : Fin 8), (x = u ∨ x = next8 u) →
      (if decide (x ≠ u) then next8 u else u) = x := by
    rintro x u (rfl | rfl)
    · simp
    · by_cases h : next8 u = u
      · simp [h]
      · simp [h]
  refine no_c6_hom_to_coRing8 t s b0 b2 b4 b1 b3 b5 ?_
  intro i j hij
  have heq_f : ∀ k : Fin 6,
      (if k = 0 then (if b0 then next8 t else t)
       else if k = 1 then (if b1 then next8 s else s)
       else if k = 2 then (if b2 then next8 t else t)
       else if k = 3 then (if b3 then next8 s else s)
       else if k = 4 then (if b4 then next8 t else t)
       else (if b5 then next8 s else s)) = f k := by
    intro k
    fin_cases k
    · simpa [b0] using hsel (f 0) t ht0
    · simpa [b1] using hsel (f 1) s hs1
    · simpa [b2] using hsel (f 2) t ht2
    · simpa [b3] using hsel (f 3) s hs3
    · simpa [b4] using hsel (f 4) t ht4
    · simpa [b5] using hsel (f 5) s hs5
  dsimp only
  rw [heq_f i, heq_f j]
  exact hiff i j hij

/-- **Co-Sparse Dual-BFS Non-Vacuity Witness on `Fin 16` (`(C_8[K_2])ᶜ`)**:
Certifies a `16`-vertex `InducedFree (cycleGraph 6)` graph `G = (C_8[K_2])ᶜ` whose complement `Gᶜ`
is `5`-regular and connected (`iteratedBall Gᶜ univ {0} 16 = univ`, `subCliqueNum G univ = 4`,
`subIndepNum G univ = 4`), while the dual `Gᶜ`-BFS shell cut `(B_1^{Gᶜ}({0}), univ \ B_2^{Gᶜ}({0}))`
extracts an **exact `6 × 6` complete pair** `IsCompletePair G A B`! -/
theorem coRing16_dualBfs_satisfiability_witness :
    ∃ (G : SimpleGraph (Fin 16)) (_ : DecidableRel G.Adj),
      InducedFree (cycleGraph 6) G ∧
      (∀ u : Fin 16, (Finset.univ.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card = 5) ∧
      iteratedBall Gᶜ Finset.univ {0} 16 = Finset.univ ∧
      (iteratedBall Gᶜ Finset.univ {0} 1).card = 6 ∧
      (Finset.univ \ iteratedBall Gᶜ Finset.univ {0} 2).card = 6 ∧
      IsCompletePair G (iteratedBall Gᶜ Finset.univ {0} 1)
        (Finset.univ \ iteratedBall Gᶜ Finset.univ {0} 2) := by
  refine ⟨coRing16Graph, instDecidableCoRing16Adj, coRing16_inducedFree_cycleGraph_six,
    by decide, by decide, by decide, by decide, ?_⟩
  exact (isAnticompletePair_compl_iff coRing16Graph _ _).mp
    (isAnticompletePair_iteratedBall_sdiff_succ coRing16Graphᶜ Finset.univ {0} 1)

end TruthMines.ErdosHajnal
