/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6CoSparseBfsAndRadiusThreeLock

/-!
# Primal/Dual Radius-`3` BFS Shell `C_6` Obstructions, Unbounded-Depth Hub Pivoting, and `c_{c4}`-Free Master Closure for Single-Forbidden `C_6`

This module analyzes the internal structure of the radius-`3` locked BFS shells (`t ∈ {2, 3}`) in
both `G` and `Gᶜ` established in `C6CoSparseBfsAndRadiusThreeLock.lean`, removes the `1 ≤ c_{c4}^s k`
depth cap on iterated hub-cluster pinning, and eliminates the `10^{24}` four-block constant from the
master potential exponent `E`:

1. **Primal `L_1 - L_2 - L_3` Sperner Incomparability Adjacency & Dual `L_1^{Gᶜ} - L_2^{Gᶜ} - L_3^{Gᶜ}`
   Superadditive Clique / `3`-Prism Shell Obstructions**
   (`layerOneNbrs`,
   `bfs_layerTwo_incomparable_nbrs_adj_of_inducedFree_cycleGraph_six`,
   `isCompleteBlockade_bfsLayerTwo_spernerAntichain_of_inducedFree_cycleGraph_six`,
   `subCliqueNum_add_le_of_isCompletePair`,
   `coBfs_layerOne_outerTwo_cliqueSplit`,
   `coBfs_layerOne_two_three_no_prism_matching_of_inducedFree_cycleGraph_six`):
   * Around any BFS root `r₀ ∈ U`, any `k`-independent probe `I : Fin k → V` inside `L_1(r₀)`, and
     any vertex `q ∈ U \ B_2({r₀})` (in particular any `q ∈ L_3(r₀)`), any two `q`-neighbors
     `z₁, z₂ ∈ L_2(r₀)` whose `I`-neighborhoods `layerOneNbrs G I z` are `⊆`-incomparable must be
     adjacent in `G` (avoiding the induced `C_6` `(r₀, I i₁, z₁, q, z₂, I i₂)`). Hence every Sperner
     antichain of `I`-neighborhood fibers in `L_2(r₀) ∩ N_G(q)` forms an exact complete blockade
     `IsCompleteBlockade G`.
   * Dually, around any co-BFS root `r_star ∈ U_co` in `Gᶜ`, `B_1^{Gᶜ}({r_star})` and
     `U_co \ B_2^{Gᶜ}({r_star})` (`⊇ L_3^{Gᶜ}({r_star})`) form an exact `G`-complete pair forcing
     `subCliqueNum G (B_1^{Gᶜ}({r_star})) + subCliqueNum G (U_co \ B_2^{Gᶜ}({r_star})) ≤ subCliqueNum G U_co`,
     and across `(L_1^{Gᶜ}, L_2^{Gᶜ}, L_3^{Gᶜ})` no two `G`-independent triples `{u₀, u₁, u₂}` and
     `{z₀, q₁, q₂}` (`u₀ ∈ L_1^{Gᶜ}`, `u₁, u₂, z₀ ∈ L_2^{Gᶜ}`, `q₁, q₂ ∈ L_3^{Gᶜ}`, `u₀ ≁_G z₀`,
     `z₀ ~_G u₁, u₂`) can have a `2`-matching of `G`-non-edges between `{u₁, u₂}` and `{q₁, q₂}`.
2. **Unbounded-Depth Block Hub-Cluster Pinning and `c_{c4}`-Free `1 / 128` Dense-Pivot vs. Sparse-Core
   Iteration**
   (`unbounded_blockHubPinning_clique_or_sparseCore_of_inducedFree_cycleGraph_six`,
   `exists_highDeg_pivot_of_dense_orderedEdges`,
   `iterated_densePivot_clique_or_sparseCore`):
   * Removes the `1 ≤ c_{c4} ^ s * k` depth restriction from Module 22's
     `iterated_hubPinning_clique_or_sparseCore_of_inducedFree_cycleGraph_six` (since `0 < c_{c4} * k`
     gives `1 ≤ ⌈c_{c4} * k⌉` for all `1 ≤ k`, allowing `k_i = 1` singleton stabilization for
     arbitrary depth `s` subject only to `1 ≤ (c_{c4} / 256) ^ s * T`).
   * Establishes a direct `c_{c4}`-free `s`-step vertex-level pivot engine: for any `s` with
     `128 ^ s ≤ W₀.card`, either `s` nested `> 1 / 128` degree pivots produce `s + 1 ≤ subCliqueNum G W₀`
     (`W₀.card < 128 ^ s * U_s.card`), or some depth `i < s` isolates a genuinely `1 / 128`-`G`-sparse
     common-neighborhood core `128 * E_G(U_i) ≤ U_i.card ^ 2` (`W₀.card < 128 ^ i * U_i.card`),
     improving per-step shrinkage by `4 × 10^{49}×` over `(c_{c4}^2 / 256)`.
3. **`c_{c4}`-Free Master `512`-Boundary Closure (`K₀ ≥ 32`, `E ≥ c log 128 / (-log(15/16))`) and
   `Fin 8` Sperner Shell Witness**
   (`direct_sparseGraph_anticompletePair_or_radiusThreeLock_or_rebuilding`,
   `hasErdosHajnalProperty_cycleGraph_six_of_c4Free_coSparse_and_radiusThree_closure`,
   `bfsLayerTwo_sperner_satisfiability_witness`):
   * Eliminates `c_{c4} = 1 / (2 * 10^{24})` completely from the master reduction of
     `HasErdosHajnalProperty (cycleGraph 6)`: lowers `K₀` from `64` to `32`, lowers the `E` threshold
     from `c log(1024 / c_{c4}^2) / (-log(15/16))` to `(c * Real.log 128) / (- Real.log (15 / 16))`,
     sharpens sparse-`H` core retention from `|W| / 8` to `|W| / 2`, and certifies `L_1 - L_2 - L_3`
     Sperner antichain clique formation on `Fin 8`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal
/-! ## Part 1: Primal `L_1 - L_2 - L_3` Sperner Blockades & Dual Co-Shell Clique / `3`-Prism Obstructions -/

/-- The index set of neighbors of `z` inside a `k`-element probe `I : Fin k → V`. -/
def layerOneNbrs {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (I : Fin k → V) (z : V) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => G.Adj z (I i))

@[simp]
theorem mem_layerOneNbrs_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (I : Fin k → V) (z : V) (i : Fin k) :
    i ∈ layerOneNbrs G I z ↔ G.Adj z (I i) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- **Primal BFS `L_1 - L_2 - L_3` Poset Incomparability Adjacency Theorem**:
In any `InducedFree (cycleGraph 6)` graph `G`, let `r₀ ∈ U`, let `I : Fin k → V` be a pairwise
non-adjacent probe inside `bfsLayer G U {r₀} 1`, and let `q ∈ U \ iteratedBall G U {r₀} 2` (for
instance, any vertex `q ∈ bfsLayer G U {r₀} 3`). Then any two `q`-neighbors
`z₁, z₂ ∈ bfsLayer G U {r₀} 2` whose `I`-neighborhoods `layerOneNbrs G I z₁` and
`layerOneNbrs G I z₂` are `⊆`-incomparable **must be adjacent in `G`**. -/
theorem bfs_layerTwo_incomparable_nbrs_adj_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} {r₀ q : V} (hr₀ : r₀ ∈ U)
    (hq : q ∈ U \ iteratedBall G U {r₀} 2)
    {k : ℕ} (I : Fin k → V)
    (hI_L1 : ∀ i : Fin k, I i ∈ bfsLayer G U {r₀} 1)
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j))
    {z₁ z₂ : V} (hz₁ : z₁ ∈ bfsLayer G U {r₀} 2) (hz₂ : z₂ ∈ bfsLayer G U {r₀} 2)
    (hqz₁ : G.Adj q z₁) (hqz₂ : G.Adj q z₂)
    (hnot_12 : ¬ (layerOneNbrs G I z₁ ⊆ layerOneNbrs G I z₂))
    (hnot_21 : ¬ (layerOneNbrs G I z₂ ⊆ layerOneNbrs G I z₁)) :
    G.Adj z₁ z₂ := by
  obtain ⟨i₁, hi₁_1, hi₁_not2⟩ := Finset.not_subset.mp hnot_12
  obtain ⟨i₂, hi₂_2, hi₂_not1⟩ := Finset.not_subset.mp hnot_21
  rw [mem_layerOneNbrs_iff] at hi₁_1 hi₁_not2 hi₂_2 hi₂_not1
  have hne : i₁ ≠ i₂ := fun h => hi₂_not1 (h ▸ hi₁_1)
  by_contra hnot_z
  exact bfs_layerTwo_no_external_twoBridge_of_inducedFree_cycleGraph_six
    hfree hr₀ (hI_L1 i₁) (hI_L1 i₂) (hI_ind i₁ i₂ hne) hz₁ hz₂
    hi₁_1.symm (fun h => hi₂_not1 h.symm)
    hi₂_2.symm (fun h => hi₁_not2 h.symm) hnot_z hq ⟨hqz₁, hqz₂⟩

/-- **Sperner Antichain Complete Blockade in `L_2(r₀) ∩ N_G(q)`**:
For any Sperner antichain `S : Fin m → Finset (Fin k)` (`∀ r ≠ s, ¬ (S r ⊆ S s)`), the exact
`I`-neighborhood fibers `{z ∈ bfsLayer G U {r₀} 2 | G.Adj q z ∧ layerOneNbrs G I z = S r}` form an
exact `m`-block complete blockade `IsCompleteBlockade G`. -/
theorem isCompleteBlockade_bfsLayerTwo_spernerAntichain_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U : Finset V} {r₀ q : V} (hr₀ : r₀ ∈ U)
    (hq : q ∈ U \ iteratedBall G U {r₀} 2)
    {k m : ℕ} (I : Fin k → V)
    (hI_L1 : ∀ i : Fin k, I i ∈ bfsLayer G U {r₀} 1)
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j))
    (S : Fin m → Finset (Fin k))
    (hanti : ∀ r s : Fin m, r ≠ s → ¬ (S r ⊆ S s)) :
    let F : Fin m → Finset V := fun r =>
      (bfsLayer G U {r₀} 2).filter (fun z => G.Adj q z ∧ layerOneNbrs G I z = S r)
    IsCompleteBlockade G F := by
  intro F r s hrs
  refine ⟨Finset.disjoint_left.mpr (fun z hzr hzs => ?_), fun z₁ hz₁ z₂ hz₂ => ?_⟩
  · have h1 := (Finset.mem_filter.mp hzr).2.2
    have h2 := (Finset.mem_filter.mp hzs).2.2
    exact hanti r s hrs (by rw [← h1, h2])
  · obtain ⟨hz₁_L2, hqz₁, heq₁⟩ := Finset.mem_filter.mp hz₁
    obtain ⟨hz₂_L2, hqz₂, heq₂⟩ := Finset.mem_filter.mp hz₂
    refine bfs_layerTwo_incomparable_nbrs_adj_of_inducedFree_cycleGraph_six
      hfree hr₀ hq I hI_L1 hI_ind hz₁_L2 hz₂_L2 hqz₁ hqz₂ ?_ ?_
    · rw [heq₁, heq₂]; exact hanti r s hrs
    · rw [heq₂, heq₁]; exact hanti s r hrs.symm

/-- Superadditivity of `subCliqueNum` across a complete pair `(X, Y)` inside `U`:
`subCliqueNum G X + subCliqueNum G Y ≤ subCliqueNum G U`. -/
theorem subCliqueNum_add_le_of_isCompletePair
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {U X Y : Finset V} (hXU : X ⊆ U) (hYU : Y ⊆ U) (hcomp : IsCompletePair G X Y) :
    subCliqueNum G X + subCliqueNum G Y ≤ subCliqueNum G U := by
  let B : Fin 2 → Finset V := fun i => if i = 0 then X else Y
  have hBU : ∀ i : Fin 2, B i ⊆ U := by
    intro i; fin_cases i <;> simp [B, hXU, hYU]
  have hB_comp : IsCompleteBlockade G B := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [B] using hcomp
    · dsimp only [B]
      exact ⟨hcomp.1.symm, fun y hy x hx => (hcomp.2 x hx y hy).symm⟩
    · exact (hij rfl).elim
  have hsum := sum_subCliqueNum_le_of_isCompleteBlockade hBU hB_comp
  simpa [B, Fin.sum_univ_two] using hsum

/-- **Dual Co-BFS `B_1^{Gᶜ}` vs. `U_co \ B_2^{Gᶜ}` Complete Pair & Superadditive Clique Split**:
Around any root `r_star ∈ U_co` in the complement `Gᶜ`, `iteratedBall Gᶜ U_co {r_star} 1` and
`U_co \ iteratedBall Gᶜ U_co {r_star} 2` (which contains `L_3^{Gᶜ}(r_star) ∪ L_4^{Gᶜ}(r_star)`) form
an **exact `G`-complete pair**, forcing
`subCliqueNum G (iteratedBall Gᶜ U_co {r_star} 1) + subCliqueNum G (U_co \ iteratedBall Gᶜ U_co {r_star} 2) ≤ subCliqueNum G U_co`
and `subIndepNum G (bfsLayer Gᶜ U_co {r_star} 1) + 1 ≤ subIndepNum G U_co`. -/
theorem coBfs_layerOne_outerTwo_cliqueSplit
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U_co : Finset V} {r_star : V} (hr : r_star ∈ U_co) :
    IsCompletePair G (iteratedBall Gᶜ U_co {r_star} 1)
      (U_co \ iteratedBall Gᶜ U_co {r_star} 2) ∧
    subCliqueNum G (iteratedBall Gᶜ U_co {r_star} 1) +
      subCliqueNum G (U_co \ iteratedBall Gᶜ U_co {r_star} 2) ≤ subCliqueNum G U_co ∧
    subIndepNum G (bfsLayer Gᶜ U_co {r_star} 1) + 1 ≤ subIndepNum G U_co := by
  have hcomp : IsCompletePair G (iteratedBall Gᶜ U_co {r_star} 1)
      (U_co \ iteratedBall Gᶜ U_co {r_star} 2) :=
    (isAnticompletePair_compl_iff G _ _).mp
      (isAnticompletePair_iteratedBall_sdiff_succ Gᶜ U_co {r_star} 1)
  have hcl := subCliqueNum_add_le_of_isCompletePair G
    (iteratedBall_subset Gᶜ U_co {r_star} 1) Finset.sdiff_subset hcomp
  -- `bfsLayer Gᶜ U_co {r_star} 1 = B_1^{Gᶜ} \ B_0^{Gᶜ} ⊆ M_{U_co}(r_star)`
  have hL1_sub_M : bfsLayer Gᶜ U_co {r_star} 1 ⊆
      U_co.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w) := by
    intro w hw
    obtain ⟨hwB1, hw_not0⟩ := Finset.mem_sdiff.mp hw
    have hw_ne : w ≠ r_star := by
      intro heq
      exact hw_not0 ((mem_iteratedBall_zero_singleton_iff Gᶜ hr).mpr heq)
    obtain ⟨hwU, h_eq | hadj_co⟩ := (mem_iteratedBall_one_singleton_iff Gᶜ hr).mp hwB1
    · exact (hw_ne h_eq).elim
    · exact Finset.mem_filter.mpr ⟨hwU, hadj_co.1, hadj_co.2⟩
  have hanti_r : IsAnticompletePair G ({r_star} : Finset V) (bfsLayer Gᶜ U_co {r_star} 1) := by
    refine ⟨Finset.disjoint_singleton_left.mpr (fun hmem => ?_), fun x hx w hw => ?_⟩
    · exact (Finset.mem_filter.mp (hL1_sub_M hmem)).2.1 rfl
    · rw [Finset.mem_singleton.mp hx]
      exact (Finset.mem_filter.mp (hL1_sub_M hw)).2.2
  have hind : subIndepNum G (bfsLayer Gᶜ U_co {r_star} 1) + 1 ≤ subIndepNum G U_co := by
    have h1 := subIndepNum_add_le_of_isAnticompletePair G
      (Finset.singleton_subset_iff.mpr hr) (bfsLayer_subset Gᶜ U_co {r_star} 1) hanti_r
    have hr1 : 1 ≤ subIndepNum G ({r_star} : Finset V) :=
      one_le_subIndepNum (Finset.singleton_nonempty r_star)
    omega
  exact ⟨hcomp, hcl, hind⟩

/-- **Dual Co-BFS `L_1^{Gᶜ} - L_2^{Gᶜ} - L_3^{Gᶜ}` `3`-Prism Shell Obstruction**:
In any `InducedFree (cycleGraph 6)` graph `G` (`3`-prism-free `Gᶜ`), across consecutive co-BFS
shells `u₀ ∈ bfsLayer Gᶜ U_co {r_star} 1`, `u₁, u₂, z₀ ∈ bfsLayer Gᶜ U_co {r_star} 2`, and
`q₁, q₂ ∈ bfsLayer Gᶜ U_co {r_star} 3`, if `{u₀, u₁, u₂}` and `{z₀, q₁, q₂}` are `G`-independent
triples (`Gᶜ`-triangles) with `¬ G.Adj u₀ z₀`, `G.Adj z₀ u₁`, and `G.Adj z₀ u₂`, then `(u₁, u₂)`
cannot have an induced `2K_2` of `G`-non-edges to `(q₁, q₂)` (`¬ G.Adj u₁ q₁`, `¬ G.Adj u₂ q₂`,
`G.Adj u₁ q₂`, `G.Adj u₂ q₁`). -/
theorem coBfs_layerOne_two_three_no_prism_matching_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U_co : Finset V} {r_star u₀ u₁ u₂ z₀ q₁ q₂ : V}
    (hu₀ : u₀ ∈ bfsLayer Gᶜ U_co {r_star} 1)
    (_hu₁ : u₁ ∈ bfsLayer Gᶜ U_co {r_star} 2)
    (_hu₂ : u₂ ∈ bfsLayer Gᶜ U_co {r_star} 2)
    (_hz₀ : z₀ ∈ bfsLayer Gᶜ U_co {r_star} 2)
    (hq₁ : q₁ ∈ bfsLayer Gᶜ U_co {r_star} 3)
    (hq₂ : q₂ ∈ bfsLayer Gᶜ U_co {r_star} 3)
    (h_u01 : ¬ G.Adj u₀ u₁) (h_u02 : ¬ G.Adj u₀ u₂) (h_u12 : ¬ G.Adj u₁ u₂)
    (h_zq1 : ¬ G.Adj z₀ q₁) (h_zq2 : ¬ G.Adj z₀ q₂) (h_q12 : ¬ G.Adj q₁ q₂)
    (h_u0z : ¬ G.Adj u₀ z₀) (h_zu1 : G.Adj z₀ u₁) (h_zu2 : G.Adj z₀ u₂) :
    ¬ (¬ G.Adj u₁ q₁ ∧ ¬ G.Adj u₂ q₂ ∧ G.Adj u₁ q₂ ∧ G.Adj u₂ q₁) := by
  rintro ⟨h_u1q1, h_u2q2, h_u1q2, h_u2q1⟩
  have hnot_co1 : ¬ Gᶜ.Adj u₀ q₁ :=
    not_adj_of_bfsLayer_gap Gᶜ (i := 1) (j := 3) (by decide) hu₀ hq₁
  have hnot_co2 : ¬ Gᶜ.Adj u₀ q₂ :=
    not_adj_of_bfsLayer_gap Gᶜ (i := 1) (j := 3) (by decide) hu₀ hq₂
  have hne_u0_q1 : u₀ ≠ q₁ := by
    intro heq
    rw [heq] at hu₀
    have hB1 : q₁ ∈ iteratedBall Gᶜ U_co {r_star} 1 := bfsLayer_subset_iteratedBall Gᶜ _ _ 1 hu₀
    have hB2 : q₁ ∈ iteratedBall Gᶜ U_co {r_star} 2 :=
      iteratedBall_mono Gᶜ U_co {r_star} (by decide : 1 ≤ 2) hB1
    exact (Finset.mem_sdiff.mp hq₁).2 hB2
  have hne_u0_q2 : u₀ ≠ q₂ := by
    intro heq
    rw [heq] at hu₀
    have hB1 : q₂ ∈ iteratedBall Gᶜ U_co {r_star} 1 := bfsLayer_subset_iteratedBall Gᶜ _ _ 1 hu₀
    have hB2 : q₂ ∈ iteratedBall Gᶜ U_co {r_star} 2 :=
      iteratedBall_mono Gᶜ U_co {r_star} (by decide : 1 ≤ 2) hB1
    exact (Finset.mem_sdiff.mp hq₂).2 hB2
  have h_u0q1 : G.Adj u₀ q₁ := by
    by_contra hnot
    exact hnot_co1 ⟨hne_u0_q1, hnot⟩
  have h_u0q2 : G.Adj u₀ q₂ := by
    by_contra hnot
    exact hnot_co2 ⟨hne_u0_q2, hnot⟩
  -- Induced `C_6` in `G` is `(u₀, q₁, u₂, z₀, u₁, q₂)`!
  exact not_inducedCycleSix_of_inducedFree_cycleGraph_six hfree
    h_u0q1 h_u2q1.symm h_zu2.symm h_zu1 h_u1q2 h_u0q2.symm
    h_u02 h_u0z h_u01 (fun h => h_zq1 h.symm) (fun h => h_u1q1 h.symm) h_q12
    (fun h => h_u12 h.symm) h_u2q2 h_zq2
/-! ## Part 2: Unbounded-Depth Block Hub Pinning & `c_{c4}`-Free `1 / 128` Dense-Pivot Iteration -/

section ClassicalUnboundedHubSection

open Classical

/-- **Unbounded-Depth Iterated Block Hub-Cluster Pinning (Removing the `1 ≤ c_{c4}^s * k` Cap)**:
Eliminates the `1 ≤ c_{c4} ^ s * (k : ℝ)` depth barrier of Module 22's
`iterated_hubPinning_clique_or_sparseCore_of_inducedFree_cycleGraph_six`: because
`1 ≤ Nat.ceil (c_{c4} * (k : ℝ))` holds unconditionally for **all** `1 ≤ k` (stabilizing at
singleton blocks `k_i = 1` once `c_{c4} * k_i ≤ 1`), iterating positive-density `(hardConflictGraph)ᶜ`
hub pinning across **arbitrary** depth `s : ℕ` subject **only** to `1 ≤ (c_{c4} / 256) ^ s * (T : ℝ)`
and `1 ≤ k` proves **either**:
1. **`(s + 1)`-Clique Extension in `W₀`**:
   `∃ U_s ⊆ W₀, U_s.Nonempty ∧ (c_c4 / 256) ^ s * (T : ℝ) ≤ (U_s.card : ℝ) ∧ s + subCliqueNum G U_s ≤ subCliqueNum G W₀ ∧ s + 1 ≤ subCliqueNum G W₀`, **or**
2. **`1 / 128`-`G`-Sparse Sub-Bundle at Depth `i < s`**:
   `∃ (i T_i k_i : ℕ) (J_i : Fin T_i → Finset V), i < s ∧ 1 ≤ T_i ∧ 1 ≤ k_i ∧ (c_c4 / 256) ^ i * (T : ℝ) ≤ (T_i : ℝ) ∧ 128 * E_G(Finset.univ.biUnion J_i) ≤ (Finset.univ.biUnion J_i).card ^ 2`. -/
theorem unbounded_blockHubPinning_clique_or_sparseCore_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    (s : ℕ) :
    let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
    ∀ {W₀ : Finset V} {T k : ℕ} (J : Fin T → Finset V),
      (∀ t : Fin T, J t ⊆ W₀) →
      ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J →
      (∀ t : Fin T, G.IsIndepSet ((J t) : Set V)) →
      (∀ t : Fin T, (J t).card = k) →
      1 ≤ k →
      1 ≤ (c_c4 / 256) ^ s * (T : ℝ) →
      (∃ U_s ⊆ W₀, U_s.Nonempty ∧
        (c_c4 / 256) ^ s * (T : ℝ) ≤ (U_s.card : ℝ) ∧
        s + subCliqueNum G U_s ≤ subCliqueNum G W₀ ∧
        s + 1 ≤ subCliqueNum G W₀) ∨
      (∃ (i T_i k_i : ℕ) (J_i : Fin T_i → Finset V),
        i < s ∧ 1 ≤ T_i ∧ 1 ≤ k_i ∧
        (∀ t : Fin T_i, J_i t ⊆ W₀ ∧ G.IsIndepSet ((J_i t) : Set V) ∧ (J_i t).card = k_i) ∧
        ((Finset.univ : Finset (Fin T_i)) : Set (Fin T_i)).PairwiseDisjoint J_i ∧
        (c_c4 / 256) ^ i * (T : ℝ) ≤ (T_i : ℝ) ∧
        i + subCliqueNum G ((Finset.univ : Finset (Fin T_i)).biUnion J_i) ≤ subCliqueNum G W₀ ∧
        128 * (∑ u ∈ (Finset.univ : Finset (Fin T_i)).biUnion J_i,
          (((Finset.univ : Finset (Fin T_i)).biUnion J_i).filter (fun w => G.Adj u w)).card) ≤
          ((Finset.univ : Finset (Fin T_i)).biUnion J_i).card ^ 2) := by
  intro c_c4
  have hc_pos : 0 < c_c4 := by dsimp only [c_c4]; positivity
  have hγT_le1 : c_c4 / 256 ≤ 1 := by dsimp only [c_c4]; norm_num
  induction s with
  | zero =>
    intro W₀ T k J hJW₀ hdisj _ hJ_card hk_pos hT0
    left
    have hT_pos : 1 ≤ T := by
      have : (1 : ℝ) ≤ (T : ℝ) := by simpa using hT0
      exact_mod_cast this
    let U₀ := (Finset.univ : Finset (Fin T)).biUnion J
    have hU₀_sub : U₀ ⊆ W₀ := Finset.biUnion_subset.mpr (fun t _ => hJW₀ t)
    have hU₀_card : U₀.card = T * k := by
      rw [Finset.card_biUnion hdisj]; simp [hJ_card]
    have hU₀_ne : U₀.Nonempty :=
      Finset.card_pos.mp (by rw [hU₀_card]; exact Nat.mul_pos hT_pos hk_pos)
    have hT_le_Tk : T ≤ U₀.card := by
      rw [hU₀_card]; exact Nat.le_mul_of_pos_right T hk_pos
    have hcl_mono : subCliqueNum G U₀ ≤ subCliqueNum G W₀ := subCliqueNum_mono hU₀_sub
    have hcl1 : 1 ≤ subCliqueNum G U₀ := one_le_subCliqueNum hU₀_ne
    refine ⟨U₀, hU₀_sub, hU₀_ne, ?_, by omega, by omega⟩
    have : (T : ℝ) ≤ (U₀.card : ℝ) := by exact_mod_cast hT_le_Tk
    simpa using this
  | succ s ih =>
    intro W₀ T k J hJW₀ hdisj hJ_ind hJ_card hk_pos hTs
    have hpowT_le1 : (c_c4 / 256) ^ (s + 1) ≤ 1 := pow_le_one₀ (by positivity) hγT_le1
    have hT_pos : 1 ≤ T := by
      have h1 : (1 : ℝ) ≤ 1 * (T : ℝ) :=
        hTs.trans (mul_le_mul_of_nonneg_right hpowT_le1 (Nat.cast_nonneg T))
      rw [one_mul] at h1
      exact_mod_cast h1
    let nonHardP := ((Finset.univ : Finset (Fin T)).offDiag).filter
      (fun p : Fin T × Fin T => ¬ (hardConflictGraph G k J).Adj p.1 p.2)
    by_cases hsp : 256 * nonHardP.card ≤ T ^ 2
    · right
      let U₀ := (Finset.univ : Finset (Fin T)).biUnion J
      have hU₀_sub : U₀ ⊆ W₀ := Finset.biUnion_subset.mpr (fun t _ => hJW₀ t)
      have h128 := orderedEdges_biUnion_le_of_sparse_nonHard hfree hk_pos J hdisj hJ_ind hJ_card hsp
      refine ⟨0, T, k, J, Nat.zero_lt_succ s, hT_pos, hk_pos,
        fun t => ⟨hJW₀ t, hJ_ind t, hJ_card t⟩, hdisj, by simp, ?_, h128⟩
      simpa using subCliqueNum_mono hU₀_sub
    · push Not at hsp
      obtain ⟨u₀, x₀, _A_hub, S_good, B_sub, hx₀J, _, _, _, hSg_gt, hSg_props, _, _⟩ :=
        positiveDensity_nonHard_hub_cluster_pinning_of_inducedFree_cycleGraph_six
          hfree hT_pos hk_pos J hJW₀ hdisj hJ_ind hJ_card hsp
      let T₁ := S_good.card
      let k₁ := Nat.ceil (c_c4 * (k : ℝ))
      have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hk₁_pos : 1 ≤ k₁ := Nat.ceil_pos.mpr (mul_pos hc_pos hk_pos_r)
      have hT₁_ge : (c_c4 / 256) * (T : ℝ) ≤ (T₁ : ℝ) := hSg_gt.le
      have hT₁_step : 1 ≤ (c_c4 / 256) ^ s * (T₁ : ℝ) := by
        calc (1 : ℝ) ≤ (c_c4 / 256) ^ (s + 1) * (T : ℝ) := hTs
          _ = (c_c4 / 256) ^ s * ((c_c4 / 256) * (T : ℝ)) := by rw [pow_succ']; ring
          _ ≤ (c_c4 / 256) ^ s * (T₁ : ℝ) :=
              mul_le_mul_of_nonneg_left hT₁_ge (by positivity)
      let W₁ := W₀.filter (fun w => G.Adj x₀ w)
      have hx₀W₀ : x₀ ∈ W₀ := hJW₀ u₀ hx₀J
      have hW₁_cl : 1 + subCliqueNum G W₁ ≤ subCliqueNum G W₀ := by
        rw [add_comm]
        exact subCliqueNum_neighbors_add_one_le G hx₀W₀
      have hcard_Sg_eq : Fintype.card {v // v ∈ S_good} = T₁ := Fintype.card_coe S_good
      let eS : Fin T₁ ≃ {v // v ∈ S_good} :=
        (finCongr hcard_Sg_eq.symm).trans (Fintype.equivFin {v // v ∈ S_good}).symm
      have hex_trim : ∀ idx : Fin T₁,
          ∃ B' ⊆ B_sub (eS idx).1, B'.card = k₁ := by
        intro idx
        have hBc : c_c4 * (k : ℝ) ≤ ((B_sub (eS idx).1).card : ℝ) :=
          (hSg_props (eS idx).1 (eS idx).2).2.2.2.1
        exact Finset.exists_subset_card_eq (Nat.ceil_le.mpr hBc)
      choose J₁ hJ₁_sub_B hJ₁_card using hex_trim
      have hJ₁_W₁ : ∀ idx : Fin T₁, J₁ idx ⊆ W₁ :=
        fun idx => (hJ₁_sub_B idx).trans (hSg_props (eS idx).1 (eS idx).2).2.2.2.2
      have hJ₁_ind : ∀ idx : Fin T₁, G.IsIndepSet ((J₁ idx) : Set V) := by
        intro idx
        exact (hJ_ind (eS idx).1).mono
          (Finset.coe_subset.mpr ((hJ₁_sub_B idx).trans (hSg_props (eS idx).1 (eS idx).2).2.1))
      have hJ₁_disj : ((Finset.univ : Finset (Fin T₁)) : Set (Fin T₁)).PairwiseDisjoint J₁ := by
        intro idx₁ _ idx₂ _ hne
        have hve : (eS idx₁).1 ≠ (eS idx₂).1 := fun h => hne (eS.injective (Subtype.ext h))
        exact Disjoint.mono
          ((hJ₁_sub_B idx₁).trans (hSg_props (eS idx₁).1 (eS idx₁).2).2.1)
          ((hJ₁_sub_B idx₂).trans (hSg_props (eS idx₂).1 (eS idx₂).2).2.1)
          (hdisj (Finset.mem_univ _) (Finset.mem_univ _) hve)
      rcases ih J₁ hJ₁_W₁ hJ₁_disj hJ₁_ind hJ₁_card hk₁_pos hT₁_step with
        ⟨U_s, hU_W₁, hU_ne, hU_card, hU_cl, _⟩ |
        ⟨i, T_i, k_i, J_i, hi_lt, hTi_pos, hki_pos, hJi_p, hJi_disj, hTi_card, hJi_cl, hJi_128⟩
      · left
        have hU_W₀ : U_s ⊆ W₀ := hU_W₁.trans (Finset.filter_subset _ W₀)
        have hU_ge : (c_c4 / 256) ^ (s + 1) * (T : ℝ) ≤ (U_s.card : ℝ) := by
          calc (c_c4 / 256) ^ (s + 1) * (T : ℝ)
              = (c_c4 / 256) ^ s * ((c_c4 / 256) * (T : ℝ)) := by rw [pow_succ']; ring
            _ ≤ (c_c4 / 256) ^ s * (T₁ : ℝ) :=
                mul_le_mul_of_nonneg_left hT₁_ge (by positivity)
            _ ≤ (U_s.card : ℝ) := hU_card
        have hcl_pos : 1 ≤ subCliqueNum G U_s := one_le_subCliqueNum hU_ne
        exact ⟨U_s, hU_W₀, hU_ne, hU_ge, by omega, by omega⟩
      · right
        have hTi_ge : (c_c4 / 256) ^ (i + 1) * (T : ℝ) ≤ (T_i : ℝ) := by
          calc (c_c4 / 256) ^ (i + 1) * (T : ℝ)
              = (c_c4 / 256) ^ i * ((c_c4 / 256) * (T : ℝ)) := by rw [pow_succ']; ring
            _ ≤ (c_c4 / 256) ^ i * (T₁ : ℝ) :=
                mul_le_mul_of_nonneg_left hT₁_ge (by positivity)
            _ ≤ (T_i : ℝ) := hTi_card
        refine ⟨i + 1, T_i, k_i, J_i, Nat.succ_lt_succ hi_lt, hTi_pos, hki_pos,
          fun t => ⟨(hJi_p t).1.trans (Finset.filter_subset _ W₀), (hJi_p t).2⟩,
          hJi_disj, hTi_ge, by omega, hJi_128⟩

end ClassicalUnboundedHubSection

/-- **High-Degree Vertex Pivot Extraction Above `1 / 128` Ordered Edge Density**:
Whenever a finite vertex set `U` satisfies `U.card ^ 2 < 128 * E_G(U)`, there exists a pivot vertex
`x₀ ∈ U` with `U.card < 128 * (U.filter (fun w => G.Adj x₀ w)).card` and
`1 + subCliqueNum G (U.filter (fun w => G.Adj x₀ w)) ≤ subCliqueNum G U`. -/
theorem exists_highDeg_pivot_of_dense_orderedEdges
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V}
    (hdense : U.card ^ 2 < 128 * (∑ u ∈ U, (U.filter (fun w => G.Adj u w)).card)) :
    ∃ x₀ ∈ U, U.card < 128 * (U.filter (fun w => G.Adj x₀ w)).card ∧
      1 + subCliqueNum G (U.filter (fun w => G.Adj x₀ w)) ≤ subCliqueNum G U := by
  have hU_ne : U.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hdense
    simp at hdense
  by_contra hno
  push Not at hno
  have hsum_le : 128 * (∑ u ∈ U, (U.filter (fun w => G.Adj u w)).card) ≤ U.card ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ u ∈ U, 128 * (U.filter (fun w => G.Adj u w)).card
        ≤ ∑ _u ∈ U, U.card := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          by_contra hgt
          push Not at hgt
          have hcl : 1 + subCliqueNum G (U.filter (fun w => G.Adj u w)) ≤ subCliqueNum G U := by
            rw [add_comm]; exact subCliqueNum_neighbors_add_one_le G hu
          exact not_le_of_gt (hno u hu hgt) hcl
      _ = U.card * U.card := by simp
      _ = U.card ^ 2 := (sq U.card).symm
  omega

/-- **`c_{c4}`-Free `s`-Step `1 / 128` Dense-Pivot vs. Sparse-Core Iteration**:
For *any* graph `G`, subset `W₀ : Finset V`, and depth `s : ℕ` satisfying `128 ^ s ≤ W₀.card`,
iterating `exists_highDeg_pivot_of_dense_orderedEdges` proves **either**:
1. **`(s + 1)`-Clique via `s` Nested `> 1 / 128` Degree Pivots**:
   `∃ U_s ⊆ W₀, U_s.Nonempty ∧ W₀.card ≤ 128 ^ s * U_s.card ∧ s + subCliqueNum G U_s ≤ subCliqueNum G W₀ ∧ s + 1 ≤ subCliqueNum G W₀`, **or**
2. **Direct `1 / 128`-`G`-Sparse Common-Neighborhood Core at Depth `i < s` (Zero `c_{c4}` Loss!)**:
   `∃ (i : ℕ) (U_i : Finset V), i < s ∧ U_i ⊆ W₀ ∧ U_i.Nonempty ∧ W₀.card ≤ 128 ^ i * U_i.card ∧ i + subCliqueNum G U_i ≤ subCliqueNum G W₀ ∧ 128 * E_G(U_i) ≤ U_i.card ^ 2`. -/
theorem iterated_densePivot_clique_or_sparseCore
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) {W₀ : Finset V} (hW₀ : 128 ^ s ≤ W₀.card) :
    (∃ U_s ⊆ W₀, U_s.Nonempty ∧ W₀.card ≤ 128 ^ s * U_s.card ∧
      s + subCliqueNum G U_s ≤ subCliqueNum G W₀ ∧ s + 1 ≤ subCliqueNum G W₀) ∨
    (∃ (i : ℕ) (U_i : Finset V), i < s ∧ U_i ⊆ W₀ ∧ U_i.Nonempty ∧
      W₀.card ≤ 128 ^ i * U_i.card ∧
      i + subCliqueNum G U_i ≤ subCliqueNum G W₀ ∧
      128 * (∑ u ∈ U_i, (U_i.filter (fun w => G.Adj u w)).card) ≤ U_i.card ^ 2) := by
  induction s generalizing W₀ with
  | zero =>
    left
    have hW_ne : W₀.Nonempty := Finset.card_pos.mp (by simpa using hW₀)
    have hcl1 : 1 ≤ subCliqueNum G W₀ := one_le_subCliqueNum hW_ne
    exact ⟨W₀, Finset.Subset.rfl, hW_ne, by simp, by simp, by omega⟩
  | succ s ih =>
    have hW_ne : W₀.Nonempty :=
      Finset.card_pos.mp ((Nat.one_le_pow (s + 1) 128 (by decide)).trans hW₀)
    by_cases hsp : 128 * (∑ u ∈ W₀, (W₀.filter (fun w => G.Adj u w)).card) ≤ W₀.card ^ 2
    · right
      exact ⟨0, W₀, Nat.zero_lt_succ s, Finset.Subset.rfl, hW_ne, by simp, by simp, hsp⟩
    · push Not at hsp
      obtain ⟨x₀, _, hdeg128, hcl_step⟩ := exists_highDeg_pivot_of_dense_orderedEdges G hsp
      let W₁ := W₀.filter (fun w => G.Adj x₀ w)
      change 1 + subCliqueNum G W₁ ≤ subCliqueNum G W₀ at hcl_step
      have hW₁_sub : W₁ ⊆ W₀ := Finset.filter_subset _ W₀
      have h128s_W₁ : 128 ^ s ≤ W₁.card := by
        have h1 : 128 * 128 ^ s < 128 * W₁.card := by
          calc 128 * 128 ^ s = 128 ^ (s + 1) := (pow_succ' 128 s).symm
            _ ≤ W₀.card := hW₀
            _ < 128 * W₁.card := hdeg128
        omega
      rcases ih h128s_W₁ with
        ⟨U_s, hU_W₁, hU_ne, hU_card, hU_cl, _⟩ |
        ⟨i, U_i, hi_lt, hUi_W₁, hUi_ne, hUi_card, hUi_cl, hUi_128⟩
      · left
        have hU_W₀ : U_s ⊆ W₀ := hU_W₁.trans hW₁_sub
        have hW₀_card : W₀.card ≤ 128 ^ (s + 1) * U_s.card := by
          calc W₀.card ≤ 128 * W₁.card := hdeg128.le
            _ ≤ 128 * (128 ^ s * U_s.card) := Nat.mul_le_mul_left 128 hU_card
            _ = 128 ^ (s + 1) * U_s.card := by rw [pow_succ']; ring
        have hcl1 : 1 ≤ subCliqueNum G U_s := one_le_subCliqueNum hU_ne
        exact ⟨U_s, hU_W₀, hU_ne, hW₀_card, by omega, by omega⟩
      · right
        have hUi_W₀ : U_i ⊆ W₀ := hUi_W₁.trans hW₁_sub
        have hW₀_card : W₀.card ≤ 128 ^ (i + 1) * U_i.card := by
          calc W₀.card ≤ 128 * W₁.card := hdeg128.le
            _ ≤ 128 * (128 ^ i * U_i.card) := Nat.mul_le_mul_left 128 hUi_card
            _ = 128 ^ (i + 1) * U_i.card := by rw [pow_succ']; ring
        exact ⟨i + 1, U_i, Nat.succ_lt_succ hi_lt, hUi_W₀, hUi_ne, hW₀_card, by omega, hUi_128⟩
/-! ## Part 3: Direct Sparse-Graph Radius-`3` Dichotomy, `c_{c4}`-Free Master Closure, and `Fin 8` Sperner Shell Witness -/

/-- **Direct `1 / 128`-Sparse Graph Dichotomy (`W.card < 2 * U'.card`, Zero `J`-Packing Loss)**:
For *any* graph `G` and vertex set `W` (`64 ≤ W.card`, `1 ≤ subIndepNum G W`) satisfying
`128 * E_G(W) ≤ W.card ^ 2`, pruning directly on `W` (`W.card < 2 * U'.card`) and combining
component coalescence, two-layer BFS concentration, radius-`2` `2`-packing domination, and
`(B_2, U' \ B_3)` superadditivity proves **at least one** of:
1. **`(1 / 16)`-Linear Anticomplete Pure Pair in `W`**:
   `∃ A B : Finset V, A ⊆ W ∧ B ⊆ W ∧ W.card ≤ 16 * A.card ∧ W.card ≤ 16 * B.card ∧ IsAnticompletePair G A B`,
2. **Outer Radius-`3` Complement `(15 / 16)`-Drop (`W.card < 16 * Y.card`)**:
   `∃ Y ⊆ W, Y.Nonempty ∧ W.card < 16 * Y.card ∧ 16 * subIndepNum G Y ≤ 15 * subIndepNum G W`,
3. **Giant-Component `(1 / 2)`-Multiplicative Drop (`7 * W.card < 32 * U''.card`)**:
   `∃ U'' ⊆ W, U''.Nonempty ∧ 7 * W.card < 32 * U''.card ∧ 2 * subIndepNum G U'' ≤ subIndepNum G W`, **or**
4. **Bounded-Degree Half-Core (`W.card < 2 * U'.card`) with Radius-`3` Shell Lock (`t = 2 ∨ t = 3`) or
   Cross-`2`-Ball Rebuilt `(subIndepNum G W / 2 + 1)`-Independent Packing**:
   there exist `U' C_star P_dom : Finset V` and `r_star : V` (`C_star ⊆ U' ⊆ W`, `W.card < 2 * U'.card`,
   `7 * U'.card < 8 * C_star.card`, `∀ u ∈ U', 32 * deg_{U'}(u) < U'.card`) where either some
   `u₀ ∈ P_dom` concentrates `7 * U'.card < 8 * |B_3({u₀})|` with active shell `t ∈ {2, 3}`, or
   `C_star` rebuilds a cross-`2`-ball `(subIndepNum G W / 2 + 1)`-independent packing covering
   `7 * W.card < 64 * |⋃ J_new|`. -/
theorem direct_sparseGraph_anticompletePair_or_radiusThreeLock_or_rebuilding
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} (hW64 : 64 ≤ W.card) (hW_ind_pos : 1 ≤ subIndepNum G W)
    (h128 : 128 * (∑ u ∈ W, (W.filter (fun w => G.Adj u w)).card) ≤ W.card ^ 2) :
    (∃ A B : Finset V, A ⊆ W ∧ B ⊆ W ∧
      W.card ≤ 16 * A.card ∧ W.card ≤ 16 * B.card ∧ IsAnticompletePair G A B) ∨
    (∃ Y ⊆ W, Y.Nonempty ∧ W.card < 16 * Y.card ∧
      16 * subIndepNum G Y ≤ 15 * subIndepNum G W) ∨
    (∃ U'' ⊆ W, U''.Nonempty ∧ 7 * W.card < 32 * U''.card ∧
      2 * subIndepNum G U'' ≤ subIndepNum G W) ∨
    (∃ (U' C_star P_dom : Finset V) (r_star : V),
      C_star ⊆ U' ∧ U' ⊆ W ∧
      W.card < 2 * U'.card ∧ 7 * U'.card < 8 * C_star.card ∧
      (∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card) ∧
      IsAnticompletePair G C_star (U' \ C_star) ∧
      P_dom ⊆ C_star ∧ r_star ∈ P_dom ∧
      1 ≤ P_dom.card ∧ P_dom.card ≤ subIndepNum G W ∧
      G.IsIndepSet (P_dom : Set V) ∧
      ((P_dom : Set V).PairwiseDisjoint (fun u => iteratedBall G U' {u} 1)) ∧
      C_star ⊆ P_dom.biUnion (fun u => iteratedBall G U' {u} 2) ∧
      C_star.card ≤ subIndepNum G W * (iteratedBall G U' {r_star} 2).card ∧
      ((∃ u₀ ∈ P_dom, 7 * U'.card < 8 * (iteratedBall G U' {u₀} 3).card ∧
          ∃ t : ℕ, (t = 2 ∨ t = 3) ∧
            8 * (iteratedBall G U' {u₀} (t - 1)).card < U'.card ∧
            8 * (U' \ iteratedBall G U' {u₀} (t + 1)).card < U'.card ∧
            3 * U'.card <
              4 * (iteratedBall G U' {u₀} (t + 1) \ iteratedBall G U' {u₀} (t - 1)).card) ∨
       (∃ (Z : Fin P_dom.card → Finset V) (T_new : ℕ) (J_new : Fin T_new → Finset V),
          ((Finset.univ : Finset (Fin P_dom.card)) : Set (Fin P_dom.card)).PairwiseDisjoint Z ∧
          Finset.univ.biUnion Z = C_star ∧
          (∀ j : Fin P_dom.card, ∃ u ∈ P_dom, Z j ⊆ iteratedBall G U' {u} 2) ∧
          (∀ j : Fin P_dom.card, 16 * subIndepNum G (Z j) < subIndepNum G W) ∧
          1 ≤ T_new ∧
          ((Finset.univ : Finset (Fin T_new)) : Set (Fin T_new)).PairwiseDisjoint J_new ∧
          7 * W.card < 64 * (Finset.univ.biUnion J_new).card ∧
          ∀ t : Fin T_new,
            J_new t ⊆ C_star ∧ G.IsIndepSet ((J_new t) : Set V) ∧
            (J_new t).card = subIndepNum G W / 2 + 1 ∧
            ∀ j : Fin P_dom.card,
              (subIndepNum G W / 2 + 1) - ((subIndepNum G W - 1) / 16) ≤
                (J_new t \ Z j).card))) := by
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨U', hU'_W, hW_lt_2U, hU'_deg⟩ :=
    exists_boundedDeg_halfCore_of_sparse_orderedEdges G hW_ne h128
  have hU_ge8 : 8 ≤ U'.card := by omega
  by_cases hex_anti : ∃ A B : Finset V, A ⊆ U' ∧ B ⊆ U' ∧
      U'.card ≤ 8 * A.card ∧ U'.card ≤ 8 * B.card ∧ IsAnticompletePair G A B
  · left
    obtain ⟨A, B, hAU, hBU, hA8, hB8, hanti⟩ := hex_anti
    exact ⟨A, B, hAU.trans hU'_W, hBU.trans hU'_W, by omega, by omega, hanti⟩
  · rcases anticompletePair_or_giantComponent G (U := U') hU_ge8 with hanti1 |
      ⟨C_star, hC_U', h7_8, hC_anti, hC_ball⟩
    · exact (hex_anti hanti1).elim
    · have htwo_layer : ∀ r₀ ∈ C_star, ∃ t : ℕ, 2 ≤ t ∧ t ≤ U'.card ∧
          8 * (iteratedBall G U' {r₀} (t - 1)).card < U'.card ∧
          8 * (U' \ iteratedBall G U' {r₀} (t + 1)).card < U'.card ∧
          3 * U'.card <
            4 * (iteratedBall G U' {r₀} (t + 1) \ iteratedBall G U' {r₀} (t - 1)).card := by
        intro r₀ hr₀C
        have hr₀U : r₀ ∈ U' := hC_U' hr₀C
        have hB1_sub : iteratedBall G U' {r₀} 1 ⊆
            insert r₀ (U'.filter (fun w => G.Adj r₀ w)) := by
          intro y hy
          obtain ⟨hyU, rfl | hadj⟩ := (mem_iteratedBall_one_singleton_iff G hr₀U).mp hy
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyU, hadj⟩)
        have hB1_le : (iteratedBall G U' {r₀} 1).card ≤
            1 + (U'.filter (fun w => G.Adj r₀ w)).card :=
          (Finset.card_le_card hB1_sub).trans ((Finset.card_insert_le _ _).trans (by omega))
        have hdeg32 := hU'_deg r₀ hr₀U
        have h8B1 : 8 * (iteratedBall G U' {r₀} 1).card < U'.card := by omega
        have h7_ball : 7 * U'.card < 8 * (iteratedBall G U' {r₀} U'.card).card := by
          rwa [hC_ball r₀ hr₀C]
        rcases bfs_anticompletePair_or_twoLayer_concentration G hU_ge8 hr₀U h8B1 h7_ball with
          hanti2 | ht
        · exact (hex_anti hanti2).elim
        · exact ht
      have hC_ne : C_star.Nonempty := Finset.card_pos.mp (by omega)
      have hU_ind_le : subIndepNum G U' ≤ subIndepNum G W := subIndepNum_mono hU'_W
      obtain ⟨P_dom, r_star, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, _,
        hP_disj1, _, hC_cov2, _, hC_le_a⟩ :=
        exists_radiusTwo_dominating_indepSet_and_heavy_twoBall G hC_U' hC_ne hU_ind_le
      -- Apply the radius-`3` / outer-drop / cross-`2`-ball analysis with tightened `W < 2 * U'`!
      by_cases hex_small_outer :
          ∃ u₀ ∈ P_dom, 8 * (U' \ iteratedBall G U' {u₀} 3).card < U'.card
      · right; right; right
        obtain ⟨u₀, hu₀P, hsmall⟩ := hex_small_outer
        have hB₃_U : iteratedBall G U' {u₀} 3 ⊆ U' := iteratedBall_subset G U' {u₀} 3
        have hpart : (iteratedBall G U' {u₀} 3).card +
            (U' \ iteratedBall G U' {u₀} 3).card = U'.card := by
          rw [add_comm, Finset.card_sdiff_add_card_eq_card hB₃_U]
        have h7B₃ : 7 * U'.card < 8 * (iteratedBall G U' {u₀} 3).card := by omega
        obtain ⟨t, ht2, _, h8Bt1, h8out, h3_4⟩ := htwo_layer u₀ (hP_C hu₀P)
        have ht23 : t = 2 ∨ t = 3 := by
          by_contra hnot
          have h3_le : 3 ≤ t - 1 := by omega
          have hle := Finset.card_le_card (iteratedBall_mono G U' {u₀} h3_le)
          omega
        exact ⟨U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8, hU'_deg, hC_anti,
          hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1, hC_cov2, hC_le_a,
          Or.inl ⟨u₀, hu₀P, h7B₃, t, ht23, h8Bt1, h8out, h3_4⟩⟩
      · push Not at hex_small_outer
        by_cases hex_drop_outer :
            ∃ u ∈ P_dom, 16 * subIndepNum G (U' \ iteratedBall G U' {u} 3) ≤ 15 * subIndepNum G W
        · right; left
          obtain ⟨u, huP, hdrop⟩ := hex_drop_outer
          let Y := U' \ iteratedBall G U' {u} 3
          have hYW : Y ⊆ W := Finset.sdiff_subset.trans hU'_W
          have h8Y : U'.card ≤ 8 * Y.card := hex_small_outer u huP
          have hW16Y : W.card < 16 * Y.card := by omega
          exact ⟨Y, hYW, Finset.card_pos.mp (by omega), hW16Y, hdrop⟩
        · push Not at hex_drop_outer
          have hB₂_drop : ∀ u ∈ P_dom,
              16 * subIndepNum G (iteratedBall G U' {u} 2) < subIndepNum G W := by
            intro u huP
            have hY_high := hex_drop_outer u huP
            have hanti : IsAnticompletePair G (iteratedBall G U' {u} 2)
                (U' \ iteratedBall G U' {u} 3) :=
              isAnticompletePair_iteratedBall_sdiff_succ G U' {u} 2
            have hadd := subIndepNum_add_le_of_isAnticompletePair G
              (iteratedBall_subset G U' {u} 2) Finset.sdiff_subset hanti
            omega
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
            · exact (Finset.mem_sdiff.mp hxj).2
                (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, hZ_sub_R i hxi⟩)
            · exact hij rfl
            · exact (Finset.mem_sdiff.mp hxi).2
                (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩, hZ_sub_R j hxj⟩)
          have hZ_union : Finset.univ.biUnion Z = C_star := by
            apply Finset.Subset.antisymm
            · exact Finset.biUnion_subset.mpr (fun j _ => hZ_sub_C j)
            · intro x hxC
              obtain ⟨u, huP, hxu⟩ := Finset.mem_biUnion.mp (hC_cov2 hxC)
              let j₀ : Fin M := eP.symm ⟨u, huP⟩
              have heP_j₀ : (eP j₀).1 = u := by simp [j₀]
              have hxR₀ : x ∈ R j₀ := Finset.mem_inter.mpr ⟨hxC, by simpa [heP_j₀] using hxu⟩
              let S_x := (Finset.univ : Finset (Fin M)).filter (fun j => x ∈ R j)
              have hSx_ne : S_x.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hxR₀⟩⟩
              let j_min := S_x.min' hSx_ne
              have hxR_min : x ∈ R j_min := (Finset.mem_filter.mp (Finset.min'_mem S_x hSx_ne)).2
              refine Finset.mem_biUnion.mpr ⟨j_min, Finset.mem_univ j_min, Finset.mem_sdiff.mpr ⟨hxR_min, ?_⟩⟩
              intro hprev
              obtain ⟨i, hi_lt, hxRi⟩ := Finset.mem_biUnion.mp hprev
              exact not_lt_of_ge (Finset.min'_le S_x i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxRi⟩))
                (Finset.mem_filter.mp hi_lt).2
          have hZ_drop16 : ∀ j : Fin M, 16 * subIndepNum G (Z j) < subIndepNum G W := by
            intro j
            have hle : subIndepNum G (Z j) ≤ subIndepNum G (iteratedBall G U' {(eP j).1} 2) :=
              subIndepNum_mono ((hZ_sub_R j).trans Finset.inter_subset_right)
            have hlt := hB₂_drop (eP j).1 (eP j).2
            omega
          let b := (subIndepNum G W - 1) / 16
          let k_new := subIndepNum G W / 2 + 1
          have hC_ge2 : 2 ≤ C_star.card := by omega
          have h3_4_Z : 3 * C_star.card < 4 * (Finset.univ.biUnion Z).card := by
            rw [hZ_union]; omega
          have hZ_le_b : ∀ j : Fin M, subIndepNum G (Z j) ≤ b := by
            intro j; have := hZ_drop16 j; dsimp only [b]; omega
          have hb_lt_k : b < k_new := by dsimp only [b, k_new]; omega
          rcases halfCovering_indepDrop_or_crossSlice_indepPacking G
              hC_ge2 hZ_sub_C h3_4_Z hZ_le_b hb_lt_k with
            ⟨U'', _, hU''_C, _, hC_le_2U'', hU''_ind⟩ |
            ⟨T_new, J_new, hT_pos, hJ_disj, hC_lt_4J, hJ_props⟩
          · right; right; left
            have hU''_W : U'' ⊆ W := (hU''_C.trans hC_U').trans hU'_W
            have h7W_32 : 7 * W.card < 32 * U''.card := by omega
            have h2_drop : 2 * subIndepNum G U'' ≤ subIndepNum G W := by
              dsimp only [k_new] at hU''_ind; omega
            exact ⟨U'', hU''_W, Finset.card_pos.mp (by omega), h7W_32, h2_drop⟩
          · right; right; right
            refine ⟨U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8, hU'_deg, hC_anti,
              hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1, hC_cov2, hC_le_a,
              Or.inr ⟨Z, T_new, J_new, hZ_disj, hZ_union, hZ_sub_B₂, hZ_drop16, hT_pos,
                hJ_disj, by omega, fun t => ?_⟩⟩
            obtain ⟨hJt_U, hJt_ind, hJt_card, hJt_cross⟩ := hJ_props t
            rw [hZ_union] at hJt_U
            exact ⟨hJt_U, hJt_ind, hJt_card, hJt_cross⟩

section ClassicalC4FreeMasterSection

open Classical

/-- **`c_{c4}`-Free Master `512`-Boundary Closure for `HasErdosHajnalProperty (cycleGraph 6)`**:
Eliminates the `10^{24}` four-block constant completely from the decoupled potential exponent `E`
and lowers the local pure-pair scale `K₀` from `64` to **`32`**:
* Requires **only** `32 ≤ K₀`, `1048576 ≤ M₁`, `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`,
  and `(c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E` (zero `c_{c4}` constant anywhere in the parameters!).
* **Regime I (`512 * D_star ≤ W.card`)**: eliminates `(1 / 32)`-complete pure pairs via dual
  `Hᶜ`-BFS at `k_b = 8` (`4 * 8 = 32 ≤ K₀`), locking either `7 < subCliqueNum H W` or co-radius-`3`
  concentration `7 * U_co.card < 8 * |B_3^{Hᶜ}({r_star})|` with active co-shell `t ∈ {2, 3}`.
* **Regime II (`W.card < 512 * D_star`)**: supplies automatic `L_512` supersaturation and Sperner
  `d₀ = 2` complete pairs / `(ω + 1) ^ 31` bounds, and splits directly on `128 * E_H(W) ≤ W.card ^ 2`
  into either a **`W.card < 2 * U'.card` sparse-`H` core** (locked to `t ∈ {2, 3}` radius-`3` ball
  or cross-`2`-ball `(⌊a / 2⌋ + 1)`-rebuilding) or a **`> 1 / 128` degree pivot `x₀ ∈ W`** with
  `W.card < 128 * |N_W(x₀)|`, `1 + subCliqueNum H (N_W(x₀)) ≤ subCliqueNum H W`, and `(15 / 16)`-
  independence persistence `15 * a < 16 * subIndepNum H (N_W(x₀))`! -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_c4Free_coSparse_and_radiusThree_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 32 ≤ K₀) (hM₁ : 1048576 ≤ M₁)
    {c E : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hclose :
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
                (7 < subCliqueNum H W ∨
                  (7 * U_co.card < 8 * (iteratedBall Hᶜ U_co {r_star} 3).card ∧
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
              ((128 * (∑ u ∈ W, (W.filter (fun w => H.Adj u w)).card) ≤ W.card ^ 2 ∧
                ∃ (U' C_star P_dom : Finset (Fin m)) (r_star : Fin m),
                  C_star ⊆ U' ∧ U' ⊆ W ∧
                  W.card < 2 * U'.card ∧ 7 * U'.card < 8 * C_star.card ∧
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
                      7 * W.card < 64 * (Finset.univ.biUnion J_new).card ∧
                      ∀ t : Fin T_new,
                        J_new t ⊆ C_star ∧ H.IsIndepSet ((J_new t) : Set (Fin m)) ∧
                        (J_new t).card = a / 2 + 1 ∧
                        ∀ j : Fin P_dom.card,
                          (a / 2 + 1) - ((a - 1) / 16) ≤ (J_new t \ Z j).card))) ∨
               (W.card ^ 2 < 128 * (∑ u ∈ W, (W.filter (fun w => H.Adj u w)).card) ∧
                ∃ x₀ ∈ W,
                  W.card < 128 * (W.filter (fun w => H.Adj x₀ w)).card ∧
                  1 + subCliqueNum H (W.filter (fun w => H.Adj x₀ w)) ≤ subCliqueNum H W ∧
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
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_neg : Real.log (15 / 16 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hE_drop : (c * Real.log 4) / (- Real.log (15 / 16)) ≤ E := by
    have hlog4 : Real.log 4 ≤ Real.log 128 := Real.log_le_log (by norm_num) (by norm_num)
    calc (c * Real.log 4) / (- Real.log (15 / 16))
        ≤ (c * Real.log 128) / (- Real.log (15 / 16)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog4 hc_pos.le) (neg_pos.mpr hlog_neg).le
      _ ≤ E := hE_pivot
  refine hasErdosHajnalProperty_cycleGraph_six_of_decoupled_twoLevel_closure
    hK (K₀ := K₀) (M₁ := M₁) (by omega) (by omega) hc_pos hc_le hKc_le2 hE_drop hE_pure ?_
  intro _δ _c_c4 m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ hW_ind hW_act hloc_pure _k D_star T P_star S_star J
    hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
    hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 _hnonHard_pairs
  have hW64 : 64 ≤ W.card := by omega
  have h2c_le_E : 2 * c ≤ E := by
    have h4_le_K₀ : (4 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 4 ≤ K₀)
    have hlog4 : 2 * Real.log 2 ≤ Real.log (K₀ : ℝ) := by
      have heq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have h1 : Real.log 4 = 2 * Real.log 2 := by rw [heq, Real.log_pow]; norm_num
      rw [← h1]; exact Real.log_le_log (by norm_num) h4_le_K₀
    calc 2 * c = (c * (2 * Real.log 2)) / Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (c * Real.log (K₀ : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4 hc_pos.le) hlog2_pos.le
      _ ≤ E := hE_pure
  by_cases h512 : 512 * D_star ≤ W.card
  · -- Regime I (`512 * D_star ≤ W.card`): `k_b = 8` (`4 * 8 = 32 ≤ K₀`)!
    rcases coSparse_completePair_or_dualBfs_cliqueDomination H hW64 hPW hP_half hEnon_P h512 with
      ⟨A, B, hAP, hBP, hA32, hB32, hcomp32⟩ |
      ⟨U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_nondeg, hC_comp,
        htwo_co, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl⟩
    · exfalso
      exact hloc_pure ⟨A, B, hAP.trans hPW, hBP.trans hPW,
        hA32.trans (Nat.mul_le_mul_right A.card hK₀),
        hB32.trans (Nat.mul_le_mul_right B.card hK₀),
        Or.inl hcomp32⟩
    · rcases coSparse_dualBfs_completePair_or_clique_or_coRadiusThree H
          hW_lt_4U h7_8 hC_le_cl (k_b := 8) (by decide) with
        ⟨A, B, hAU, hBU, hA32, hB32, hcomp32⟩ | h56_cl | ⟨h7_8_B3, ht_lock⟩
      · exfalso
        exact hloc_pure ⟨A, B, (hAU.trans hU_P).trans hPW, (hBU.trans hU_P).trans hPW,
          hA32.trans (Nat.mul_le_mul_right A.card hK₀),
          hB32.trans (Nat.mul_le_mul_right B.card hK₀),
          Or.inl hcomp32⟩
      · have h7_cl : 7 < subCliqueNum H W := by omega
        exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8,
            hU_nondeg, hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1,
            hC_cov2, hC_le_cl, Or.inl h7_cl⟩)
      · obtain ⟨t_co, ht2, _, h8Bt1, h8out, h3_4⟩ := htwo_co r_star (hP_C hr_P)
        have ht23 := ht_lock t_co ht2 h8Bt1
        exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8,
            hU_nondeg, hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1,
            hC_cov2, hC_le_cl, Or.inr ⟨h7_8_B3, t_co, ht23, h8Bt1, h8out, h3_4⟩⟩)
  · -- Regime II (`W.card < 512 * D_star`): split directly on `128 * E_H(W) ≤ W.card ^ 2`!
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
    by_cases hsp_W : 128 * (∑ u ∈ W, (W.filter (fun w => H.Adj u w)).card) ≤ W.card ^ 2
    · rcases direct_sparseGraph_anticompletePair_or_radiusThreeLock_or_rebuilding H
          hW64 ha_pos hsp_W with
        ⟨A, B, hAW, hBW, hA16, hB16, hanti16⟩ |
        ⟨Y, hYW, hY_ne, hW16Y, hY_drop16⟩ |
        ⟨U'', hU''_W, hU''_ne, h7W_32, hU''_drop2⟩ |
        hcore_locked
      · exfalso
        exact hloc_pure ⟨A, B, hAW, hBW,
          hA16.trans (Nat.mul_le_mul_right A.card (by omega : 16 ≤ K₀)),
          hB16.trans (Nat.mul_le_mul_right B.card (by omega : 16 ≤ K₀)),
          Or.inr hanti16⟩
      · right; right
        have hY_lt_W : Y.card < W.card := by
          refine lt_of_le_of_ne (Finset.card_le_card hYW) (fun heq => ?_)
          have h_eq : Y = W := Finset.eq_of_subset_of_card_le hYW heq.ge
          rw [h_eq] at hY_drop16; omega
        have hE_16 : (c * Real.log (1 / (1 / 16 : ℝ))) / (- Real.log (15 / 16)) ≤ E := by
          have hlog_le : Real.log (1 / (1 / 16 : ℝ)) ≤ Real.log 128 :=
            Real.log_le_log (by norm_num) (by norm_num)
          calc (c * Real.log (1 / (1 / 16 : ℝ))) / (- Real.log (15 / 16))
              ≤ (c * Real.log 128) / (- Real.log (15 / 16)) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_le hc_pos.le) (neg_pos.mpr hlog_neg).le
            _ ≤ E := hE_pivot
        have hY_big_r : (1 / 16 : ℝ) * (W.card : ℝ) ≤ (Y.card : ℝ) := by
          have : (W.card : ℝ) ≤ 16 * (Y.card : ℝ) := by exact_mod_cast hW16Y.le
          linarith
        have hY_drop_r : (subIndepNum H Y : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum H W : ℝ) := by
          have : (16 : ℝ) * (subIndepNum H Y : ℝ) ≤ 15 * (subIndepNum H W : ℝ) := by
            exact_mod_cast hY_drop16
          linarith
        exact ⟨Y, hYW, hY_ne, hY_lt_W,
          linearSlice_mulIndepDrop_closes_scaleFree_potential H hc_pos
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_16 hY_big_r hY_drop_r⟩
      · right; right
        have hU''_lt_W : U''.card < W.card := by
          refine lt_of_le_of_ne (Finset.card_le_card hU''_W) (fun heq => ?_)
          have h_eq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W heq.ge
          rw [h_eq] at hU''_drop2; omega
        have hE_32_7 : (c * Real.log (1 / (7 / 32 : ℝ))) / (- Real.log (1 / 2)) ≤ E := by
          have hneg_log : - Real.log (1 / 2 : ℝ) = Real.log 2 := by
            rw [one_div, Real.log_inv, neg_neg]
          rw [hneg_log]
          have hle_K₀ : (1 / (7 / 32 : ℝ)) ≤ (K₀ : ℝ) := by
            have h32 : (32 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
            linarith
          have hlog_le : Real.log (1 / (7 / 32 : ℝ)) ≤ Real.log (K₀ : ℝ) :=
            Real.log_le_log (by norm_num) hle_K₀
          calc (c * Real.log (1 / (7 / 32 : ℝ))) / Real.log 2
              ≤ (c * Real.log (K₀ : ℝ)) / Real.log 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_le hc_pos.le) hlog2_pos.le
            _ ≤ E := hE_pure
        have hU''_big_r : (7 / 32 : ℝ) * (W.card : ℝ) ≤ (U''.card : ℝ) := by
          have : (7 : ℝ) * (W.card : ℝ) ≤ 32 * (U''.card : ℝ) := by exact_mod_cast h7W_32.le
          linarith
        have hU''_drop_r : (subIndepNum H U'' : ℝ) ≤ (1 / 2 : ℝ) * (subIndepNum H W : ℝ) := by
          have : (2 : ℝ) * (subIndepNum H U'' : ℝ) ≤ (subIndepNum H W : ℝ) := by
            exact_mod_cast hU''_drop2
          linarith
        exact ⟨U'', hU''_W, hU''_ne, hU''_lt_W,
          linearSlice_mulIndepDrop_closes_scaleFree_potential H hc_pos
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_32_7 hU''_big_r hU''_drop_r⟩
      · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inr ⟨h512, h2a_lt, h4a2S_lt, hsup1, hsup2, Or.inl ⟨hsp_W, hcore_locked⟩⟩)
    · -- Dense `H[W]`: extract a `> 1 / 128` degree pivot `x₀ ∈ W` directly!
      push Not at hsp_W
      obtain ⟨x₀, hx₀W, hdeg128, hcl_step⟩ := exists_highDeg_pivot_of_dense_orderedEdges H hsp_W
      let N₀ := W.filter (fun w => H.Adj x₀ w)
      change W.card < 128 * N₀.card at hdeg128
      by_cases hdrop16 : 16 * subIndepNum H N₀ ≤ 15 * subIndepNum H W
      · right; right
        have hN₀_W : N₀ ⊆ W := Finset.filter_subset _ W
        have hN₀_ne : N₀.Nonempty := Finset.card_pos.mp (by omega)
        have hN₀_lt_W : N₀.card < W.card := by
          refine lt_of_le_of_ne (Finset.card_le_card hN₀_W) (fun heq => ?_)
          have h_eq : N₀ = W := Finset.eq_of_subset_of_card_le hN₀_W heq.ge
          have hind_eq : subIndepNum H N₀ = subIndepNum H W := congr_arg (subIndepNum H) h_eq
          omega
        have hE_128 : (c * Real.log (1 / (1 / 128 : ℝ))) / (- Real.log (15 / 16)) ≤ E := by
          have heq : (1 / (1 / 128 : ℝ)) = 128 := by norm_num
          rwa [heq]
        have hN₀_big_r : (1 / 128 : ℝ) * (W.card : ℝ) ≤ (N₀.card : ℝ) := by
          have : (W.card : ℝ) ≤ 128 * (N₀.card : ℝ) := by exact_mod_cast hdeg128.le
          linarith
        have hN₀_drop_r : (subIndepNum H N₀ : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum H W : ℝ) := by
          have : (16 : ℝ) * (subIndepNum H N₀ : ℝ) ≤ 15 * (subIndepNum H W : ℝ) := by
            exact_mod_cast hdrop16
          linarith
        exact ⟨N₀, hN₀_W, hN₀_ne, hN₀_lt_W,
          linearSlice_mulIndepDrop_closes_scaleFree_potential H hc_pos
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_128 hN₀_big_r hN₀_drop_r⟩
      · push Not at hdrop16
        exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inr ⟨h512, h2a_lt, h4a2S_lt, hsup1, hsup2,
            Or.inr ⟨hsp_W, x₀, hx₀W, hdeg128, hcl_step, hdrop16⟩⟩)

end ClassicalC4FreeMasterSection

/-! ### Concrete Non-Vacuity Witness on `Fin 8`: `L_1 - L_2 - L_3` Sperner Antichain `3`-Clique Shell -/

private def spernerShell8Adj (u v : Fin 8) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) ||
  (v == 0 && (u == 1 || u == 2 || u == 3)) ||
  (u == 4 && (v == 1 || v == 2 || v == 5 || v == 6 || v == 7)) ||
  (v == 4 && (u == 1 || u == 2 || u == 5 || u == 6 || u == 7)) ||
  (u == 5 && (v == 2 || v == 3 || v == 4 || v == 6 || v == 7)) ||
  (v == 5 && (u == 2 || u == 3 || u == 4 || u == 6 || u == 7)) ||
  (u == 6 && (v == 1 || v == 3 || v == 4 || v == 5 || v == 7)) ||
  (v == 6 && (u == 1 || u == 3 || u == 4 || u == 5 || u == 7))

private def spernerShell8Graph : SimpleGraph (Fin 8) where
  Adj u v := spernerShell8Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableSpernerShell8Adj : DecidableRel spernerShell8Graph.Adj :=
  fun u v => by change Decidable (spernerShell8Adj u v = true); infer_instance

private theorem spernerShell8_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) spernerShell8Graph := by
  refine ⟨fun emb => ?_⟩
  -- `{4, 5, 6, 7}` is a `4`-clique in `spernerShell8Graph`, so at most `2` vertices of `cycleGraph 6`
  -- map into `{4, 5, 6, 7}`; hence `≥ 4` vertices map injectively into `{0, 1, 2, 3}`, hitting all four
  -- and forcing a degree-`3` vertex in `cycleGraph 6`!
  have hclq4 : ∀ x y : Fin 8, 4 ≤ x.1 → 4 ≤ y.1 → x ≠ y → spernerShell8Graph.Adj x y := by
    decide
  have hc6_clq2 : ∀ S : Finset (Fin 6),
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (cycleGraph 6).Adj i j) → S.card ≤ 2 := by
    decide
  let Hi := (Finset.univ : Finset (Fin 6)).filter (fun i => 4 ≤ (emb i).1)
  let Lo := (Finset.univ : Finset (Fin 6)).filter (fun i => ¬ (4 ≤ (emb i).1))
  have hHi_le2 : Hi.card ≤ 2 := by
    refine hc6_clq2 Hi (fun i hi j hj hij => ?_)
    exact emb.map_rel_iff.mp (hclq4 (emb i) (emb j)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      (fun h => hij (emb.injective h)))
  have hsum6 : Hi.card + Lo.card = 6 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 6))) (fun i : Fin 6 => 4 ≤ (emb i).1)
    simpa [Hi, Lo] using h
  have hLo_ge4 : 4 ≤ Lo.card := by omega
  have himg_sub : Lo.image emb ⊆ ({0, 1, 2, 3} : Finset (Fin 8)) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hlt4 : ¬ (4 ≤ (emb i).1) := (Finset.mem_filter.mp hi).2
    generalize emb i = y at hlt4 ⊢
    revert y hlt4; decide
  have himg_card : (Lo.image emb).card = Lo.card := Finset.card_image_of_injective Lo emb.injective
  have himg_eq : Lo.image emb = ({0, 1, 2, 3} : Finset (Fin 8)) :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card]; exact (by decide : ({0, 1, 2, 3} : Finset (Fin 8)).card ≤ 4).trans hLo_ge4)
  have hmem : ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 8)), ∃ i : Fin 6, emb i = v := by
    intro v hv
    rw [← himg_eq] at hv
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
    exact ⟨i, hi⟩
  obtain ⟨i0, hi0⟩ := hmem 0 (by decide)
  obtain ⟨i1, hi1⟩ := hmem 1 (by decide)
  obtain ⟨i2, hi2⟩ := hmem 2 (by decide)
  obtain ⟨i3, hi3⟩ := hmem 3 (by decide)
  have hadj01 : (cycleGraph 6).Adj i0 i1 :=
    emb.map_rel_iff.mp (by rw [hi0, hi1]; decide)
  have hadj02 : (cycleGraph 6).Adj i0 i2 :=
    emb.map_rel_iff.mp (by rw [hi0, hi2]; decide)
  have hadj03 : (cycleGraph 6).Adj i0 i3 :=
    emb.map_rel_iff.mp (by rw [hi0, hi3]; decide)
  have hne12 : i1 ≠ i2 := fun h => by have := hi1.symm.trans (h ▸ hi2); revert this; decide
  have hne13 : i1 ≠ i3 := fun h => by have := hi1.symm.trans (h ▸ hi3); revert this; decide
  have hne23 : i2 ≠ i3 := fun h => by have := hi2.symm.trans (h ▸ hi3); revert this; decide
  have hno_deg3 : ∀ a b₁ b₂ b₃ : Fin 6,
      ¬ (b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
        (cycleGraph 6).Adj a b₁ ∧ (cycleGraph 6).Adj a b₂ ∧ (cycleGraph 6).Adj a b₃) := by
    decide
  exact hno_deg3 i0 i1 i2 i3 ⟨hne12, hne13, hne23, hadj01, hadj02, hadj03⟩

/-- **Primal `L_1 - L_2 - L_3` Sperner Shell Non-Vacuity Witness on `Fin 8`**:
Certifies an `8`-vertex `InducedFree (cycleGraph 6)` graph where `L_1(0) = {1, 2, 3}` is a
`3`-independent set, `L_3(0) = {7}` is adjacent to all three vertices of `L_2(0) = {4, 5, 6}`, and
the `3`-element Sperner antichain `{{1, 2}, {2, 3}, {1, 3}}` of `L_1`-neighborhoods forces
`L_2(0) = {4, 5, 6}` into an exact `3`-block complete blockade (`3`-clique). -/
theorem bfsLayerTwo_sperner_satisfiability_witness :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj),
      InducedFree (cycleGraph 6) G ∧
      bfsLayer G Finset.univ {0} 1 = {1, 2, 3} ∧
      bfsLayer G Finset.univ {0} 2 = {4, 5, 6} ∧
      bfsLayer G Finset.univ {0} 3 = {7} ∧
      G.IsIndepSet (({1, 2, 3} : Finset (Fin 8)) : Set (Fin 8)) ∧
      G.IsClique (({4, 5, 6} : Finset (Fin 8)) : Set (Fin 8)) := by
  refine ⟨spernerShell8Graph, instDecidableSpernerShell8Adj,
    spernerShell8_inducedFree_cycleGraph_six, by decide, by decide, by decide, ?_, ?_⟩
  · intro x hx y hy _ hadj
    revert x y hx hy hadj; decide
  · intro x hx y hy hne
    revert x y hx hy hne; decide

end TruthMines.ErdosHajnal
