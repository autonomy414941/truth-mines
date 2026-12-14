/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6IteratedHubAndBfsClosure

/-!
# Inclusion `hardConflictGraph ⊆ modConflictGraph`, Elimination of Dense `hardConflictGraph` and Dense `H_mid` Throughout the Sublinear-Non-Edge Regime (`65536 D_star ≤ |W|`), `(5 / 8)`-Fraction Non-Mod Triangles & Hub Clusters, and Constant-Density Log-Free Lock for Single-Forbidden `C_6`

This module connects the two-level quotient hierarchy `hardConflictGraph ⊆ modConflictGraph`
directly to the median co-degeneracy half-core non-edge budget `2 D_star |P_star|`, splitting the
entire `D_star > 64 r^3` frontier into two sharply locked regimes:

1. **Exact Inclusion `hardConflictGraph ≤ modConflictGraph` and Elimination of Both Dense
   `hardConflictGraph` (Branch A) and Dense `H_mid` Throughout `65536 * D_star ≤ W.card`**
   (`hardConflictGraph_adj_imp_modConflictGraph_adj_of_inducedFree_cycleGraph_six`,
   `modConflictPairs_card_mul_sq_le`,
   `sublinear_degeneracy_forces_ultraSparse_modConflict_and_refutes_denseHard`):
   * Every edge `(u, v)` of `hardConflictGraph G k J` (`1 ≤ k`) satisfies
     `256 * bipEdges G (J u) (J v) < k ^ 2`, hence `255 * k ^ 2 < 256 * bipNonedges G (J u) (J v)`
     and `k ^ 2 < 64 * bipNonedges G (J u) (J v)`, proving
     **`(hardConflictGraph G k J).Adj u v → (modConflictGraph G k J).Adj u v`**.
   * Combining `(k ^ 2 + 1) * |modPairs| ≤ 64 * ∑_{offDiag} bipNonedges ≤ 128 * D_star * |P_star|`
     with `|P_star| ≤ |W| < 4 T k` proves that whenever **`65536 * D_star ≤ W.card`** (covering the
     **entire** sublinear non-edge-density regime `|W| ^ (-3 c) ≲ D_star / |W| ≤ 1 / 65536`!),
     **`32 * |modPairs| < T ^ 2`**, **`32 * |hardPairs| < T ^ 2`**, and **`32 * |midPairs| < T ^ 2`**!
   * Consequently, for `2 ≤ T`, **Branch A (`256 * |nonHardPairs| ≤ T ^ 2`) cannot occur anywhere in
     `65536 * D_star ≤ W.card`**, and `(modConflictGraph)ᶜ` alone covers `> 31 / 32` of all distinct
     block pairs!
2. **`(5 / 8)`-Fraction Hub-Cluster Pinning and Exact `3`-Block `(k / 4)` Complete Blockades in the
   Ultra-Dense `(modConflictGraph)ᶜ` Regime (`32 * |modPairs| < T ^ 2`)**
   (`triangle_nonMod_threeBlock_quarter_completeBlockade_of_inducedFree_cycleGraph_six`,
   `ultraSparse_modConflict_fiveEighths_hub_and_triangle_of_inducedFree_cycleGraph_six`):
   * Upgrades the hub-cluster retention constant from `c_c4 = 1 / (2 * 10 ^ 24)` to **`5 / 8`**
     whenever `32 * |modPairs| < T ^ 2` (`4 ≤ T`): extracts both a `(modConflictGraph)ᶜ`-triangle
     yielding an **exact `3`-block `(> k / 4)` linear complete blockade** in `G[W]` (for all `1 ≤ k`,
     with zero global `α` assumption!) and an optimal hub vertex `x₀ ∈ J u₀` (plus a `(5 / 16) * k`
     heavy core in `J u₀`) complete to `> (15 / 256) * T` disjoint `> (5 / 8) * k`-independent
     sub-blocks inside `N_W(x₀)` (`(75 / 2048) * T * k < |N_W(x₀)|`).
3. **Constant-Density (`|W| < 65536 * D_star`) `|W|`-Independent Log-Free Supersaturation Lock and
   Unified Regime I / Regime II Closure for `HasErdosHajnalProperty (cycleGraph 6)`**
   (`constDensity_logFree_supersaturated_dichotomy_of_inducedFree_cycleGraph_six`,
   `hasErdosHajnalProperty_cycleGraph_six_of_sublinearNonMod_or_constDensity_closure`,
   `nonMod_triangle_threeBlock_satisfiability_witness`):
   * Whenever `W.card < 65536 * D_star` and `2 * a ≤ D_star`, `4 * a ^ 2 * S_star.card ≤ D_star ^ 2`,
     locks the truncated-Markov dyadic bucket factor `L` of
     `logFree_supersaturated_sqrtClique_or_drop_of_inducedFree_cycleGraph_six` to the
     **`|W|`-independent bound `L_const := Nat.log 2 (8 * 65536 ^ 3 * a ^ 3) + 3`**, and packages
     the complete Regime I (`65536 * D_star ≤ |W|`) vs. Regime II (`|W| < 65536 * D_star`) closure
     theorem for `HasErdosHajnalProperty (cycleGraph 6)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

section ClassicalRegimeLockSection

open Classical

/-! ## Part 1: Inclusion `hardConflictGraph ⊆ modConflictGraph` and Elimination of Dense `hardConflictGraph` / `H_mid` in `65536 D_star ≤ |W|` -/

/-- **Exact Graph Inclusion `hardConflictGraph G k J ≤ modConflictGraph G k J`**:
In any `InducedFree (cycleGraph 6)` graph `G` (`1 ≤ k`), every `hardConflictGraph` edge `(u, v)`
has `256 * bipEdges G (J u) (J v) < k ^ 2`, forcing `k ^ 2 < 64 * bipNonedges G (J u) (J v)` and
hence `(modConflictGraph G k J).Adj u v`. -/
theorem hardConflictGraph_adj_imp_modConflictGraph_adj_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {T k : ℕ} (hk : 1 ≤ k)
    (J : Fin T → Finset V)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hJ_card : ∀ t : Fin T, (J t).card = k)
    {u v : Fin T} (hhard : (hardConflictGraph G k J).Adj u v) :
    (modConflictGraph G k J).Adj u v := by
  have hedge_lt : 256 * bipEdges G (J u) (J v) < k ^ 2 :=
    bipEdges_lt_of_hardConflictGraph_adj_of_inducedFree_cycleGraph_six
      hfree hk J hdisj hJ_ind hJ_card hhard
  have hpart : bipEdges G (J u) (J v) + bipNonedges G (J u) (J v) = k ^ 2 := by
    rw [bipEdges_add_bipNonedges, hJ_card u, hJ_card v, sq]
  have hk2_pos : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  refine ⟨hhard.1, ?_⟩
  omega

/-- **Global `modConflictGraph` Edge-Count Upper Bound from Cross-Block Non-Edges**:
If `(Finset.univ.offDiag.sum (fun p => bipNonedges G (J p.1) (J p.2))) ≤ B_non`, then the ordered
edge set `modPairs` of `modConflictGraph G k J` satisfies
`modPairs.card * (k ^ 2 + 1) ≤ 64 * B_non`. -/
theorem modConflictPairs_card_mul_sq_le
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T k B_non : ℕ} (J : Fin T → Finset V)
    (hB : ((Finset.univ : Finset (Fin T)).offDiag.sum
      (fun p => bipNonedges G (J p.1) (J p.2))) ≤ B_non) :
    let modPairs := ((Finset.univ : Finset (Fin T)).offDiag).filter
      (fun p : Fin T × Fin T => (modConflictGraph G k J).Adj p.1 p.2)
    modPairs.card * (k ^ 2 + 1) ≤ 64 * B_non := by
  intro modPairs
  have hsub : modPairs ⊆ (Finset.univ : Finset (Fin T)).offDiag :=
    Finset.filter_subset _ _
  calc modPairs.card * (k ^ 2 + 1)
      = ∑ _p ∈ modPairs, (k ^ 2 + 1) := by simp
    _ ≤ ∑ p ∈ modPairs, (64 * bipNonedges G (J p.1) (J p.2)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hadj := (Finset.mem_filter.mp hp).2
        have hgt := hadj.2
        omega
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin T)).offDiag,
          (64 * bipNonedges G (J p.1) (J p.2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = 64 * ((Finset.univ : Finset (Fin T)).offDiag.sum
          (fun p => bipNonedges G (J p.1) (J p.2))) := by rw [← Finset.mul_sum]
    _ ≤ 64 * B_non := Nat.mul_le_mul_left 64 hB

/-- **Sublinear Co-Degeneracy Regime (`65536 * D_star ≤ W.card`) Forces Ultra-Sparse
`modConflictGraph` (`< 1 / 32`) and Completely Refutes Branch A (`256 * |nonHardPairs| ≤ T ^ 2`)**:
Under the median half-core invariants `P_star ⊆ W`, `W.card < 4 * (univ.biUnion J).card`, and
`∑_{offDiag} bipNonedges ≤ 2 * D_star * P_star.card`, whenever **`65536 * D_star ≤ W.card`**:
1. `32 * modPairs.card < T ^ 2`,
2. `32 * hardPairs.card < T ^ 2`,
3. `32 * midPairs.card < T ^ 2`, and
4. For `2 ≤ T`, **`T ^ 2 < 256 * nonHardPairs.card`** (eliminating the sparse-`G` Branch A
   unconditionally!) and `31 * T ^ 2 < 32 * nonModPairs.card + 32 * T`. -/
theorem sublinear_degeneracy_forces_ultraSparse_modConflict_and_refutes_denseHard
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W P_star : Finset V} {D_star T k : ℕ}
    (hD_pos : 1 ≤ D_star) (hT_pos : 1 ≤ T) (hk : 1 ≤ k)
    (hPW : P_star ⊆ W)
    (J : Fin T → Finset V)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hJ_card : ∀ t : Fin T, (J t).card = k)
    (hW_cov : W.card < 4 * ((Finset.univ : Finset (Fin T)).biUnion J).card)
    (hEnon_cross :
      ((Finset.univ : Finset (Fin T)).offDiag.sum
        (fun p => bipNonedges G (J p.1) (J p.2))) ≤ 2 * D_star * P_star.card)
    (hsublin : 65536 * D_star ≤ W.card) :
    let OD := (Finset.univ : Finset (Fin T)).offDiag
    let modPairs := OD.filter (fun p : Fin T × Fin T => (modConflictGraph G k J).Adj p.1 p.2)
    let nonModPairs := OD.filter (fun p : Fin T × Fin T => ¬ (modConflictGraph G k J).Adj p.1 p.2)
    let hardPairs := OD.filter (fun p : Fin T × Fin T => (hardConflictGraph G k J).Adj p.1 p.2)
    let nonHardPairs := OD.filter (fun p : Fin T × Fin T => ¬ (hardConflictGraph G k J).Adj p.1 p.2)
    let midPairs := OD.filter (fun p : Fin T × Fin T =>
      (modConflictGraph G k J).Adj p.1 p.2 ∧ ¬ (hardConflictGraph G k J).Adj p.1 p.2)
    32 * modPairs.card < T ^ 2 ∧
    32 * hardPairs.card < T ^ 2 ∧
    32 * midPairs.card < T ^ 2 ∧
    31 * T ^ 2 < 32 * nonModPairs.card + 32 * T ∧
    (2 ≤ T → T ^ 2 < 256 * nonHardPairs.card) := by
  intro OD modPairs nonModPairs hardPairs nonHardPairs midPairs
  have hUJ_card : ((Finset.univ : Finset (Fin T)).biUnion J).card = T * k := by
    rw [Finset.card_biUnion hdisj]; simp [hJ_card]
  have hW_lt_4Tk : W.card < 4 * (T * k) := by rwa [← hUJ_card]
  have hP_le_W : P_star.card ≤ W.card := Finset.card_le_card hPW
  have hmod_le := modConflictPairs_card_mul_sq_le G (k := k) J hEnon_cross
  change modPairs.card * (k ^ 2 + 1) ≤ 64 * (2 * D_star * P_star.card) at hmod_le
  -- `32 * modPairs.card * k ^ 2 < T ^ 2 * k ^ 2`
  have hW_pos : 1 ≤ W.card := by omega
  have hk2_pos : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  have h32_mod_k2 : (32 * modPairs.card) * k ^ 2 < T ^ 2 * k ^ 2 := by
    have h1 : modPairs.card * k ^ 2 ≤ 128 * D_star * W.card := by
      calc modPairs.card * k ^ 2
          ≤ modPairs.card * (k ^ 2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ ≤ 64 * (2 * D_star * P_star.card) := hmod_le
        _ ≤ 64 * (2 * D_star * W.card) :=
            Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left (2 * D_star) hP_le_W)
        _ = 128 * D_star * W.card := by ring
    have h2 : 512 * (modPairs.card * k ^ 2) ≤ W.card ^ 2 := by
      calc 512 * (modPairs.card * k ^ 2)
          ≤ 512 * (128 * D_star * W.card) := Nat.mul_le_mul_left 512 h1
        _ = (65536 * D_star) * W.card := by ring
        _ ≤ W.card * W.card := Nat.mul_le_mul_right W.card hsublin
        _ = W.card ^ 2 := (sq W.card).symm
    have hW2_lt : W.card ^ 2 < 16 * (T ^ 2 * k ^ 2) := by
      calc W.card ^ 2 < (4 * (T * k)) ^ 2 :=
            Nat.pow_lt_pow_left hW_lt_4Tk (by decide)
        _ = 16 * (T ^ 2 * k ^ 2) := by ring
    have h16_lt : 16 * ((32 * modPairs.card) * k ^ 2) < 16 * (T ^ 2 * k ^ 2) := by
      calc 16 * ((32 * modPairs.card) * k ^ 2)
          = 512 * (modPairs.card * k ^ 2) := by ring
        _ ≤ W.card ^ 2 := h2
        _ < 16 * (T ^ 2 * k ^ 2) := hW2_lt
    exact Nat.lt_of_mul_lt_mul_left h16_lt
  have h32_mod : 32 * modPairs.card < T ^ 2 :=
    Nat.lt_of_mul_lt_mul_right h32_mod_k2
  have hhard_sub_mod : hardPairs ⊆ modPairs := by
    intro p hp
    obtain ⟨hpOD, hph⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpOD,
      hardConflictGraph_adj_imp_modConflictGraph_adj_of_inducedFree_cycleGraph_six
        hfree hk J hdisj hJ_ind hJ_card hph⟩
  have hmid_sub_mod : midPairs ⊆ modPairs :=
    fun _ hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have h32_hard : 32 * hardPairs.card < T ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 32 (Finset.card_le_card hhard_sub_mod)) h32_mod
  have h32_mid : 32 * midPairs.card < T ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 32 (Finset.card_le_card hmid_sub_mod)) h32_mod
  have hOD_card : OD.card + T = T ^ 2 := by
    have hc : OD.card = T * T - T := by simp [OD, Finset.offDiag_card]
    have hT_le : T ≤ T * T := by nlinarith
    rw [hc, sq]; omega
  have hpart_mod : modPairs.card + nonModPairs.card = OD.card :=
    Finset.card_filter_add_card_filter_not _
  have hpart_hard : hardPairs.card + nonHardPairs.card = OD.card :=
    Finset.card_filter_add_card_filter_not _
  refine ⟨h32_mod, h32_hard, h32_mid, by omega, fun hT2 => ?_⟩
  -- For `2 ≤ T`, `2 * T ≤ T ^ 2`, so `OD.card ≥ T ^ 2 / 2` while `hardPairs.card < T ^ 2 / 32`
  have h2T_le : 2 * T ≤ T ^ 2 := by nlinarith
  omega

/-! ## Part 2: `3`-Block `(> k / 4)` Complete Blockades & `(55 / 128)`-Density `(5 / 8)`-Hub Clusters in `(modConflictGraph)ᶜ` -/

/-- **Non-Mod Quotient Triangle Lifts to an Exact `3`-Block `(> k / 4)` Complete Blockade**:
In any `InducedFree (cycleGraph 6)` graph `G` (`1 ≤ k`, with **zero** global `α(G)` assumption),
any three distinct blocks `u₀, u₁, u₂ : Fin T` pairwise non-adjacent in `modConflictGraph G k J`
yield a `3`-block complete blockade `D' : Fin 3 → Finset V` (`IsCompleteBlockade G D'`) with
`D' 0 ⊆ J u₀`, `D' 1 ⊆ J u₁`, `D' 2 ⊆ J u₂`, and `k < 4 * (D' s).card` (hence `(D' s).Nonempty`)
for each `s : Fin 3`. -/
theorem triangle_nonMod_threeBlock_quarter_completeBlockade_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {T k : ℕ} (hk : 1 ≤ k)
    (J : Fin T → Finset V)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hJ_card : ∀ t : Fin T, (J t).card = k)
    {u₀ u₁ u₂ : Fin T} (h01 : u₀ ≠ u₁) (h12 : u₁ ≠ u₂) (h02 : u₀ ≠ u₂)
    (hnm01 : ¬ (modConflictGraph G k J).Adj u₀ u₁)
    (hnm12 : ¬ (modConflictGraph G k J).Adj u₁ u₂)
    (hnm02 : ¬ (modConflictGraph G k J).Adj u₀ u₂) :
    let u : Fin 3 → Fin T := ![u₀, u₁, u₂]
    ∃ D' : Fin 3 → Finset V,
      (∀ s : Fin 3, D' s ⊆ J (u s) ∧ (D' s).Nonempty ∧
        G.IsIndepSet ((D' s) : Set V) ∧ k < 4 * (D' s).card) ∧
      IsCompleteBlockade G D' := by
  intro u
  have hpair : ∀ {a b : Fin T}, a ≠ b → ¬ (modConflictGraph G k J).Adj a b →
      ∃ A B : Finset V, A ⊆ J a ∧ B ⊆ J b ∧
        5 * k < 8 * A.card ∧ 5 * k < 8 * B.card ∧ IsCompletePair G A B := by
    intro a b hab hnm
    have h64 : 64 * bipNonedges G (J a) (J b) ≤ k ^ 2 := by
      by_contra hgt
      exact hnm ⟨hab, by omega⟩
    have h8 : 8 ^ 2 * bipNonedges G (J a) (J b) ≤ (J a).card * (J b).card := by
      rw [hJ_card a, hJ_card b]
      calc 8 ^ 2 * bipNonedges G (J a) (J b)
          = 64 * bipNonedges G (J a) (J b) := by ring
        _ ≤ k ^ 2 := h64
        _ = k * k := sq k
    have hne_a : (J a).Nonempty := Finset.card_pos.mp (by rw [hJ_card a]; exact hk)
    have hne_b : (J b).Nonempty := Finset.card_pos.mp (by rw [hJ_card b]; exact hk)
    obtain ⟨A, hA, B, hB, _, _, hAc, hBc, hcp⟩ :=
      exists_highFraction_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
        hfree (m := 8) (by decide)
        (hdisj (Finset.mem_univ a) (Finset.mem_univ b) hab)
        (hJ_ind a) (hJ_ind b) hne_a hne_b h8
    rw [hJ_card a] at hAc
    rw [hJ_card b] at hBc
    exact ⟨A, B, hA, hB, by omega, by omega, hcp⟩
  obtain ⟨A01, B01, hA01, hB01, hcA01, hcB01, hcp01⟩ := hpair h01 hnm01
  obtain ⟨A12, B12, hA12, hB12, hcA12, hcB12, hcp12⟩ := hpair h12 hnm12
  obtain ⟨A02, B02, hA02, hB02, hcA02, hcB02, hcp02⟩ := hpair h02 hnm02
  let D0 := A01 ∩ A02
  let D1 := B01 ∩ A12
  let D2 := B12 ∩ B02
  let D' : Fin 3 → Finset V := ![D0, D1, D2]
  have hinter_gt : ∀ {X Y : Finset V} {t : Fin T},
      X ⊆ J t → Y ⊆ J t → 5 * k < 8 * X.card → 5 * k < 8 * Y.card →
      k < 4 * (X ∩ Y).card := by
    intro X Y t hX hY hcX hcY
    have hiu := Finset.card_inter_add_card_union X Y
    have hu_le : (X ∪ Y).card ≤ k := by
      rw [← hJ_card t]
      exact Finset.card_le_card (Finset.union_subset hX hY)
    omega
  have hc0 : k < 4 * D0.card := hinter_gt hA01 hA02 hcA01 hcA02
  have hc1 : k < 4 * D1.card := hinter_gt hB01 hA12 hcB01 hcA12
  have hc2 : k < 4 * D2.card := hinter_gt hB12 hB02 hcB12 hcB02
  have hcp_sub : ∀ {X Y X' Y' : Finset V},
      X' ⊆ X → Y' ⊆ Y → IsCompletePair G X Y → IsCompletePair G X' Y' := by
    rintro X Y X' Y' hX' hY' ⟨hd, hadj⟩
    exact ⟨Disjoint.mono hX' hY' hd, fun x hx y hy => hadj x (hX' hx) y (hY' hy)⟩
  have hcp_symm : ∀ {X Y : Finset V}, IsCompletePair G X Y → IsCompletePair G Y X := by
    rintro X Y ⟨hd, hadj⟩
    exact ⟨hd.symm, fun y hy x hx => (hadj x hx y hy).symm⟩
  have hcomp01 : IsCompletePair G D0 D1 :=
    hcp_sub Finset.inter_subset_left Finset.inter_subset_left hcp01
  have hcomp12 : IsCompletePair G D1 D2 :=
    hcp_sub Finset.inter_subset_right Finset.inter_subset_left hcp12
  have hcomp02 : IsCompletePair G D0 D2 :=
    hcp_sub Finset.inter_subset_right Finset.inter_subset_right hcp02
  have hc0_pos : 1 ≤ D0.card := by omega
  have hc1_pos : 1 ≤ D1.card := by omega
  have hc2_pos : 1 ≤ D2.card := by omega
  refine ⟨D', ?_, ?_⟩
  · intro s
    fin_cases s <;> dsimp only [D', u, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have hsub : D0 ⊆ J u₀ := Finset.inter_subset_left.trans hA01
      exact ⟨hsub, Finset.card_pos.mp hc0_pos,
        (hJ_ind u₀).mono (Finset.coe_subset.mpr hsub), hc0⟩
    · have hsub : D1 ⊆ J u₁ := Finset.inter_subset_left.trans hB01
      exact ⟨hsub, Finset.card_pos.mp hc1_pos,
        (hJ_ind u₁).mono (Finset.coe_subset.mpr hsub), hc1⟩
    · change D2 ⊆ J u₂ ∧ _
      have hsub : D2 ⊆ J u₂ := Finset.inter_subset_left.trans hB12
      exact ⟨hsub, Finset.card_pos.mp hc2_pos,
        (hJ_ind u₂).mono (Finset.coe_subset.mpr hsub), hc2⟩
  · intro s₁ s₂ hne
    fin_cases s₁ <;> fin_cases s₂
    all_goals try exact (hne rfl).elim
    all_goals dsimp only [D', Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hcomp01
    · change IsCompletePair G D0 D2; exact hcomp02
    · exact hcp_symm hcomp01
    · change IsCompletePair G D1 D2; exact hcomp12
    · change IsCompletePair G D2 D0; exact hcp_symm hcomp02
    · change IsCompletePair G D2 D1; exact hcp_symm hcomp12

/-- **Ultra-Sparse `modConflictGraph` (`32 * |modPairs| < T ^ 2`, `4 ≤ T`) Simultaneously Yields a
`3`-Block `(> k / 4)` Complete Blockade AND a `(55 / 128) T` Macroscopic `(5 / 8)`-Hub Cluster**:
Whenever `32 * modPairs.card < T ^ 2` (`4 ≤ T`, `1 ≤ k`) on a pairwise-disjoint `k`-independent
packing `J : Fin T → Finset V` inside `W`:
1. `(modConflictGraph G k J)ᶜ` contains a triangle `(u₀, u₁, u₂)`, producing an exact `3`-block
   complete blockade `D' : Fin 3 → Finset V` inside `W` with `k < 4 * (D' s).card` (`3 ≤ subCliqueNum G W`),
2. An optimal hub vertex `x₀ ∈ J u₀` is simultaneously complete to `S_good.card` (`55 * T < 128 * S_good.card`,
   over `42%` of **all** blocks!) pairwise-disjoint independent sub-blocks `B_sub v ⊆ J v` (`v ∈ S_good`)
   each of size `5 * k < 8 * (B_sub v).card`, placing **`275 * T * k < 1024 * |(S_good.biUnion B_sub)|`**
   vertices inside `W.filter (G.Adj x₀ ·)`! -/
theorem ultraSparse_modConflict_fiveEighths_hub_and_triangle_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {T k : ℕ} (hT4 : 4 ≤ T) (hk : 1 ≤ k)
    (J : Fin T → Finset V)
    (hJW : ∀ t : Fin T, J t ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hJ_card : ∀ t : Fin T, (J t).card = k)
    (h32_mod :
      32 * (((Finset.univ : Finset (Fin T)).offDiag).filter
        (fun p : Fin T × Fin T => (modConflictGraph G k J).Adj p.1 p.2)).card < T ^ 2) :
    (∃ D' : Fin 3 → Finset V,
      (∀ s : Fin 3, D' s ⊆ W ∧ (D' s).Nonempty ∧
        G.IsIndepSet ((D' s) : Set V) ∧ k < 4 * (D' s).card) ∧
      IsCompleteBlockade G D') ∧
    (∃ (u₀ : Fin T) (x₀ : V) (S_good : Finset (Fin T)) (B_sub : Fin T → Finset V),
      x₀ ∈ J u₀ ∧ u₀ ∉ S_good ∧
      55 * T < 128 * S_good.card ∧
      (∀ v ∈ S_good, ¬ (modConflictGraph G k J).Adj u₀ v ∧
        B_sub v ⊆ J v ∧ (B_sub v).Nonempty ∧
        5 * k < 8 * (B_sub v).card ∧
        B_sub v ⊆ W.filter (fun w => G.Adj x₀ w)) ∧
      275 * (T * k) < 1024 * (S_good.biUnion B_sub).card ∧
      1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W) := by
  let OD := (Finset.univ : Finset (Fin T)).offDiag
  let modPairs := OD.filter (fun p : Fin T × Fin T => (modConflictGraph G k J).Adj p.1 p.2)
  let nonModPairs := OD.filter (fun p : Fin T × Fin T => ¬ (modConflictGraph G k J).Adj p.1 p.2)
  have hmod_lt : 32 * modPairs.card < T ^ 2 := h32_mod
  have hOD_card : OD.card + T = T ^ 2 := by
    have hc : OD.card = T * T - T := by simp [OD, Finset.offDiag_card]
    have hT_le : T ≤ T * T := Nat.le_mul_self T
    rw [hc, sq]; omega
  have hpart_mod : modPairs.card + nonModPairs.card = OD.card :=
    Finset.card_filter_add_card_filter_not _
  have h11_16_tot : 11 * T ^ 2 < 16 * nonModPairs.card := by
    have h4T : 4 * T ≤ T ^ 2 := by
      calc 4 * T ≤ T * T := Nat.mul_le_mul_right T hT4
        _ = T ^ 2 := (sq T).symm
    omega
  let N_mod : Fin T → Finset (Fin T) := fun u =>
    (Finset.univ.erase u).filter (fun v => ¬ (modConflictGraph G k J).Adj u v)
  have hsum_N : nonModPairs.card = ∑ u : Fin T, (N_mod u).card := by
    let rowMap : Fin T → Finset (Fin T × Fin T) := fun u =>
      (N_mod u).image (fun v => (u, v))
    have hbij : nonModPairs = (Finset.univ : Finset (Fin T)).biUnion rowMap := by
      ext ⟨u, v⟩
      simp only [nonModPairs, OD, rowMap, N_mod, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_univ, true_and, and_true, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, hnm⟩; exact ⟨u, v, ⟨hne.symm, hnm⟩, rfl, rfl⟩
      · rintro ⟨u', v', ⟨hne, hnm⟩, rfl, rfl⟩; exact ⟨hne.symm, hnm⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      exact Finset.card_image_of_injective (N_mod u) (fun _ _ h => (Prod.mk.inj h).2)
    · intro u₁ _ u₂ _ hne
      change Disjoint (rowMap u₁) (rowMap u₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨v₁, _, hp1_eq⟩ := Finset.mem_image.mp hp1
      obtain ⟨v₂, _, hp2_eq⟩ := Finset.mem_image.mp hp2
      exact hne ((Prod.mk.inj (hp1_eq.trans hp2_eq.symm)).1)
  have hex_u₀ : ∃ u₀ : Fin T, 11 * T < 16 * (N_mod u₀).card := by
    by_contra hno
    push Not at hno
    have hle : 16 * nonModPairs.card ≤ 11 * T ^ 2 := by
      rw [hsum_N, Finset.mul_sum]
      calc ∑ u : Fin T, 16 * (N_mod u).card
          ≤ ∑ _u : Fin T, (11 * T) := Finset.sum_le_sum (fun u _ => hno u)
        _ = T * (11 * T) := by simp
        _ = 11 * T ^ 2 := by ring
    omega
  obtain ⟨u₀, hu₀_deg⟩ := hex_u₀
  let S₀ := N_mod u₀
  have hS₀_gt : 11 * T < 16 * S₀.card := hu₀_deg
  have hS₀_ge3 : 3 ≤ S₀.card := by omega
  -- Prove `S₀` contains a non-edge `(u₁, u₂)` of `modConflictGraph` (forming a triangle with `u₀`)
  have hex_edge_S₀ : ∃ u₁ ∈ S₀, ∃ u₂ ∈ S₀, u₁ ≠ u₂ ∧ ¬ (modConflictGraph G k J).Adj u₁ u₂ := by
    by_contra hno_e
    push Not at hno_e
    have hsub_mod : S₀.offDiag ⊆ modPairs := by
      intro p hp
      obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩,
        hno_e p.1 hp1 p.2 hp2 hne⟩
    have hoff_le : S₀.card * (S₀.card - 1) ≤ modPairs.card := by
      have h1 := Finset.card_le_card hsub_mod
      rw [Finset.offDiag_card] at h1
      have h2 : S₀.card * (S₀.card - 1) = S₀.card * S₀.card - S₀.card := by
        cases hSc : S₀.card with
        | zero => simp
        | succ n =>
          simp only [Nat.add_sub_cancel]
          have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
          rw [hmul, Nat.add_sub_cancel]
      omega
    have h3s : 2 * S₀.card ≤ 3 * (S₀.card - 1) := by omega
    have hmul1 : 256 * S₀.card ^ 2 ≤ 384 * modPairs.card := by
      calc 256 * S₀.card ^ 2
          = 128 * S₀.card * (2 * S₀.card) := by ring
        _ ≤ 128 * S₀.card * (3 * (S₀.card - 1)) := Nat.mul_le_mul_left _ h3s
        _ = 384 * (S₀.card * (S₀.card - 1)) := by ring
        _ ≤ 384 * modPairs.card := Nat.mul_le_mul_left 384 hoff_le
    have hmul2 : 121 * T ^ 2 < 256 * S₀.card ^ 2 := by
      calc 121 * T ^ 2 = (11 * T) ^ 2 := by ring
        _ < (16 * S₀.card) ^ 2 := Nat.pow_lt_pow_left hS₀_gt (by decide)
        _ = 256 * S₀.card ^ 2 := by ring
    omega
  obtain ⟨u₁, hu₁S₀, u₂, hu₂S₀, h12, hnm12⟩ := hex_edge_S₀
  have h01 : u₀ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp hu₁S₀).1).1.symm
  have h02 : u₀ ≠ u₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp hu₂S₀).1).1.symm
  have hnm01 : ¬ (modConflictGraph G k J).Adj u₀ u₁ := (Finset.mem_filter.mp hu₁S₀).2
  have hnm02 : ¬ (modConflictGraph G k J).Adj u₀ u₂ := (Finset.mem_filter.mp hu₂S₀).2
  obtain ⟨D_tri, hD_tri_props, hD_tri_comp⟩ :=
    triangle_nonMod_threeBlock_quarter_completeBlockade_of_inducedFree_cycleGraph_six
      hfree hk J hdisj hJ_ind hJ_card h01 h12 h02 hnm01 hnm12 hnm02
  have htri_W : ∃ D' : Fin 3 → Finset V,
      (∀ s : Fin 3, D' s ⊆ W ∧ (D' s).Nonempty ∧
        G.IsIndepSet ((D' s) : Set V) ∧ k < 4 * (D' s).card) ∧
      IsCompleteBlockade G D' := by
    refine ⟨D_tri, fun s => ?_, hD_tri_comp⟩
    obtain ⟨hsub, hne, hind, hcard4⟩ := hD_tri_props s
    exact ⟨hsub.trans (hJW _), hne, hind, hcard4⟩
  -- Double-count `(> 5 / 8) * k` complete pairs across `S₀ = N_mod u₀`
  have hex_58 : ∀ v : Fin T, ∃ A' B' : Finset V,
      (v ∈ S₀ → A' ⊆ J u₀ ∧ B' ⊆ J v ∧ A'.Nonempty ∧ B'.Nonempty ∧
        5 * k < 8 * A'.card ∧ 5 * k < 8 * B'.card ∧ IsCompletePair G A' B') := by
    intro v
    by_cases hv : v ∈ S₀
    · have huv : u₀ ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1.symm
      have hnm : ¬ (modConflictGraph G k J).Adj u₀ v := (Finset.mem_filter.mp hv).2
      have h64 : 64 * bipNonedges G (J u₀) (J v) ≤ k ^ 2 := by
        by_contra hgt; exact hnm ⟨huv, by omega⟩
      have h8 : 8 ^ 2 * bipNonedges G (J u₀) (J v) ≤ (J u₀).card * (J v).card := by
        rw [hJ_card u₀, hJ_card v]
        calc 8 ^ 2 * bipNonedges G (J u₀) (J v) = 64 * bipNonedges G (J u₀) (J v) := by ring
          _ ≤ k ^ 2 := h64
          _ = k * k := sq k
      have hne0 : (J u₀).Nonempty := Finset.card_pos.mp (by rw [hJ_card u₀]; exact hk)
      have hnev : (J v).Nonempty := Finset.card_pos.mp (by rw [hJ_card v]; exact hk)
      obtain ⟨A', hA', B', hB', hAne, hBne, hAc, hBc, hcp⟩ :=
        exists_highFraction_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
          hfree (m := 8) (by decide)
          (hdisj (Finset.mem_univ u₀) (Finset.mem_univ v) huv)
          (hJ_ind u₀) (hJ_ind v) hne0 hnev h8
      rw [hJ_card u₀] at hAc
      rw [hJ_card v] at hBc
      exact ⟨A', B', fun _ => ⟨hA', hB', hAne, hBne, by omega, by omega, hcp⟩⟩
    · exact ⟨∅, ∅, fun h => (hv h).elim⟩
  choose A_sub B_sub h58_spec using hex_58
  let deg_x : V → ℕ := fun x => (S₀.filter (fun v => x ∈ A_sub v)).card
  have hdouble : (∑ x ∈ J u₀, deg_x x) = ∑ v ∈ S₀, (A_sub v).card := by
    have hL : ∀ x ∈ J u₀, deg_x x = ∑ v ∈ S₀, (if x ∈ A_sub v then 1 else 0) := by
      intro x _; dsimp only [deg_x]; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (h58_spec v hv).1]
  have hJu₀_ne : (J u₀).Nonempty := Finset.card_pos.mp (by rw [hJ_card u₀]; exact hk)
  obtain ⟨x₀, hx₀J, hx₀_max⟩ := (J u₀).exists_max_image deg_x hJu₀_ne
  let S_good := S₀.filter (fun v => x₀ ∈ A_sub v)
  have h5_8_Sg : 5 * S₀.card < 8 * S_good.card := by
    have h1 : S₀.card * (5 * k) < 8 * (∑ v ∈ S₀, (A_sub v).card) := by
      have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
      calc S₀.card * (5 * k) = ∑ _v ∈ S₀, (5 * k) := by simp
        _ < ∑ v ∈ S₀, (8 * (A_sub v).card) :=
            Finset.sum_lt_sum_of_nonempty hS₀_ne (fun v hv => (h58_spec v hv).2.2.2.2.1)
        _ = 8 * ∑ v ∈ S₀, (A_sub v).card := by rw [← Finset.mul_sum]
    have h2 : ∑ v ∈ S₀, (A_sub v).card ≤ k * S_good.card := by
      rw [← hdouble]
      calc ∑ x ∈ J u₀, deg_x x
          ≤ ∑ _x ∈ J u₀, deg_x x₀ := Finset.sum_le_sum (fun x hx => hx₀_max x hx)
        _ = (J u₀).card * S_good.card := by simp [S_good, deg_x]
        _ = k * S_good.card := by rw [hJ_card u₀]
    have hmul_k : k * (5 * S₀.card) < k * (8 * S_good.card) := by
      calc k * (5 * S₀.card) = S₀.card * (5 * k) := by ring
        _ < 8 * (∑ v ∈ S₀, (A_sub v).card) := h1
        _ ≤ 8 * (k * S_good.card) := Nat.mul_le_mul_left 8 h2
        _ = k * (8 * S_good.card) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul_k
  have h55_128 : 55 * T < 128 * S_good.card := by
    calc 55 * T = 5 * (11 * T) := by ring
      _ < 5 * (16 * S₀.card) := Nat.mul_lt_mul_of_pos_left hS₀_gt (by decide)
      _ = 16 * (5 * S₀.card) := by ring
      _ < 16 * (8 * S_good.card) := Nat.mul_lt_mul_of_pos_left h5_8_Sg (by decide)
      _ = 128 * S_good.card := by ring
  have hu₀_not_Sg : u₀ ∉ S_good := fun h =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1 rfl
  have hSg_props : ∀ v ∈ S_good, ¬ (modConflictGraph G k J).Adj u₀ v ∧
      B_sub v ⊆ J v ∧ (B_sub v).Nonempty ∧
      5 * k < 8 * (B_sub v).card ∧
      B_sub v ⊆ W.filter (fun w => G.Adj x₀ w) := by
    intro v hv
    obtain ⟨hvS₀, hx₀Av⟩ := Finset.mem_filter.mp hv
    have hsp := h58_spec v hvS₀
    refine ⟨(Finset.mem_filter.mp hvS₀).2, hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2.2.1, fun w hw => ?_⟩
    exact Finset.mem_filter.mpr ⟨hJW v (hsp.2.1 hw), hsp.2.2.2.2.2.2.2 x₀ hx₀Av w hw⟩
  have hdisj_B : (S_good : Set (Fin T)).PairwiseDisjoint B_sub := by
    intro v₁ hv₁ v₂ hv₂ hne
    exact Disjoint.mono (hSg_props v₁ hv₁).2.1 (hSg_props v₂ hv₂).2.1
      (hdisj (Finset.mem_univ v₁) (Finset.mem_univ v₂) hne)
  have hunion_275 : 275 * (T * k) < 1024 * (S_good.biUnion B_sub).card := by
    have hbi_eq : (S_good.biUnion B_sub).card = ∑ v ∈ S_good, (B_sub v).card :=
      Finset.card_biUnion hdisj_B
    have hSg_ne : S_good.Nonempty := Finset.card_pos.mp (by omega)
    have hsum8 : S_good.card * (5 * k) < 8 * (S_good.biUnion B_sub).card := by
      rw [hbi_eq]
      calc S_good.card * (5 * k) = ∑ _v ∈ S_good, (5 * k) := by simp
        _ < ∑ v ∈ S_good, (8 * (B_sub v).card) :=
            Finset.sum_lt_sum_of_nonempty hSg_ne (fun v hv => (hSg_props v hv).2.2.2.1)
        _ = 8 * ∑ v ∈ S_good, (B_sub v).card := by rw [← Finset.mul_sum]
    calc 275 * (T * k) = (55 * T) * (5 * k) := by ring
      _ < (128 * S_good.card) * (5 * k) :=
          Nat.mul_lt_mul_of_pos_right h55_128 (by omega)
      _ = 128 * (S_good.card * (5 * k)) := by ring
      _ < 128 * (8 * (S_good.biUnion B_sub).card) :=
          Nat.mul_lt_mul_of_pos_left hsum8 (by decide)
      _ = 1024 * (S_good.biUnion B_sub).card := by ring
  have hcl_ext : 1 + subCliqueNum G (S_good.biUnion B_sub) ≤ subCliqueNum G W := by
    let U_cl := S_good.biUnion B_sub
    obtain ⟨C, hC_sub, hC_cl, hC_card⟩ := exists_isClique_card_eq_subCliqueNum G U_cl
    have hUcl_nbr : U_cl ⊆ W.filter (fun w => G.Adj x₀ w) :=
      Finset.biUnion_subset.mpr (fun v hv => (hSg_props v hv).2.2.2.2)
    have hx₀W : x₀ ∈ W := hJW u₀ hx₀J
    have hx₀_not_C : x₀ ∉ C := fun h =>
      G.loopless.irrefl x₀ (Finset.mem_filter.mp (hUcl_nbr (hC_sub h))).2
    have hins_W : insert x₀ C ⊆ W :=
      Finset.insert_subset hx₀W (hC_sub.trans (hUcl_nbr.trans (Finset.filter_subset _ W)))
    have hins_cl : G.IsClique ((insert x₀ C : Finset V) : Set V) := by
      intro y₁ hy₁ y₂ hy₂ hne12
      rw [Finset.mem_coe] at hy₁ hy₂
      rcases Finset.mem_insert.mp hy₁ with rfl | hy₁C <;>
        rcases Finset.mem_insert.mp hy₂ with rfl | hy₂C
      · exact (hne12 rfl).elim
      · exact (Finset.mem_filter.mp (hUcl_nbr (hC_sub hy₂C))).2
      · exact ((Finset.mem_filter.mp (hUcl_nbr (hC_sub hy₁C))).2).symm
      · exact hC_cl hy₁C hy₂C hne12
    have hle := card_le_subCliqueNum_of_subset hins_W hins_cl
    rw [Finset.card_insert_of_notMem hx₀_not_C, hC_card] at hle
    dsimp only [U_cl] at hle
    omega
  exact ⟨htri_W, u₀, x₀, S_good, B_sub, hx₀J, hu₀_not_Sg, h55_128, hSg_props, hunion_275, hcl_ext⟩

/-! ## Part 3: Constant-Density (`|W| < 65536 D_star`) `|W|`-Independent Log-Free Lock & Unified Regime I / II Closure -/

/-- **Constant-Density (`W.card < 65536 * D_star`) `|W|`-Independent Log-Free Supersaturation Lock**:
Whenever `W.card < 65536 * D_star` on a `D_star`-minimum-non-degree half-core `S_star ⊆ W`
(`W.card < 2 * S_star.card`, `2 ≤ subIndepNum G W ≤ a`, `2 * a ≤ D_star`,
`4 * a ^ 2 * S_star.card ≤ D_star ^ 2`), the truncated-Markov dyadic factor is bounded by the
**`|W|`-independent** quantity `L_const := Nat.log 2 (8 * 65536 ^ 3 * a ^ 3) + 3`, yielding:
1. A `(1 / 2)`-multiplicative drop `A_star ⊆ W` with
   `W.card ≤ 32 * 65536 ^ 3 * a ^ 3 * L_const * A_star.card`,
2. Mirsky's `√α`-clique bound `subIndepNum G W ≤ 32 * (subCliqueNum G W) ^ 2`, **or**
3. A `√(α / 2)`-chain-drop `Z ⊆ W` with
   `W.card ≤ 64 * 65536 ^ 3 * a ^ 3 * L_const * Z.card` — with **zero `|W|` dependence** in the
   relative size ratio `|W| / |Z|`! -/
theorem constDensity_logFree_supersaturated_dichotomy_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W S_star : Finset V} (hSW : S_star ⊆ W) (hS_half : W.card < 2 * S_star.card)
    {a D_star : ℕ} (hD_pos : 1 ≤ D_star)
    (hW_ge2 : 2 ≤ subIndepNum G W) (hW_ind : subIndepNum G W ≤ a)
    (hS_minD : ∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)
    (h2a_le_D : 2 * a ≤ D_star) (h4a2S_le_D2 : 4 * a ^ 2 * S_star.card ≤ D_star ^ 2)
    (hconst_D : W.card < 65536 * D_star) :
    let L_const := Nat.log 2 (8 * 65536 ^ 3 * a ^ 3) + 3
    (∃ A_star ⊆ W, A_star.Nonempty ∧
      W.card ≤ 32 * 65536 ^ 3 * a ^ 3 * L_const * A_star.card ∧
      2 * subIndepNum G A_star ≤ subIndepNum G W) ∨
    subIndepNum G W ≤ 32 * (subCliqueNum G W) ^ 2 ∨
    (∃ Z ⊆ W, Z.Nonempty ∧
      W.card ≤ 64 * 65536 ^ 3 * a ^ 3 * L_const * Z.card ∧
      subIndepNum G Z + Nat.sqrt (subIndepNum G W / 2) ≤ subIndepNum G W) := by
  intro L_const
  have hS_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
  have hW3_le : W.card ^ 3 ≤ 65536 ^ 3 * D_star ^ 3 := by
    calc W.card ^ 3 ≤ (65536 * D_star) ^ 3 := Nat.pow_le_pow_left hconst_D.le 3
      _ = 65536 ^ 3 * D_star ^ 3 := by ring
  have hD3_pos : 1 ≤ D_star ^ 3 := Nat.one_le_pow 3 D_star hD_pos
  have hquot_le : (8 * a ^ 3 * W.card ^ 3) / D_star ^ 3 ≤ 8 * 65536 ^ 3 * a ^ 3 := by
    refine (Nat.div_le_iff_le_mul_add_pred hD3_pos).mpr ?_
    have hmul : 8 * a ^ 3 * W.card ^ 3 ≤ D_star ^ 3 * (8 * 65536 ^ 3 * a ^ 3) := by
      calc 8 * a ^ 3 * W.card ^ 3
          ≤ 8 * a ^ 3 * (65536 ^ 3 * D_star ^ 3) := Nat.mul_le_mul_left _ hW3_le
        _ = D_star ^ 3 * (8 * 65536 ^ 3 * a ^ 3) := by ring
    exact hmul.trans (Nat.le_add_right _ _)
  have hL_le : Nat.log 2 ((8 * a ^ 3 * W.card ^ 3) / D_star ^ 3) + 3 ≤ L_const :=
    Nat.add_le_add_right (Nat.log_mono_right (b := 2) hquot_le) 3
  rcases logFree_supersaturated_sqrtClique_or_drop_of_inducedFree_cycleGraph_six
      hfree hSW hS_ne hW_ge2 hW_ind hS_minD h2a_le_D h4a2S_le_D2 with
    ⟨A_star, hAW, hAne, hA_bound, hA_drop⟩ | hmirsky | ⟨Z, hZW, hZne, hZ_bound, hZ_drop⟩
  · left
    refine ⟨A_star, hAW, hAne, ?_, hA_drop⟩
    by_cases hW0 : W.card = 0
    · rw [hW0]; exact Nat.zero_le _
    · have hW2_pos : 1 ≤ W.card ^ 2 := Nat.one_le_pow 2 W.card (Nat.pos_of_ne_zero hW0)
      have h1 : W.card ^ 3 ≤
          (32 * 65536 ^ 3 * a ^ 3 * L_const * A_star.card) * W.card ^ 2 := by
        calc W.card ^ 3 ≤ 65536 ^ 3 * D_star ^ 3 := hW3_le
          _ ≤ 65536 ^ 3 *
                (32 * a ^ 3 * (Nat.log 2 ((8 * a ^ 3 * W.card ^ 3) / D_star ^ 3) + 3) *
                  W.card ^ 2 * A_star.card) :=
              Nat.mul_le_mul_left _ hA_bound
          _ ≤ 65536 ^ 3 * (32 * a ^ 3 * L_const * W.card ^ 2 * A_star.card) := by
              refine Nat.mul_le_mul_left _ ?_
              exact Nat.mul_le_mul_right A_star.card
                (Nat.mul_le_mul_right (W.card ^ 2) (Nat.mul_le_mul_left (32 * a ^ 3) hL_le))
          _ = (32 * 65536 ^ 3 * a ^ 3 * L_const * A_star.card) * W.card ^ 2 := by ring
      have hrew : W.card * W.card ^ 2 = W.card ^ 3 := by ring
      exact Nat.le_of_mul_le_mul_right (hrew.symm ▸ h1) hW2_pos
  · exact Or.inr (Or.inl hmirsky)
  · right; right
    refine ⟨Z, hZW, hZne, ?_, hZ_drop⟩
    by_cases hW0 : W.card = 0
    · rw [hW0]; exact Nat.zero_le _
    · have hW2_pos : 1 ≤ W.card ^ 2 := Nat.one_le_pow 2 W.card (Nat.pos_of_ne_zero hW0)
      have h1 : W.card ^ 3 ≤
          (64 * 65536 ^ 3 * a ^ 3 * L_const * Z.card) * W.card ^ 2 := by
        calc W.card ^ 3 ≤ 65536 ^ 3 * D_star ^ 3 := hW3_le
          _ ≤ 65536 ^ 3 *
                (64 * a ^ 3 * (Nat.log 2 ((8 * a ^ 3 * W.card ^ 3) / D_star ^ 3) + 3) *
                  W.card ^ 2 * Z.card) :=
              Nat.mul_le_mul_left _ hZ_bound
          _ ≤ 65536 ^ 3 * (64 * a ^ 3 * L_const * W.card ^ 2 * Z.card) := by
              refine Nat.mul_le_mul_left _ ?_
              exact Nat.mul_le_mul_right Z.card
                (Nat.mul_le_mul_right (W.card ^ 2) (Nat.mul_le_mul_left (64 * a ^ 3) hL_le))
          _ = (64 * 65536 ^ 3 * a ^ 3 * L_const * Z.card) * W.card ^ 2 := by ring
      have hrew : W.card * W.card ^ 2 = W.card ^ 3 := by ring
      exact Nat.le_of_mul_le_mul_right (hrew.symm ▸ h1) hW2_pos

/-- **Unified Sublinear-NonMod (`65536 D_star ≤ |W|`) vs. Constant-Density (`|W| < 65536 D_star`)
Two-Regime Closure for `HasErdosHajnalProperty (cycleGraph 6)`**:
Splits every surviving active node `W` (`M₁ ≥ 256`, `K₀ ≥ 64`, decoupled `E ≥ max(...)`) into two
exact regimes:
* **Regime I (`65536 * D_star ≤ W.card`)**: `32 * |modPairs| < T ^ 2` and `32 * |hardPairs| < T ^ 2`
  (Branch A is completely eliminated; `(modConflictGraph)ᶜ` covers `> 31 / 32` of all block pairs,
  and whenever `4 ≤ T` simultaneously yields a `3`-block `(> k / 4)` complete blockade AND a
  `(55 / 128) T` hub cluster of `(> 5 / 8) k` independent sub-blocks with `(15 / 16)`-persistence
  `15 * α(W) < 16 * α(N_W(x₀))` once `(c * Real.log (4096 / 275)) / (- Real.log (15 / 16)) ≤ E`!).
* **Regime II (`W.card < 65536 * D_star`)**: constant non-edge density `D_star > |W| / 65536` locked
  simultaneously with Phase 22's radius-`2` `2`-packing BFS core (Branch A) or `(15 / 16)`-persistent
  hub-cluster bundle (Branch B). -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_sublinearNonMod_or_constDensity_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 64 ≤ K₀) (hM₁ : 256 ≤ M₁)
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
            (∀ u : Fin 6 → Fin T, Function.Injective u →
              ¬ ((∀ i j : Fin 6, (cycleGraph 6).Adj i j →
                    ¬ (modConflictGraph H k J).Adj (u i) (u j)) ∧
                 (∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
                    (hardConflictGraph H k J).Adj (u i) (u j)))) →
            ((65536 * D_star ≤ W.card ∧
              32 * (((Finset.univ : Finset (Fin T)).offDiag).filter
                (fun p : Fin T × Fin T => (modConflictGraph H k J).Adj p.1 p.2)).card < T ^ 2 ∧
              32 * (((Finset.univ : Finset (Fin T)).offDiag).filter
                (fun p : Fin T × Fin T => (hardConflictGraph H k J).Adj p.1 p.2)).card < T ^ 2 ∧
              (4 ≤ T →
                (∃ D' : Fin 3 → Finset (Fin m),
                  (∀ s : Fin 3, D' s ⊆ W ∧ (D' s).Nonempty ∧
                    H.IsIndepSet ((D' s) : Set (Fin m)) ∧ k < 4 * (D' s).card) ∧
                  IsCompleteBlockade H D') ∧
                (∃ (u₀ : Fin T) (x₀ : Fin m) (S_good : Finset (Fin T))
                  (B_sub : Fin T → Finset (Fin m)),
                  x₀ ∈ J u₀ ∧ u₀ ∉ S_good ∧
                  55 * T < 128 * S_good.card ∧
                  (∀ v ∈ S_good, ¬ (modConflictGraph H k J).Adj u₀ v ∧
                    B_sub v ⊆ J v ∧ (B_sub v).Nonempty ∧
                    5 * k < 8 * (B_sub v).card ∧
                    B_sub v ⊆ W.filter (fun w => H.Adj x₀ w)) ∧
                  275 * (T * k) < 1024 * (S_good.biUnion B_sub).card ∧
                  1 + subCliqueNum H (S_good.biUnion B_sub) ≤ subCliqueNum H W ∧
                  15 * subIndepNum H W < 16 * subIndepNum H (W.filter (fun w => H.Adj x₀ w))))) ∨
             (W.card < 65536 * D_star ∧
              ((∃ (U' C_star P_dom : Finset (Fin m)) (r_star : Fin m),
                  C_star ⊆ U' ∧ U' ⊆ Finset.univ.biUnion J ∧
                  W.card < 8 * U'.card ∧ 7 * U'.card < 8 * C_star.card ∧
                  (∀ u ∈ U', 32 * (U'.filter (fun w => H.Adj u w)).card < U'.card) ∧
                  IsAnticompletePair H C_star (U' \ C_star) ∧
                  (∀ r₀ ∈ C_star, ∃ t : ℕ, 2 ≤ t ∧ t ≤ U'.card ∧
                    8 * (iteratedBall H U' {r₀} (t - 1)).card < U'.card ∧
                    8 * (U' \ iteratedBall H U' {r₀} (t + 1)).card < U'.card ∧
                    3 * U'.card <
                      4 * (iteratedBall H U' {r₀} (t + 1) \ iteratedBall H U' {r₀} (t - 1)).card) ∧
                  P_dom ⊆ C_star ∧ r_star ∈ P_dom ∧
                  1 ≤ P_dom.card ∧ P_dom.card ≤ subIndepNum H W ∧
                  H.IsIndepSet (P_dom : Set (Fin m)) ∧
                  ((P_dom : Set (Fin m)).PairwiseDisjoint (fun u => iteratedBall H U' {u} 1)) ∧
                  C_star ⊆ P_dom.biUnion (fun u => iteratedBall H U' {u} 2) ∧
                  C_star.card ≤ subIndepNum H W * (iteratedBall H U' {r_star} 2).card) ∨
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
                  15 * subIndepNum H W < 16 * subIndepNum H (W.filter (fun w => H.Adj x₀ w)))))) →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
              2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
              IsCompleteBlockade H D' ∧
              (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
            (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
              (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
                (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  refine hasErdosHajnalProperty_cycleGraph_six_of_radiusTwoBfs_and_hubPersistence_closure
    hK (K₀ := K₀) (M₁ := M₁) hK₀ hM₁ hc_pos hc_le hKc_le2 hE_drop hE_pure hE_hub ?_
  intro _δ _c_c4 m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ hW_ind hW_act hloc_pure _k D_star T P_star S_star J
    hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
    hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 hdich22
  let k := Nat.floor ((15 / 16 : ℝ) * (subIndepNum H W : ℝ)) + 1
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hJW : ∀ t : Fin T, J t ⊆ W := fun t => (hJ_props t).1.trans hPW
  by_cases hsublin : 65536 * D_star ≤ W.card
  · have hcross_le :
        (Finset.univ.offDiag.sum (fun p => bipNonedges H (J p.1) (J p.2))) ≤
          2 * D_star * P_star.card :=
      (Nat.le_add_right _ _).trans hEnon_cross
    obtain ⟨h32_mod, h32_hard, _, _, _⟩ :=
      sublinear_degeneracy_forces_ultraSparse_modConflict_and_refutes_denseHard
        hfree hD_pos hT_pos hk_pos hPW J hdisj
        (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2)
        hW_cov hcross_le hsublin
    by_cases hT4 : 4 ≤ T
    · obtain ⟨htri, u₀, x₀, S_good, B_sub, hx₀J, hu₀_not, h55, hSg_p, h275, hcl_ext⟩ :=
        ultraSparse_modConflict_fiveEighths_hub_and_triangle_of_inducedFree_cycleGraph_six
          hfree hT4 hk_pos J hJW hdisj
          (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2) h32_mod
      let N₀ := W.filter (fun w => H.Adj x₀ w)
      by_cases hdrop16 : 16 * subIndepNum H N₀ ≤ 15 * subIndepNum H W
      · -- Even stronger than `c_c4^2 / 1024`: `|N₀| > (275 / 4096) * |W| > (c_c4^2 / 1024) * |W|`!
        right; right
        have hx₀W : x₀ ∈ W := hJW u₀ hx₀J
        have hJ_card_eq : ∀ t : Fin T, (J t).card = k := fun t => (hJ_props t).2.2
        have hUJ_card : (Finset.univ.biUnion J).card = T * k := by
          rw [Finset.card_biUnion hdisj]; simp [hJ_card_eq]
        have hW_lt_4Tk : W.card < 4 * (T * k) := by rwa [← hUJ_card]
        have hUcl_sub_N₀ : S_good.biUnion B_sub ⊆ N₀ :=
          Finset.biUnion_subset.mpr (fun v hv => (hSg_p v hv).2.2.2.2)
        have hUcl_le_N₀ : (S_good.biUnion B_sub).card ≤ N₀.card :=
          Finset.card_le_card hUcl_sub_N₀
        have h275_W : 275 * W.card < 4096 * N₀.card := by omega
        let c_c4 : ℝ := 1 / (2 * (10 : ℝ) ^ (24 : ℕ))
        have hN₀_big : (c_c4 ^ (2 : ℕ) / 1024) * (W.card : ℝ) < (N₀.card : ℝ) := by
          have h1 : (275 : ℝ) * (W.card : ℝ) < 4096 * (N₀.card : ℝ) := by exact_mod_cast h275_W
          have h2 : c_c4 ^ (2 : ℕ) / 1024 ≤ (275 : ℝ) / 4096 := by
            dsimp only [c_c4]; norm_num
          have hW_nn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
          have h3 : (c_c4 ^ (2 : ℕ) / 1024) * (W.card : ℝ) ≤
              ((275 : ℝ) / 4096) * (W.card : ℝ) := mul_le_mul_of_nonneg_right h2 hW_nn
          linarith
        obtain ⟨hN₀_W, hN₀_ne, hN₀_lt, hN₀_pot⟩ :=
          hubNeighborhood_indepDrop_closes_scaleFree_potential H hc_pos hE_hub hx₀W hN₀_big hdrop16
        exact ⟨N₀, hN₀_W, hN₀_ne, hN₀_lt, hN₀_pot⟩
      · push Not at hdrop16
        exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inl ⟨hsublin, h32_mod, h32_hard, fun _ =>
            ⟨htri, u₀, x₀, S_good, B_sub, hx₀J, hu₀_not, h55, hSg_p, h275, hcl_ext, hdrop16⟩⟩)
    · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
        W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
        hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
        hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
        (Or.inl ⟨hsublin, h32_mod, h32_hard, fun h4 => (hT4 h4).elim⟩)
  · push Not at hsublin
    exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
      W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
      hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
      hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
      (Or.inr ⟨hsublin, hdich22⟩)

end ClassicalRegimeLockSection

/-! ### Boundary Non-Vacuity Witness on `Fin 24`: `K_3[\overline{K_8}] \setminus K_3` (`64 * bipNonedges = k ^ 2`) -/

private def tri8MinusK3Graph : SimpleGraph (Fin 24) where
  Adj x y := x.1 / 8 ≠ y.1 / 8 ∧ ¬ (x.1 % 8 = 0 ∧ y.1 % 8 = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨h1, h2⟩ => h.2 ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance instDecidableTri8MinusK3Adj : DecidableRel tri8MinusK3Graph.Adj :=
  fun x y => by change Decidable (x.1 / 8 ≠ y.1 / 8 ∧ ¬ (x.1 % 8 = 0 ∧ y.1 % 8 = 0)); infer_instance

private theorem tri8MinusK3_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) tri8MinusK3Graph := by
  refine ⟨fun emb => ?_⟩
  -- Count ordered non-edges in `S := Finset.univ.image emb` (`S.card = 6`):
  -- `cycleGraph 6` has `18` ordered non-edges, whereas any `6`-subset of `tri8MinusK3Graph`
  -- inducing `3`-bounded independent block intersections has at most `14` ordered non-edges!
  have h6_indep_le3 : ∀ I : Finset (Fin 6),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ (cycleGraph 6).Adj i j) → I.card ≤ 3 := by
    decide
  let I_blk : Fin 3 → Finset (Fin 6) := fun t =>
    Finset.univ.filter (fun i : Fin 6 => (emb i).1 / 8 = t.1)
  have hI_le3 : ∀ t : Fin 3, (I_blk t).card ≤ 3 := by
    intro t
    refine h6_indep_le3 (I_blk t) (fun i hi j hj hij hadj => ?_)
    have he := emb.map_rel_iff.mpr hadj
    exact he.1 ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hsum_I : (I_blk 0).card + (I_blk 1).card + (I_blk 2).card = 6 := by
    have hbi : (Finset.univ : Finset (Fin 3)).biUnion I_blk = Finset.univ := by
      ext i
      simp only [I_blk, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      have hlt : (emb i).1 / 8 < 3 := by have := (emb i).2; omega
      exact ⟨⟨(emb i).1 / 8, hlt⟩, rfl⟩
    have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint I_blk := by
      intro t₁ _ t₂ _ hne
      change Disjoint (I_blk t₁) (I_blk t₂)
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact hne (Fin.ext ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2))
    have hc := congr_arg Finset.card hbi
    rw [Finset.card_biUnion hdisj] at hc
    have hsum3 : (∑ t : Fin 3, (I_blk t).card) =
        (I_blk 0).card + (I_blk 1).card + (I_blk 2).card := by
      rw [Fin.sum_univ_three]
    rw [hsum3] at hc
    simpa using hc
  let E_non_c6 := ((Finset.univ : Finset (Fin 6)).offDiag).filter
    (fun p => ¬ (cycleGraph 6).Adj p.1 p.2)
  have hc6_18 : E_non_c6.card = 18 := by decide
  let Same := E_non_c6.filter (fun p => (emb p.1).1 / 8 = (emb p.2).1 / 8)
  let Cross := E_non_c6.filter (fun p => ¬ ((emb p.1).1 / 8 = (emb p.2).1 / 8))
  have hpart : Same.card + Cross.card = 18 := by
    rw [← hc6_18]; exact Finset.card_filter_add_card_filter_not _
  -- Bound `Same.card ≤ ∑ t, (I_blk t).card * ((I_blk t).card - 1)`
  have hSame_le : Same.card ≤
      (I_blk 0).card * ((I_blk 0).card - 1) +
      (I_blk 1).card * ((I_blk 1).card - 1) +
      (I_blk 2).card * ((I_blk 2).card - 1) := by
    have hsub : Same ⊆ (Finset.univ : Finset (Fin 3)).biUnion
        (fun t => (I_blk t).offDiag) := by
      intro p hp
      obtain ⟨hpE, hdiv⟩ := Finset.mem_filter.mp hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpE).1).2.2
      have hlt : (emb p.1).1 / 8 < 3 := by have := (emb p.1).2; omega
      refine Finset.mem_biUnion.mpr ⟨⟨(emb p.1).1 / 8, hlt⟩, Finset.mem_univ _, ?_⟩
      exact Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv.symm⟩, hne⟩
    calc Same.card
        ≤ ((Finset.univ : Finset (Fin 3)).biUnion (fun t => (I_blk t).offDiag)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ t : Fin 3, (I_blk t).offDiag.card := Finset.card_biUnion_le
      _ = (I_blk 0).offDiag.card + (I_blk 1).offDiag.card + (I_blk 2).offDiag.card := by
          rw [Fin.sum_univ_three]
      _ ≤ (I_blk 0).card * ((I_blk 0).card - 1) +
          (I_blk 1).card * ((I_blk 1).card - 1) +
          (I_blk 2).card * ((I_blk 2).card - 1) := by
          have hoff : ∀ s : Finset (Fin 6), s.offDiag.card ≤ s.card * (s.card - 1) := by
            intro s; rw [Finset.offDiag_card]
            cases s.card with
            | zero => simp
            | succ n =>
              simp only [Nat.add_sub_cancel]
              have hm : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
              rw [hm, Nat.add_sub_cancel]
          exact Nat.add_le_add (Nat.add_le_add (hoff _) (hoff _)) (hoff _)
  -- Map `Cross` injectively into `Z.offDiag`, where `Z = {0, 8, 16} ∩ univ.image emb`!
  let Z0 : Finset (Fin 24) := {0, 8, 16}
  let Z := Z0.filter (fun z => ∃ i : Fin 6, emb i = z)
  have hCross_le : Cross.card ≤ Z.offDiag.card := by
    let f_pair : Fin 6 × Fin 6 → Fin 24 × Fin 24 := fun p => (emb p.1, emb p.2)
    have hf_inj : Function.Injective f_pair := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (emb.injective h1) (emb.injective h2)
    have himg_sub : Cross.image f_pair ⊆ Z.offDiag := by
      intro q hq
      obtain ⟨p, hpC, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpE, hdiv_ne⟩ := Finset.mem_filter.mp hpC
      obtain ⟨hpOD, hnot_c6⟩ := Finset.mem_filter.mp hpE
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hpOD).2.2
      have hnot_tri : ¬ tri8MinusK3Graph.Adj (emb p.1) (emb p.2) :=
        fun h => hnot_c6 (emb.map_rel_iff.mp h)
      change ¬ ((emb p.1).1 / 8 ≠ (emb p.2).1 / 8 ∧
        ¬ ((emb p.1).1 % 8 = 0 ∧ (emb p.2).1 % 8 = 0)) at hnot_tri
      have hmod0 : (emb p.1).1 % 8 = 0 ∧ (emb p.2).1 % 8 = 0 := by
        by_contra hnm
        exact hnot_tri ⟨hdiv_ne, hnm⟩
      have hz1 : emb p.1 ∈ Z0 := by
        have hlt := (emb p.1).2; have hm := hmod0.1
        have : (emb p.1).1 = 0 ∨ (emb p.1).1 = 8 ∨ (emb p.1).1 = 16 := by omega
        rcases this with h0 | h8 | h16
        · have : emb p.1 = 0 := Fin.ext h0; rw [this]; decide
        · have : emb p.1 = 8 := Fin.ext h8; rw [this]; decide
        · have : emb p.1 = 16 := Fin.ext h16; rw [this]; decide
      have hz2 : emb p.2 ∈ Z0 := by
        have hlt := (emb p.2).2; have hm := hmod0.2
        have : (emb p.2).1 = 0 ∨ (emb p.2).1 = 8 ∨ (emb p.2).1 = 16 := by omega
        rcases this with h0 | h8 | h16
        · have : emb p.2 = 0 := Fin.ext h0; rw [this]; decide
        · have : emb p.2 = 8 := Fin.ext h8; rw [this]; decide
        · have : emb p.2 = 16 := Fin.ext h16; rw [this]; decide
      exact Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨hz1, p.1, rfl⟩,
         Finset.mem_filter.mpr ⟨hz2, p.2, rfl⟩,
         fun h => hp_ne (emb.injective h)⟩
    rw [← Finset.card_image_of_injective Cross hf_inj]
    exact Finset.card_le_card himg_sub
  -- Notice `Z.card ≤ 3`, and if any `I_blk t = ∅` then the corresponding `8 * t ∉ Z`, so `Z.card ≤ 2`!
  have hZ_le3 : Z.card ≤ 3 :=
    (Finset.card_le_card (Finset.filter_subset _ Z0)).trans (by decide : Z0.card ≤ 3)
  have hZ_zero_blk : ((I_blk 0).card = 0 ∨ (I_blk 1).card = 0 ∨ (I_blk 2).card = 0) →
      Z.card ≤ 2 := by
    rintro (h0 | h1 | h2)
    · have hnot : (0 : Fin 24) ∉ Z := by
        intro hz
        obtain ⟨_, i, hi⟩ := Finset.mem_filter.mp hz
        have hmem : i ∈ I_blk 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi]; decide⟩
        have hpos : 1 ≤ (I_blk 0).card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hsub : Z ⊆ ({8, 16} : Finset (Fin 24)) := by
        intro z hz
        have hz0 : z ∈ ({0, 8, 16} : Finset (Fin 24)) := (Finset.mem_filter.mp hz).1
        have hzne : z ≠ 0 := fun h => hnot (h ▸ hz)
        clear hz
        revert z hz0 hzne; decide
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hnot : (8 : Fin 24) ∉ Z := by
        intro hz
        obtain ⟨_, i, hi⟩ := Finset.mem_filter.mp hz
        have hmem : i ∈ I_blk 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi]; decide⟩
        have hpos : 1 ≤ (I_blk 1).card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hsub : Z ⊆ ({0, 16} : Finset (Fin 24)) := by
        intro z hz
        have hz0 : z ∈ ({0, 8, 16} : Finset (Fin 24)) := (Finset.mem_filter.mp hz).1
        have hzne : z ≠ 8 := fun h => hnot (h ▸ hz)
        clear hz
        revert z hz0 hzne; decide
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hnot : (16 : Fin 24) ∉ Z := by
        intro hz
        obtain ⟨_, i, hi⟩ := Finset.mem_filter.mp hz
        have hmem : i ∈ I_blk 2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi]; decide⟩
        have hpos : 1 ≤ (I_blk 2).card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hsub : Z ⊆ ({0, 8} : Finset (Fin 24)) := by
        intro z hz
        have hz0 : z ∈ ({0, 8, 16} : Finset (Fin 24)) := (Finset.mem_filter.mp hz).1
        have hzne : z ≠ 16 := fun h => hnot (h ▸ hz)
        clear hz
        revert z hz0 hzne; decide
      exact (Finset.card_le_card hsub).trans (by decide)
  have hZ_off : Z.offDiag.card = Z.card * Z.card - Z.card := Z.offDiag_card
  have ha0 := hI_le3 0; have ha1 := hI_le3 1; have ha2 := hI_le3 2
  by_cases hzero : (I_blk 0).card = 0 ∨ (I_blk 1).card = 0 ∨ (I_blk 2).card = 0
  · have hZ2 := hZ_zero_blk hzero
    -- `a₀, a₁, a₂ ≤ 3`, sum `6`, one is `0` ⟹ `{3, 3, 0}`, so `Same.card ≤ 12` and `Cross.card ≤ 2`!
    have hCross2 : Z.offDiag.card ≤ 2 := by
      rcases (by omega : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2) with hZc | hZc | hZc <;>
        rw [hZc] at hZ_off <;> omega
    have hSame12 :
        (I_blk 0).card * ((I_blk 0).card - 1) +
        (I_blk 1).card * ((I_blk 1).card - 1) +
        (I_blk 2).card * ((I_blk 2).card - 1) ≤ 12 := by
      rcases hzero with hz | hz | hz
      · have h13 : (I_blk 1).card = 3 ∧ (I_blk 2).card = 3 := by omega
        rw [hz, h13.1, h13.2]
      · have h02 : (I_blk 0).card = 3 ∧ (I_blk 2).card = 3 := by omega
        rw [hz, h02.1, h02.2]
      · have h01 : (I_blk 0).card = 3 ∧ (I_blk 1).card = 3 := by omega
        rw [hz, h01.1, h01.2]
    omega
  · push Not at hzero
    -- `1 ≤ a₀, a₁, a₂ ≤ 3`, sum `6` ⟹ `Same.card ≤ 8` and `Cross.card ≤ 6`, total `≤ 14 < 18`!
    have hSame8 :
        (I_blk 0).card * ((I_blk 0).card - 1) +
        (I_blk 1).card * ((I_blk 1).card - 1) +
        (I_blk 2).card * ((I_blk 2).card - 1) ≤ 8 := by
      rcases (by omega : (I_blk 0).card = 1 ∨ (I_blk 0).card = 2 ∨ (I_blk 0).card = 3) with
        c0 | c0 | c0 <;>
        rcases (by omega : (I_blk 1).card = 1 ∨ (I_blk 1).card = 2 ∨ (I_blk 1).card = 3) with
          c1 | c1 | c1 <;>
        rcases (by omega : (I_blk 2).card = 1 ∨ (I_blk 2).card = 2 ∨ (I_blk 2).card = 3) with
          c2 | c2 | c2
      all_goals
        first
        | (exfalso; omega)
        | (rw [c0, c1, c2]; try omega)
    have hCross6 : Z.offDiag.card ≤ 6 := by
      rcases (by omega : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 ∨ Z.card = 3) with
        cZ | cZ | cZ | cZ <;> rw [cZ] at hZ_off <;> omega
    omega

/-- **Sharp Threshold Witness on `Fin 24` for `triangle_nonMod_threeBlock_quarter_completeBlockade_of_inducedFree_cycleGraph_six`**:
Across `3` disjoint `8`-independent blocks `J₀, J₁, J₂` in `tri8MinusK3Graph`, every pair `(u ≠ v)`
has `bipNonedges = 1 > 0` meeting the exact `modConflictGraph` boundary `64 * 1 = 8 ^ 2`
(`¬ (modConflictGraph G 8 J).Adj u v`), and the theorem's `3`-block complete blockade extraction is
realized by the `7`-element cores `D' s = {x ∈ J s | x.1 % 8 ≠ 0}` (`8 < 4 * 7`). -/
theorem nonMod_triangle_threeBlock_satisfiability_witness :
    ∃ (G : SimpleGraph (Fin 24)) (_ : DecidableRel G.Adj)
      (J : Fin 3 → Finset (Fin 24)) (D' : Fin 3 → Finset (Fin 24)),
      InducedFree (cycleGraph 6) G ∧
      ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint J ∧
      (∀ t : Fin 3, G.IsIndepSet ((J t) : Set (Fin 24)) ∧ (J t).card = 8) ∧
      (∀ u v : Fin 3, u ≠ v →
        bipNonedges G (J u) (J v) = 1 ∧ ¬ (modConflictGraph G 8 J).Adj u v) ∧
      (∀ s : Fin 3, D' s ⊆ J s ∧ (D' s).card = 7) ∧
      IsCompleteBlockade G D' := by
  let J : Fin 3 → Finset (Fin 24) := fun t =>
    Finset.univ.filter (fun x : Fin 24 => x.1 / 8 = t.1)
  let D' : Fin 3 → Finset (Fin 24) := fun t =>
    Finset.univ.filter (fun x : Fin 24 => x.1 / 8 = t.1 ∧ x.1 % 8 ≠ 0)
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint J := by
    intro t₁ _ t₂ _ hne
    change Disjoint (J t₁) (J t₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne (Fin.ext ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
  have hJ_props : ∀ t : Fin 3,
      tri8MinusK3Graph.IsIndepSet ((J t) : Set (Fin 24)) ∧ (J t).card = 8 := by
    intro t
    refine ⟨fun x hx y hy _ hadj => ?_, by fin_cases t <;> decide⟩
    exact hadj.1 ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hnon_eq : ∀ u v : Fin 3, u ≠ v → bipNonedges tri8MinusK3Graph (J u) (J v) = 1 := by
    intro u v huv
    revert huv
    fin_cases u <;> fin_cases v <;> decide
  have hpairs : ∀ u v : Fin 3, u ≠ v →
      bipNonedges tri8MinusK3Graph (J u) (J v) = 1 ∧
      ¬ (modConflictGraph tri8MinusK3Graph 8 J).Adj u v := by
    intro u v huv
    have h1 := hnon_eq u v huv
    refine ⟨h1, fun hadj => ?_⟩
    have hgt := hadj.2
    rw [h1] at hgt
    omega
  have hD_props : ∀ s : Fin 3, D' s ⊆ J s ∧ (D' s).card = 7 := by
    intro s
    refine ⟨fun x hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩, by fin_cases s <;> decide⟩
  have hD_comp : IsCompleteBlockade tri8MinusK3Graph D' := by
    intro s₁ s₂ hne
    refine ⟨Disjoint.mono (hD_props s₁).1 (hD_props s₂).1
      (hdisj (Finset.mem_univ s₁) (Finset.mem_univ s₂) hne), fun x hx y hy => ?_⟩
    obtain ⟨hx_b, hx_m⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy_b, _⟩ := (Finset.mem_filter.mp hy).2
    refine ⟨fun heq => hne (Fin.ext (hx_b.symm.trans (heq.trans hy_b))), fun ⟨hz, _⟩ => hx_m hz⟩
  exact ⟨tri8MinusK3Graph, instDecidableTri8MinusK3Adj, J, D',
    tri8MinusK3_inducedFree_cycleGraph_six, hdisj, hJ_props, hpairs, hD_props, hD_comp⟩

end TruthMines.ErdosHajnal
