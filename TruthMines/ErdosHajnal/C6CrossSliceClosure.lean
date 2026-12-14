/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6TreeAmplification

/-!
# Anchored Prime-Slice Packing, Cross-Slice Poset / Chain-Graph Structure, and Rebuilt-Independence Complete-Pair Forcing for Single-Forbidden `C_6`

This module attacks the cross-slice non-edge structure across constant-fraction packings of
`α`-drop slices isolated in `C6TreeAmplification.lean`:

1. **Integrated Anchored Prime (`(1 / K)`-Pure-Pair-Free) High-Coverage Slice Packing**
   (`anchored_supersaturated_dichotomy_of_inducedFree_cycleGraph_six`,
   `global_anchored_primeSlice_packing_of_inducedFree_cycleGraph_six`,
   `anchor_multiplicity_and_clique_of_anchored_slice_packing`):
   * Unifies both private-neighborhood drop zones (`A_⋆ ⊆ N(v) \ N[u]` and `B_{≥ d₀} ⊆ N(u) \ N[v]`)
     under an explicit anchor non-edge `(p₀, q₀)` (`p₀ ≁ q₀`, `Z₀ ⊆ N(q₀) \ N[p₀]`), and embeds
     two-color `(1 / K)`-pure-pair tree `2 ^ (p / 2)` amplification *inside* the iterative packing
     loop so that passing to prime (`(1 / K)`-pure-pair-free) subcores `Z'_j ⊆ Z_j` causes **zero
     coverage loss**, covering `> (K_cov - 1) / K_cov` of `W` (e.g. `> 3 / 4` at `K_cov = 4`).
   * Proves that slices sharing an anchor `p` pack disjointly inside `M_W(p)` with `α + 1 ≤ α(W)`,
     forcing distinct-anchor multiplicity `|P_anc| ≥ |(⋃ Z'_j)| / Δ_anc`.
2. **Cross-Slice Poset Incomparability, Chain-Graph `1/2 × 1/2` Pure Pairs, and Adjacent-Anchor
   Induced-`P_4` / `P_3`-Wing Dichotomy**
   (`crossSlice_nonadj_anchors_sperner_and_halfPurePair_of_inducedFree_cycleGraph_six`,
   `crossSlice_adj_anchors_inducedP4_and_wings_of_inducedFree_cycleGraph_six`):
   * For non-adjacent slice anchors `p_i ≁ p_j`, partitions `Z'_i` and `Z'_j` into common
     non-neighbor zones (`α + 2 ≤ α(W)` on their union) and opposite private zones where poset
     incomparability forces `G`-adjacency, uniform Sperner layers form complete blockades,
     high-co-degree thresholds drop `α` by `d₀`, and cross-slice independent sets admit exact
     `1/2 × 1/2` pure pairs.
   * For adjacent slice anchors `p_i ∼ p_j`, proves every cross-slice private non-edge `z_i ≁ z_j`
     generates an induced `P_4` `(z_i, p_j, p_i, z_j)` with anticomplete private wings and
     induced-`P_3` non-neighbor-hub complete pairs.
3. **Cross-Slice Independence-Rebuilding Dichotomy, Forced Linear Complete Pairs on Chain-Graph
   Rebuilt Independent Sets, and Active-Node Potential Closure**
   (`halfCovering_indepDrop_or_crossSlice_indepPacking`,
   `completePair_or_twoK2_nonedges_between_rebuilt_indepSets_of_inducedFree_cycleGraph_six`,
   `subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop_of_activePotential`,
   `hasErdosHajnalProperty_cycleGraph_six_of_no_crossSlice_indepRebuilding`,
   `crossSlice_chainGraph_completePair_satisfiability_witness`):
   * From any `> 3 / 4`-covering packing of `b`-bounded slices `Z'_1, …, Z'_M`, either extracts a
     half-covering (`|W| ≤ 2 |U''|`) subset with `α(G[U'']) ≤ k - 1` or packs `T` pairwise-disjoint
     strictly cross-slice `k`-independent sets `J_1, …, J_T` covering `> |W| / 4` vertices.
   * Between *any* two disjoint rebuilt independent sets `J₁, J₂ ⊆ W` of size `> a / 2` in an
     `InducedFree (cycleGraph 6)` graph (`α(G[W]) ≤ a`), eliminates the anticomplete branch on
     `2K_2`-free non-edge bipartite graphs via `2 * (a / 2 + 1) > a` to force **either** an exact
     `(k - a / 2) × (k - a / 2)` complete pair **or** an induced `2K_2` of non-edges whose residual
     common-neighbor zones `A₀₀ × B₀₀` form an exact complete pair `IsCompletePair G A₀₀ B₀₀`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Anchored Supersaturated Extraction & Integrated Prime-Slice High-Coverage Packing -/

/-- **Anchored Supersaturated Co-Degeneracy / Sperner Blockade / Private-Drop Dichotomy**:
Refines `global_supersaturated_dichotomy_of_inducedFree_cycleGraph_six` by exposing the canonical
non-edge anchor pair `(p₀, q₀) ∈ W × W` (`p₀ ≠ q₀ ∧ ¬ G.Adj p₀ q₀`) of every extracted
multiplicative or deep chain-drop slice `Z₀ ⊆ W`: every vertex `z ∈ Z₀` satisfies
`z ≠ p₀ ∧ z ≠ q₀ ∧ ¬ G.Adj p₀ z ∧ G.Adj q₀ z` (`Z₀ ⊆ N_G(q₀) \ N_G[p₀]`). -/
theorem anchored_supersaturated_dichotomy_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} (hW_ne : W.Nonempty)
    {a D d₀ r : ℕ} (ha_pos : 1 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (h2a_le_D : 2 * a ≤ D) (h4a2W_le_D2 : 4 * a ^ 2 * W.card ≤ D ^ 2)
    (hd₀_ge2 : 2 ≤ d₀) (hr_pos : 1 ≤ r) :
    W.card ≤ 2 * (D + 1) * subCliqueNum G W ∨
    subIndepNum G W < 16 * (d₀ - 1) ^ 2 * r ∨
    (∃ (Δ d : ℕ) (X : Fin r → Finset V),
      1 ≤ Δ ∧ D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ ∧
      1 ≤ d ∧ d < d₀ ∧
      (∀ s : Fin r, X s ⊆ W ∧ Δ ≤ (X s).card ∧ subIndepNum G (X s) + d ≤ subIndepNum G W) ∧
      IsCompleteBlockade G X) ∨
    (∃ (p₀ q₀ : V) (Z₀ : Finset V),
      p₀ ∈ W ∧ q₀ ∈ W ∧ p₀ ≠ q₀ ∧ ¬ G.Adj p₀ q₀ ∧
      Z₀ ⊆ W ∧ Z₀.Nonempty ∧
      (∀ z ∈ Z₀, z ≠ p₀ ∧ z ≠ q₀ ∧ ¬ G.Adj p₀ z ∧ G.Adj q₀ z) ∧
      D ^ 3 ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * Z₀.card ∧
      (2 * subIndepNum G Z₀ ≤ subIndepNum G W ∨
        subIndepNum G Z₀ + d₀ ≤ subIndepNum G W)) := by
  rcases degeneracy_clique_or_minNondeg_core G D W with hcl_deg | ⟨S, hSW, hW_lt_2S, hS_core⟩
  · exact Or.inl hcl_deg
  · have hW_pos : 1 ≤ W.card := hW_ne.card_pos
    have hS_pos : 1 ≤ S.card := by omega
    have hS_ne : S.Nonempty := Finset.card_pos.mp hS_pos
    have hS_le_W : S.card ≤ W.card := Finset.card_le_card hSW
    have hS_ind : subIndepNum G S ≤ a := (subIndepNum_mono hSW).trans hW_ind
    have hS_minD : ∀ u ∈ S, D ≤ (S.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card :=
      fun u hu => (Nat.le_succ D).trans (hS_core u hu)
    have h4a2S_le_D2 : 4 * a ^ 2 * S.card ≤ D ^ 2 :=
      (Nat.mul_le_mul_left (4 * a ^ 2) hS_le_W).trans h4a2W_le_D2
    obtain ⟨u, huS, v, hvS, huv_ne, hnot_uv, hD3_cross⟩ :=
      exists_nonedge_crossNonedges_ge_of_minNondeg_core
        G hS_ne ha_pos hS_ind hS_minD h2a_le_D h4a2S_le_D2
    dsimp only at hD3_cross
    let A := S.filter (fun x => x ≠ u ∧ x ≠ v ∧ ¬ G.Adj u x ∧ G.Adj v x)
    let B := S.filter (fun y => y ≠ u ∧ y ≠ v ∧ G.Adj u y ∧ ¬ G.Adj v y)
    let degB : V → ℕ := fun x => (B.filter (fun y => ¬ G.Adj x y)).card
    have hD_pos : 1 ≤ D := by omega
    have hcross_pos : 1 ≤ ∑ x ∈ A, degB x := by
      by_contra h0
      have hs0 : (∑ x ∈ A, degB x) = 0 := by omega
      change D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, degB x) at hD3_cross
      rw [hs0, mul_zero] at hD3_cross
      have : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD_pos
      omega
    have hdeg_le_B : ∀ x ∈ A, degB x ≤ B.card :=
      fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
    obtain ⟨A_star, Δ, hA_star_A, hA_star_ne, hΔ_pos, hΔ_le_2B, hA_star_bounds,
      hcross_le_2AΔ, hcross_le_dyadic⟩ :=
      exists_dyadic_regularized_probe_zone A B.card degB hdeg_le_B hcross_pos
    have hA_le_W : A.card ≤ W.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_le_W
    have hB_le_W : B.card ≤ W.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_le_W
    have hA_star_W : A_star ⊆ W := (hA_star_A.trans (Finset.filter_subset _ _)).trans hSW
    have hD3_le_Δ : D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ := by
      calc
        D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, degB x) := hD3_cross
        _ ≤ 8 * a ^ 3 * W.card * (2 * A.card * Δ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (8 * a ^ 3) hS_le_W) hcross_le_2AΔ
        _ ≤ 8 * a ^ 3 * W.card * (2 * W.card * Δ) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 2 hA_le_W))
        _ = 16 * a ^ 3 * W.card ^ 2 * Δ := by ring
    by_cases hhalf_drop : 2 * subIndepNum G A_star ≤ subIndepNum G W
    · right; right; right
      refine ⟨u, v, A_star, hSW huS, hSW hvS, huv_ne, hnot_uv, hA_star_W, hA_star_ne,
        fun z hz => (Finset.mem_filter.mp (hA_star_A hz)).2, ?_, Or.inl hhalf_drop⟩
      have hlog_mono : Nat.log 2 B.card + 1 ≤ Nat.log 2 W.card + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right hB_le_W) 1
      have hΔ_le_2W : Δ ≤ 2 * W.card := hΔ_le_2B.trans (Nat.mul_le_mul_left 2 hB_le_W)
      calc
        D ^ 3 ≤ 8 * a ^ 3 * S.card * (∑ x ∈ A, degB x) := hD3_cross
        _ ≤ 8 * a ^ 3 * W.card * (2 * (Nat.log 2 B.card + 1) * A_star.card * Δ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (8 * a ^ 3) hS_le_W) hcross_le_dyadic
        _ ≤ 8 * a ^ 3 * W.card * (2 * (Nat.log 2 W.card + 1) * A_star.card * (2 * W.card)) := by
          refine Nat.mul_le_mul_left _ ?_
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_right A_star.card (Nat.mul_le_mul_left 2 hlog_mono)) hΔ_le_2W
        _ = 32 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * A_star.card := by ring
        _ ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * A_star.card :=
          Nat.mul_le_mul_right A_star.card (Nat.mul_le_mul_right (W.card ^ 2)
            (Nat.mul_le_mul_right (Nat.log 2 W.card + 1)
              (Nat.mul_le_mul_right (a ^ 3) (by norm_num : 32 ≤ 64))))
    · by_cases hsmall_ind : subIndepNum G W < 16 * (d₀ - 1) ^ 2 * r
      · exact Or.inr (Or.inl hsmall_ind)
      · let k := subIndepNum G A_star
        have hW_ge_16 : 16 * (d₀ - 1) ^ 2 * r ≤ subIndepNum G W := not_lt.mp hsmall_ind
        have hk_ge_8 : 8 * (d₀ - 1) ^ 2 * r ≤ k := by dsimp only [k]; nlinarith
        have hd₀_le_k : d₀ ≤ k := by
          have hd1_pos : 1 ≤ d₀ - 1 := by omega
          have hd1_sq : d₀ - 1 ≤ (d₀ - 1) ^ 2 := by nlinarith
          have hr_mul : (d₀ - 1) ^ 2 ≤ (d₀ - 1) ^ 2 * r := Nat.le_mul_of_pos_right _ hr_pos
          have hd0_eq : d₀ = (d₀ - 1) + 1 := by omega
          nlinarith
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
              B.filter (fun y => ¬ G.Adj (I i) y) := by
            ext y; simp [G.adj_comm]
          rw [hsym]
          exact (hA_star_bounds (I i) (hI_star i)).1
        let S₁ := ∑ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card
        have hkΔ_le_2S₁ : k * Δ ≤ 2 * S₁ := by
          calc
            k * Δ = ∑ _i : Fin k, Δ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ ∑ i : Fin k, 2 * (B.filter (fun y => ¬ G.Adj y (I i))).card := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
                  B.filter (fun y => ¬ G.Adj (I i) y) := by
                ext y; simp [G.adj_comm]
              rw [hsym]
              exact (hA_star_bounds (I i) (hI_star i)).2
            _ = 2 * S₁ := by rw [← Finset.mul_sum]
        have hS₁_large : 4 * (d₀ - 1) ^ 2 * r * Δ ≤ S₁ := by
          have : 8 * (d₀ - 1) ^ 2 * r * Δ ≤ k * Δ := Nat.mul_le_mul_right Δ hk_ge_8
          dsimp only [S₁] at hkΔ_le_2S₁ ⊢
          nlinarith
        rcases uniformLayer_completeBlockade_or_deep_chainDrop_of_inducedFree_cycleGraph_six
          hfree (U := S) hnot_uv hd₀_ge2 hd₀_le_k hΔ_pos I hI_inj hI_A hI_ind hI_upper hS₁_large
          with ⟨d, X, hd1, hdd₀, hX_props, hX_comp⟩ | ⟨hBge_card, hBge_drop⟩
        · right; right; left
          refine ⟨Δ, d, X, hΔ_pos, hD3_le_Δ, hd1, hdd₀, fun s => ?_, hX_comp⟩
          have hXs_W : X s ⊆ W := ((hX_props s).1.trans (Finset.filter_subset _ _)).trans hSW
          have hXs_drop : subIndepNum G (X s) + d ≤ subIndepNum G W :=
            (hX_props s).2.2.trans (subIndepNum_mono hSW)
          exact ⟨hXs_W, (hX_props s).2.1, hXs_drop⟩
        · right; right; right
          let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
          have hBge_W : B_ge ⊆ W :=
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hSW
          have hk_pos : 1 ≤ k := lt_of_lt_of_le (by positivity) hd₀_le_k
          have hΔ_le_4Bge : Δ ≤ 4 * B_ge.card := by
            have h1 : k * Δ ≤ k * (4 * B_ge.card) := by
              calc
                k * Δ ≤ 2 * S₁ := hkΔ_le_2S₁
                _ ≤ 2 * (2 * k * B_ge.card) := Nat.mul_le_mul_left 2 hBge_card
                _ = k * (4 * B_ge.card) := by ring
            exact le_of_mul_le_mul_left h1 hk_pos
          have hBge_ne : B_ge.Nonempty := Finset.card_pos.mp (by omega)
          have h1_le_log : 1 ≤ Nat.log 2 W.card + 1 := by omega
          have hBge_size :
              D ^ 3 ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * B_ge.card := by
            calc
              D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ := hD3_le_Δ
              _ ≤ 16 * a ^ 3 * W.card ^ 2 * (4 * B_ge.card) :=
                Nat.mul_le_mul_left _ hΔ_le_4Bge
              _ = 64 * a ^ 3 * 1 * W.card ^ 2 * B_ge.card := by ring
              _ ≤ 64 * a ^ 3 * (Nat.log 2 W.card + 1) * W.card ^ 2 * B_ge.card := by
                refine Nat.mul_le_mul_right B_ge.card (Nat.mul_le_mul_right (W.card ^ 2) ?_)
                exact Nat.mul_le_mul_left (64 * a ^ 3) h1_le_log
          have hBge_anc : ∀ z ∈ B_ge, z ≠ v ∧ z ≠ u ∧ ¬ G.Adj v z ∧ G.Adj u z := by
            intro z hz
            obtain ⟨hzu, hzv, huz, hnot_vz⟩ :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
            exact ⟨hzv, hzu, hnot_vz, huz⟩
          exact ⟨v, u, B_ge, hSW hvS, hSW huS, huv_ne.symm, fun h => hnot_uv h.symm,
            hBge_W, hBge_ne, hBge_anc, hBge_size,
            Or.inr (hBge_drop.trans (subIndepNum_mono hSW))⟩

/-- **Integrated `> (K_cov - 1) / K_cov`-Covering Anchored Prime (`(1 / K)`-Pure-Pair-Free)
Slice Packing vs. Scale-Free Pure-Pair Tree Amplification**:
Embeds two-color `(1 / K)`-pure-pair tree `2 ^ (p / 2)` amplification *inside* the iterative
supersaturated packing loop across `W \ ⋃_{i ≤ j} Z'_i` until `K_cov * |R| < |W|`.
Consequently, passing to prime (`(1 / K)`-pure-pair-free) subcores `Z'_j ⊆ Z_j` causes **zero
coverage loss**: **either** a co-degeneracy polynomial clique emerges, a `(1 / K_cov)`-covering
bounded-`α` remainder emerges, an `r`-block coalesced Sperner complete blockade emerges, some slice
triggers an internal `(2 ^ p)`-block complete blockade recovering global `(W.card : ℝ) ^ c`, **or**
pairwise-disjoint nonempty anchored **`(1 / K)`-pure-pair-free** drop slices `Z'₁, …, Z'_M ⊆ W`
cover strictly more than `(K_cov - 1) / K_cov` of `W` (`(K_cov - 1) * W.card < K_cov * |(⋃ Z'_j)|`). -/
theorem global_anchored_primeSlice_packing_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} (hW_ne : W.Nonempty)
    {a D d₀ r K K_cov : ℕ} (ha_pos : 1 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (h2a_le_D : 2 * a ≤ D) (h4a2W_le_D2 : 4 * a ^ 2 * W.card ≤ D ^ 2)
    (hd₀_ge2 : 2 ≤ d₀) (hr_pos : 1 ≤ r) (hK : 2 ≤ K) (hK_cov : 2 ≤ K_cov)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ Real.log 2 / (2 * Real.log (K : ℝ))) :
    W.card ≤ 2 * K_cov * (D + 1) * subCliqueNum G W ∨
    (∃ R ⊆ W, W.card ≤ K_cov * R.card ∧ subIndepNum G R < 16 * (d₀ - 1) ^ 2 * r) ∨
    (∃ (Δ d : ℕ) (X : Fin r → Finset V),
      1 ≤ Δ ∧ D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ ∧
      1 ≤ d ∧ d < d₀ ∧
      (∀ s : Fin r, X s ⊆ W ∧ Δ ≤ (X s).card ∧ subIndepNum G (X s) + d ≤ subIndepNum G W) ∧
      IsCompleteBlockade G X) ∨
    (∃ (p : ℕ) (D' : Fin (2 ^ p) → Finset V),
      2 ≤ 2 ^ p ∧
      (∀ s : Fin (2 ^ p), D' s ⊆ W ∧ (D' s).Nonempty) ∧
      IsCompleteBlockade G D' ∧
      (W.card : ℝ) ^ c ≤ ∑ s : Fin (2 ^ p), ((D' s).card : ℝ) ^ c) ∨
    (∃ (M : ℕ) (Z' : Fin M → Finset V) (p_anc q_anc : Fin M → V),
      1 ≤ M ∧
      ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z' ∧
      (K_cov - 1) * W.card < K_cov * (Finset.univ.biUnion Z').card ∧
      ∀ j : Fin M,
        Z' j ⊆ W ∧ (Z' j).Nonempty ∧
        p_anc j ∈ W ∧ q_anc j ∈ W ∧ p_anc j ≠ q_anc j ∧ ¬ G.Adj (p_anc j) (q_anc j) ∧
        (∀ z ∈ Z' j, z ≠ p_anc j ∧ z ≠ q_anc j ∧ ¬ G.Adj (p_anc j) z ∧ G.Adj (q_anc j) z) ∧
        (2 * subIndepNum G (Z' j) ≤ subIndepNum G W ∨
          subIndepNum G (Z' j) + d₀ ≤ subIndepNum G W) ∧
        ¬ ∃ X ⊆ Z' j, ∃ Y ⊆ Z' j,
          (Z' j).card ≤ K * X.card ∧ (Z' j).card ≤ K * Y.card ∧ IsPurePair G X Y) := by
  have hW_pos : 1 ≤ W.card := hW_ne.card_pos
  have hpack : ∀ (n : ℕ) (R : Finset V), R.card = n → R ⊆ W →
      W.card ≤ 2 * K_cov * (D + 1) * subCliqueNum G W ∨
      (∃ R' ⊆ W, W.card ≤ K_cov * R'.card ∧ subIndepNum G R' < 16 * (d₀ - 1) ^ 2 * r) ∨
      (∃ (Δ d : ℕ) (X : Fin r → Finset V),
        1 ≤ Δ ∧ D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ ∧
        1 ≤ d ∧ d < d₀ ∧
        (∀ s : Fin r, X s ⊆ W ∧ Δ ≤ (X s).card ∧ subIndepNum G (X s) + d ≤ subIndepNum G W) ∧
        IsCompleteBlockade G X) ∨
      (∃ (p : ℕ) (D' : Fin (2 ^ p) → Finset V),
        2 ≤ 2 ^ p ∧
        (∀ s : Fin (2 ^ p), D' s ⊆ W ∧ (D' s).Nonempty) ∧
        IsCompleteBlockade G D' ∧
        (W.card : ℝ) ^ c ≤ ∑ s : Fin (2 ^ p), ((D' s).card : ℝ) ^ c) ∨
      (∃ (M : ℕ) (Z' : Fin M → Finset V) (p_anc q_anc : Fin M → V),
        ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z' ∧
        (∀ j : Fin M,
          Z' j ⊆ R ∧ (Z' j).Nonempty ∧
          p_anc j ∈ W ∧ q_anc j ∈ W ∧ p_anc j ≠ q_anc j ∧ ¬ G.Adj (p_anc j) (q_anc j) ∧
          (∀ z ∈ Z' j, z ≠ p_anc j ∧ z ≠ q_anc j ∧ ¬ G.Adj (p_anc j) z ∧ G.Adj (q_anc j) z) ∧
          (2 * subIndepNum G (Z' j) ≤ subIndepNum G W ∨
            subIndepNum G (Z' j) + d₀ ≤ subIndepNum G W) ∧
          ¬ ∃ X ⊆ Z' j, ∃ Y ⊆ Z' j,
            (Z' j).card ≤ K * X.card ∧ (Z' j).card ≤ K * Y.card ∧ IsPurePair G X Y) ∧
        K_cov * (R \ Finset.univ.biUnion Z').card < W.card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hRn hRW
      by_cases hR_large : W.card ≤ K_cov * R.card
      · have hR_pos : 1 ≤ R.card := by
          by_contra h0
          have hc0 : R.card = 0 := by omega
          rw [hc0, mul_zero] at hR_large; omega
        have hR_ne : R.Nonempty := Finset.card_pos.mp hR_pos
        have hR_le_W : R.card ≤ W.card := Finset.card_le_card hRW
        have hR_ind : subIndepNum G R ≤ a := (subIndepNum_mono hRW).trans hW_ind
        have h4a2R : 4 * a ^ 2 * R.card ≤ D ^ 2 :=
          (Nat.mul_le_mul_left (4 * a ^ 2) hR_le_W).trans h4a2W_le_D2
        rcases anchored_supersaturated_dichotomy_of_inducedFree_cycleGraph_six
          hfree hR_ne ha_pos hR_ind h2a_le_D h4a2R hd₀_ge2 hr_pos with
          hcl_R | hR_small | ⟨Δ, d, X, hΔ_pos, hD3_R, hd1, hdd₀, hX_props, hX_comp⟩ |
          ⟨p₀, q₀, Z₀, hp₀R, hq₀R, hpq_ne, hnot_pq, hZ₀R, hZ₀_ne, hZ₀_anc, _, hZ₀_dropR⟩
        · left
          have hcl_RW : subCliqueNum G R ≤ subCliqueNum G W := subCliqueNum_mono hRW
          calc
            W.card ≤ K_cov * R.card := hR_large
            _ ≤ K_cov * (2 * (D + 1) * subCliqueNum G R) := Nat.mul_le_mul_left K_cov hcl_R
            _ ≤ K_cov * (2 * (D + 1) * subCliqueNum G W) :=
              Nat.mul_le_mul_left K_cov (Nat.mul_le_mul_left _ hcl_RW)
            _ = 2 * K_cov * (D + 1) * subCliqueNum G W := by ring
        · exact Or.inr (Or.inl ⟨R, hRW, hR_large, hR_small⟩)
        · right; right; left
          have hR2_le : R.card ^ 2 ≤ W.card ^ 2 := Nat.pow_le_pow_left hR_le_W 2
          have hD3_W : D ^ 3 ≤ 16 * a ^ 3 * W.card ^ 2 * Δ :=
            hD3_R.trans (Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left (16 * a ^ 3) hR2_le))
          refine ⟨Δ, d, X, hΔ_pos, hD3_W, hd1, hdd₀, fun s => ?_, hX_comp⟩
          exact ⟨(hX_props s).1.trans hRW, (hX_props s).2.1,
            (hX_props s).2.2.trans (subIndepNum_mono hRW)⟩
        · -- Run two-color `(1 / K)`-pure-pair tree amplification on `Z₀ ⊆ R ⊆ W`!
          let p_tree : ℕ := Nat.ceil ((W.card : ℝ) ^ (2 * c) * (2 * (a : ℝ))) + 1
          have hp_pos : 1 ≤ p_tree := by dsimp only [p_tree]; omega
          have hZ₀W : Z₀ ⊆ W := hZ₀R.trans hRW
          have hZ₀_ind : subIndepNum G Z₀ ≤ a := (subIndepNum_mono hZ₀W).trans hW_ind
          have h1_le_Z₀c : (1 : ℝ) ≤ (Z₀.card : ℝ) ^ (2 * c) :=
            Real.one_le_rpow (by exact_mod_cast hZ₀_ne.card_pos) (by positivity)
          have hdepth : (W.card : ℝ) ^ (2 * c) * (2 * (a : ℝ)) ≤
              (2 : ℝ) ^ p_tree * (Z₀.card : ℝ) ^ (2 * c) := by
            have hlt_pow : p_tree < 2 ^ p_tree := p_tree.lt_two_pow_self
            have hle_pow : (p_tree : ℝ) ≤ (2 : ℝ) ^ p_tree := by exact_mod_cast hlt_pow.le
            have hceil_le : (W.card : ℝ) ^ (2 * c) * (2 * (a : ℝ)) ≤ (p_tree : ℝ) := by
              dsimp only [p_tree]
              push_cast
              linarith [Nat.le_ceil ((W.card : ℝ) ^ (2 * c) * (2 * (a : ℝ)))]
            calc
              (W.card : ℝ) ^ (2 * c) * (2 * (a : ℝ))
                  ≤ (p_tree : ℝ) := hceil_le
              _ ≤ (2 : ℝ) ^ p_tree := hle_pow
              _ = (2 : ℝ) ^ p_tree * 1 := by ring
              _ ≤ (2 : ℝ) ^ p_tree * (Z₀.card : ℝ) ^ (2 * c) :=
                mul_le_mul_of_nonneg_left h1_le_Z₀c (by positivity)
          rcases purePairTree_amplified_completeBlockade_or_purePairFree_subcore
            G hK hp_pos ha_pos hc_pos hc_le hZ₀W hZ₀_ne hZ₀_ind hdepth with
            ⟨D', h2p, hD'_props, hD'_comp, hD'_sum⟩ |
            ⟨_, Z'₀, _, hZ'₀Z₀, hZ'₀_ne, _, hZ'₀_ind_le, hZ'₀_noPure⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p_tree, D', h2p, hD'_props, hD'_comp, hD'_sum⟩)))
          · -- Pack prime subcore `Z'₀ ⊆ Z₀ ⊆ R` and recurse on `R \ Z'₀`!
            have hZ'₀R : Z'₀ ⊆ R := hZ'₀Z₀.trans hZ₀R
            have hZ'₀_dropW :
                2 * subIndepNum G Z'₀ ≤ subIndepNum G W ∨
                  subIndepNum G Z'₀ + d₀ ≤ subIndepNum G W := by
              rcases hZ₀_dropR with hmul | hadd
              · exact Or.inl ((Nat.mul_le_mul_left 2 hZ'₀_ind_le).trans
                  (hmul.trans (subIndepNum_mono hRW)))
              · exact Or.inr ((Nat.add_le_add_right hZ'₀_ind_le d₀).trans
                  (hadd.trans (subIndepNum_mono hRW)))
            let R₁ := R \ Z'₀
            have hR₁_lt : R₁.card < n := by
              rw [← hRn]
              obtain ⟨z₀, hz₀⟩ := hZ'₀_ne
              refine Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub => ?_⟩
              exact (Finset.mem_sdiff.mp (hsub (hZ'₀R hz₀))).2 hz₀
            rcases ih R₁.card hR₁_lt R₁ rfl (Finset.sdiff_subset.trans hRW) with
              h1 | h2 | h3 | h4 | ⟨M, Z'_tail, p_tail, q_tail, hdisj_tail, hprops_tail, hrem_lt⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · right; right; right; right
              let Z'_all : Fin (M + 1) → Finset V := Fin.cases Z'₀ Z'_tail
              let p_all : Fin (M + 1) → V := Fin.cases p₀ p_tail
              let q_all : Fin (M + 1) → V := Fin.cases q₀ q_tail
              have hdisj_head : ∀ j : Fin M, Disjoint Z'₀ (Z'_tail j) := by
                intro j
                refine Finset.disjoint_left.mpr (fun x hx0 hxj => ?_)
                exact (Finset.mem_sdiff.mp ((hprops_tail j).1 hxj)).2 hx0
              have hdisj_all :
                  ((Finset.univ : Finset (Fin (M + 1))) : Set (Fin (M + 1))).PairwiseDisjoint
                    Z'_all := by
                intro i₁ _ i₂ _ hne
                rw [Function.onFun]
                revert hne
                refine Fin.cases ?_ (fun j₁ => ?_) i₁
                · refine Fin.cases (fun h => (h rfl).elim) (fun j₂ _ => hdisj_head j₂) i₂
                · refine Fin.cases (fun _ => (hdisj_head j₁).symm) (fun j₂ hne12 => ?_) i₂
                  exact hdisj_tail (Finset.mem_univ _) (Finset.mem_univ _)
                    (fun h => hne12 (congr_arg Fin.succ h))
              have hprops_all : ∀ idx : Fin (M + 1),
                  Z'_all idx ⊆ R ∧ (Z'_all idx).Nonempty ∧
                  p_all idx ∈ W ∧ q_all idx ∈ W ∧
                  p_all idx ≠ q_all idx ∧ ¬ G.Adj (p_all idx) (q_all idx) ∧
                  (∀ z ∈ Z'_all idx, z ≠ p_all idx ∧ z ≠ q_all idx ∧
                    ¬ G.Adj (p_all idx) z ∧ G.Adj (q_all idx) z) ∧
                  (2 * subIndepNum G (Z'_all idx) ≤ subIndepNum G W ∨
                    subIndepNum G (Z'_all idx) + d₀ ≤ subIndepNum G W) ∧
                  ¬ ∃ X ⊆ Z'_all idx, ∃ Y ⊆ Z'_all idx,
                    (Z'_all idx).card ≤ K * X.card ∧ (Z'_all idx).card ≤ K * Y.card ∧
                    IsPurePair G X Y := by
                intro idx
                refine Fin.cases ?_ (fun j => ?_) idx
                · exact ⟨hZ'₀R, hZ'₀_ne, hRW hp₀R, hRW hq₀R, hpq_ne, hnot_pq,
                    fun z hz => hZ₀_anc z (hZ'₀Z₀ hz), hZ'₀_dropW, hZ'₀_noPure⟩
                · exact ⟨((hprops_tail j).1).trans Finset.sdiff_subset,
                    (hprops_tail j).2.1, (hprops_tail j).2.2.1, (hprops_tail j).2.2.2.1,
                    (hprops_tail j).2.2.2.2.1, (hprops_tail j).2.2.2.2.2.1,
                    (hprops_tail j).2.2.2.2.2.2.1, (hprops_tail j).2.2.2.2.2.2.2.1,
                    (hprops_tail j).2.2.2.2.2.2.2.2⟩
              have hsdiff_eq :
                  R \ Finset.univ.biUnion Z'_all = R₁ \ Finset.univ.biUnion Z'_tail := by
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, R₁]
                constructor
                · rintro ⟨hxR, hnot_all⟩
                  refine ⟨⟨hxR, fun hx0 => hnot_all ⟨0, hx0⟩⟩,
                    fun ⟨j, hxj⟩ => hnot_all ⟨j.succ, hxj⟩⟩
                · rintro ⟨⟨hxR, hnot0⟩, hnot_tail⟩
                  refine ⟨hxR, ?_⟩
                  rintro ⟨idx, hx_idx⟩
                  refine Fin.cases (fun h => hnot0 h) (fun j h => hnot_tail ⟨j, h⟩) idx hx_idx
              rw [← hsdiff_eq] at hrem_lt
              exact ⟨M + 1, Z'_all, p_all, q_all, hdisj_all, hprops_all, hrem_lt⟩
      · right; right; right; right
        refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0,
          fun i => Fin.elim0 i, fun j => Fin.elim0 j, ?_⟩
        have hempty : (Finset.univ : Finset (Fin 0)).biUnion Fin.elim0 = (∅ : Finset V) := by simp
        rw [hempty, Finset.sdiff_empty]
        omega
  rcases hpack W.card W rfl Subset.rfl with
    h1 | h2 | h3 | h4 | ⟨M, Z', p_anc, q_anc, hdisj, hprops, hrem_lt⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · right; right; right; right
    have hbi_sub : Finset.univ.biUnion Z' ⊆ W :=
      Finset.biUnion_subset.mpr (fun j _ => (hprops j).1)
    have hcard_split :
        (W \ Finset.univ.biUnion Z').card + (Finset.univ.biUnion Z').card = W.card :=
      Finset.card_sdiff_add_card_eq_card hbi_sub
    have hcov_gt : (K_cov - 1) * W.card < K_cov * (Finset.univ.biUnion Z').card := by
      have hmul_eq : K_cov * (W \ Finset.univ.biUnion Z').card +
          K_cov * (Finset.univ.biUnion Z').card = K_cov * W.card := by
        rw [← Nat.mul_add, hcard_split]
      have hsub_eq : (K_cov - 1) * W.card + W.card = K_cov * W.card := by
        have hk1 : K_cov - 1 + 1 = K_cov := by omega
        calc
          (K_cov - 1) * W.card + W.card = (K_cov - 1 + 1) * W.card := by ring
          _ = K_cov * W.card := by rw [hk1]
      omega
    have hM_pos : 1 ≤ M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      subst hM0
      have h0card : (Finset.univ.biUnion Z').card = 0 := by simp
      rw [h0card, mul_zero] at hcov_gt
      have hk1_pos : 1 ≤ K_cov - 1 := by omega
      have hpos_lhs : 1 ≤ (K_cov - 1) * W.card := Nat.mul_le_mul hk1_pos hW_pos
      omega
    exact ⟨M, Z', p_anc, q_anc, hM_pos, hdisj, hcov_gt, fun j => hprops j⟩

/-- **Anchor-Fiber Non-Neighborhood Inclusion, Independence Drop, and Distinct-Anchor Multiplicity**:
Across any pairwise-disjoint anchored slice family `Z' : Fin M → Finset V` inside `W` with anchors
`p_anc : Fin M → V` in `W` satisfying `∀ j, ∀ z ∈ Z' j, z ≠ p_anc j ∧ ¬ G.Adj (p_anc j) z`:
1. Every anchor fiber `U_p = (Finset.univ.filter (fun j => p_anc j = p)).biUnion Z'` lies inside
   `W.filter (fun z => z ≠ p ∧ ¬ G.Adj p z)` and satisfies `subIndepNum G U_p + 1 ≤ subIndepNum G W`
   for all `p ∈ W`;
2. Whenever `∀ p ∈ Finset.univ.image p_anc, (W.filter (fun z => z ≠ p ∧ ¬ G.Adj p z)).card ≤ Δ_anc`,
   the distinct anchor set `P_anc = Finset.univ.image p_anc ⊆ W` satisfies
   `(Finset.univ.biUnion Z').card ≤ P_anc.card * Δ_anc` and
   `P_anc.card ≤ (subCliqueNum G W + 1) ^ (subIndepNum G W)`. -/
theorem anchor_multiplicity_and_clique_of_anchored_slice_packing
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {M Δ_anc : ℕ}
    {Z' : Fin M → Finset V} {p_anc : Fin M → V}
    (hZ'_W : ∀ j : Fin M, Z' j ⊆ W)
    (hp_W : ∀ j : Fin M, p_anc j ∈ W)
    (hanc_nonadj : ∀ (j : Fin M), ∀ z ∈ Z' j, z ≠ p_anc j ∧ ¬ G.Adj (p_anc j) z)
    (hΔ_anc : ∀ p ∈ Finset.univ.image p_anc,
      (W.filter (fun z => z ≠ p ∧ ¬ G.Adj p z)).card ≤ Δ_anc) :
    let P_anc := Finset.univ.image p_anc
    (∀ p ∈ W,
      let U_p := (Finset.univ.filter (fun j : Fin M => p_anc j = p)).biUnion Z'
      U_p ⊆ W.filter (fun z => z ≠ p ∧ ¬ G.Adj p z) ∧
      subIndepNum G U_p + 1 ≤ subIndepNum G W) ∧
    (Finset.univ.biUnion Z').card ≤ P_anc.card * Δ_anc ∧
    P_anc.card ≤ (subCliqueNum G W + 1) ^ (subIndepNum G W) := by
  intro P_anc
  have hfiber_sub : ∀ p : V,
      (Finset.univ.filter (fun j : Fin M => p_anc j = p)).biUnion Z' ⊆
        W.filter (fun z => z ≠ p ∧ ¬ G.Adj p z) := by
    intro p z hz
    obtain ⟨j, hj_f, hzj⟩ := Finset.mem_biUnion.mp hz
    have hjp : p_anc j = p := (Finset.mem_filter.mp hj_f).2
    subst hjp
    exact Finset.mem_filter.mpr ⟨hZ'_W j hzj, hanc_nonadj j z hzj⟩
  refine ⟨fun p hpW => ?_, ?_, ?_⟩
  · dsimp only
    set U_p := (Finset.univ.filter (fun j : Fin M => p_anc j = p)).biUnion Z'
    refine ⟨hfiber_sub p, ?_⟩
    obtain ⟨I₀, hI₀_sub, hI₀_ind, hI₀_card⟩ := exists_isIndepSet_card_eq_subIndepNum G U_p
    have hp_not_I₀ : p ∉ I₀ := by
      intro hpI₀
      exact (Finset.mem_filter.mp (hfiber_sub p (hI₀_sub hpI₀))).2.1 rfl
    have hins_W : insert p I₀ ⊆ W :=
      Finset.insert_subset_iff.mpr ⟨hpW, hI₀_sub.trans ((hfiber_sub p).trans (Finset.filter_subset _ _))⟩
    have hins_ind : G.IsIndepSet ((insert p I₀ : Finset V) : Set V) := by
      intro x hx y hy hxy
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact (Finset.mem_filter.mp (hfiber_sub x (hI₀_sub hy'))).2.2
      · exact fun h => (Finset.mem_filter.mp (hfiber_sub y (hI₀_sub hx'))).2.2 h.symm
      · exact hI₀_ind hx' hy' hxy
    have hcard_ins : (insert p I₀).card = subIndepNum G U_p + 1 := by
      rw [Finset.card_insert_of_notMem hp_not_I₀, hI₀_card]
    rw [← hcard_ins]
    exact card_le_subIndepNum_of_subset hins_W hins_ind
  · have hbi_eq : Finset.univ.biUnion Z' =
        P_anc.biUnion (fun p => (Finset.univ.filter (fun j : Fin M => p_anc j = p)).biUnion Z') := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
        true_and, P_anc]
      constructor
      · rintro ⟨j, hzj⟩
        exact ⟨p_anc j, ⟨j, rfl⟩, j, rfl, hzj⟩
      · rintro ⟨_, _, j, _, hzj⟩
        exact ⟨j, hzj⟩
    rw [hbi_eq]
    calc
      (P_anc.biUnion (fun p => (Finset.univ.filter (fun j : Fin M => p_anc j = p)).biUnion Z')).card
          ≤ ∑ p ∈ P_anc, ((Finset.univ.filter (fun j : Fin M => p_anc j = p)).biUnion Z').card :=
            Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P_anc, (W.filter (fun z => z ≠ p ∧ ¬ G.Adj p z)).card :=
        Finset.sum_le_sum (fun p _ => Finset.card_le_card (hfiber_sub p))
      _ ≤ ∑ _p ∈ P_anc, Δ_anc := Finset.sum_le_sum (fun p hp => hΔ_anc p hp)
      _ = P_anc.card * Δ_anc := by rw [Finset.sum_const, smul_eq_mul]
  · have hP_sub : P_anc ⊆ W :=
      Finset.image_subset_iff.mpr (fun j _ => hp_W j)
    exact card_le_pow_subCliqueNum_add_one_of_subIndepNum_le G
      (subCliqueNum G W) (subIndepNum G W)
      (subCliqueNum_mono hP_sub) (subIndepNum_mono hP_sub)

/-! ## Part 2: Cross-Slice Non-Edge Poset / Chain-Graph Structure & Adjacent-Anchor `P_4` Wings -/

/-- **Cross-Slice Non-Adjacent-Anchor Poset Incomparability, Sperner Blockade, and `1/2 × 1/2` Pure Pair**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `Z₁, Z₂ ⊆ W` be two anchored slices whose
anchors `p₁, p₂ ∈ W` (`p₁ ≠ p₂`) are **non-adjacent** (`¬ G.Adj p₁ p₂`), with
`∀ z ∈ Z₁, z ≠ p₁ ∧ ¬ G.Adj p₁ z` and `∀ z ∈ Z₂, z ≠ p₂ ∧ ¬ G.Adj p₂ z`.
Partitioning `Z₁` and `Z₂` relative to the opposite anchor into common non-neighbor zones
`Z₁_comm = Z₁.filter (fun x => x ≠ p₂ ∧ ¬ G.Adj p₂ x)`,
`Z₂_comm = Z₂.filter (fun y => y ≠ p₁ ∧ ¬ G.Adj p₁ y)`
and opposite private zones
`Z₁_priv = Z₁.filter (fun x => x ≠ p₂ ∧ G.Adj p₂ x)`,
`Z₂_priv = Z₂.filter (fun y => y ≠ p₁ ∧ G.Adj p₁ y)`:
1. **Cross-Slice Common Non-Neighbor Double Drop**:
   `subIndepNum G (Z₁_comm ∪ Z₂_comm) + 2 ≤ subIndepNum G W`;
2. **Cross-Slice Poset Incomparability Adjacency & Chain-Drop**:
   for any `k`-independent injective probe `I : Fin k → V` inside `Z₁_priv`, any two vertices in
   `Z₂_priv` with `⊆`-incomparable `probeNonNbrs G I` are `G`-adjacent, every Sperner antichain
   `S : Fin m → Finset (Fin k)` induces a complete blockade `IsCompleteBlockade G` on `Z₂_priv`,
   and every co-degree cutoff `d₀ ≤ k` satisfies
   `subIndepNum G (Z₂_priv.filter (fun y => d₀ ≤ (probeNonNbrs G I y).card)) + d₀ ≤ subIndepNum G W`;
3. **Cross-Slice Chain-Graph Exact `1/2 × 1/2` Pure Pair**:
   for any nonempty independent subsets `J₁ ⊆ Z₁_priv` and `J₂ ⊆ Z₂_priv`, there exist nonempty
   `A' ⊆ J₁` and `B' ⊆ J₂` with `J₁.card ≤ 2 * A'.card`, `J₂.card ≤ 2 * B'.card`, and
   `IsPurePair G A' B'`. -/
theorem crossSlice_nonadj_anchors_sperner_and_halfPurePair_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W Z₁ Z₂ : Finset V} {p₁ p₂ : V}
    (hZ₁W : Z₁ ⊆ W) (hZ₂W : Z₂ ⊆ W)
    (hp₁W : p₁ ∈ W) (hp₂W : p₂ ∈ W) (hp_ne : p₁ ≠ p₂) (hnot_pp : ¬ G.Adj p₁ p₂)
    (hanc₁ : ∀ x ∈ Z₁, x ≠ p₁ ∧ ¬ G.Adj p₁ x)
    (hanc₂ : ∀ y ∈ Z₂, y ≠ p₂ ∧ ¬ G.Adj p₂ y) :
    let Z₁_comm := Z₁.filter (fun x => x ≠ p₂ ∧ ¬ G.Adj p₂ x)
    let Z₂_comm := Z₂.filter (fun y => y ≠ p₁ ∧ ¬ G.Adj p₁ y)
    let Z₁_priv := Z₁.filter (fun x => x ≠ p₂ ∧ G.Adj p₂ x)
    let Z₂_priv := Z₂.filter (fun y => y ≠ p₁ ∧ G.Adj p₁ y)
    subIndepNum G (Z₁_comm ∪ Z₂_comm) + 2 ≤ subIndepNum G W ∧
    (∀ {k : ℕ} (I : Fin k → V),
      Function.Injective I →
      (∀ i : Fin k, I i ∈ Z₁_priv) →
      (∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j)) →
      (∀ y₁ ∈ Z₂_priv, ∀ y₂ ∈ Z₂_priv,
        ¬ probeNonNbrs G I y₁ ⊆ probeNonNbrs G I y₂ →
        ¬ probeNonNbrs G I y₂ ⊆ probeNonNbrs G I y₁ →
        G.Adj y₁ y₂) ∧
      (∀ {m : ℕ} (S : Fin m → Finset (Fin k)),
        (∀ r s : Fin m, r ≠ s → ¬ S r ⊆ S s) →
        IsCompleteBlockade G (fun r => exactCodegreeFiber G Z₂_priv I (S r))) ∧
      (∀ {d₀ : ℕ}, d₀ ≤ k →
        subIndepNum G (Z₂_priv.filter (fun y => d₀ ≤ (probeNonNbrs G I y).card)) + d₀ ≤
          subIndepNum G W)) ∧
    (∀ {J₁ J₂ : Finset V},
      J₁ ⊆ Z₁_priv → J₂ ⊆ Z₂_priv →
      G.IsIndepSet (J₁ : Set V) → G.IsIndepSet (J₂ : Set V) →
      J₁.Nonempty → J₂.Nonempty →
      ∃ A' ⊆ J₁, ∃ B' ⊆ J₂,
        A'.Nonempty ∧ B'.Nonempty ∧
        J₁.card ≤ 2 * A'.card ∧ J₂.card ≤ 2 * B'.card ∧ IsPurePair G A' B') := by
  intro Z₁_comm Z₂_comm Z₁_priv Z₂_priv
  have hZ₁_priv_A : Z₁_priv ⊆ W.filter (fun a => a ≠ p₁ ∧ a ≠ p₂ ∧ ¬ G.Adj p₁ a ∧ G.Adj p₂ a) := by
    intro x hx
    obtain ⟨hxZ₁, hxp₂, hadj₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxp₁, hnot₁⟩ := hanc₁ x hxZ₁
    exact Finset.mem_filter.mpr ⟨hZ₁W hxZ₁, hxp₁, hxp₂, hnot₁, hadj₂⟩
  have hZ₂_priv_B : Z₂_priv ⊆ W.filter (fun b => b ≠ p₁ ∧ b ≠ p₂ ∧ G.Adj p₁ b ∧ ¬ G.Adj p₂ b) := by
    intro y hy
    obtain ⟨hyZ₂, hyp₁, hadj₁⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyp₂, hnot₂⟩ := hanc₂ y hyZ₂
    exact Finset.mem_filter.mpr ⟨hZ₂W hyZ₂, hyp₁, hyp₂, hadj₁, hnot₂⟩
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `subIndepNum G (Z₁_comm ∪ Z₂_comm) + 2 ≤ subIndepNum G W`
    have hcomm_both : ∀ z ∈ Z₁_comm ∪ Z₂_comm,
        z ∈ W ∧ z ≠ p₁ ∧ z ≠ p₂ ∧ ¬ G.Adj p₁ z ∧ ¬ G.Adj p₂ z := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz₁ | hz₂
      · obtain ⟨hzZ₁, hzp₂, hnot₂⟩ := Finset.mem_filter.mp hz₁
        obtain ⟨hzp₁, hnot₁⟩ := hanc₁ z hzZ₁
        exact ⟨hZ₁W hzZ₁, hzp₁, hzp₂, hnot₁, hnot₂⟩
      · obtain ⟨hzZ₂, hzp₁, hnot₁⟩ := Finset.mem_filter.mp hz₂
        obtain ⟨hzp₂, hnot₂⟩ := hanc₂ z hzZ₂
        exact ⟨hZ₂W hzZ₂, hzp₁, hzp₂, hnot₁, hnot₂⟩
    obtain ⟨I₀, hI₀_sub, hI₀_ind, hI₀_card⟩ :=
      exists_isIndepSet_card_eq_subIndepNum G (Z₁_comm ∪ Z₂_comm)
    have hp₁_not : p₁ ∉ I₀ := fun h => (hcomm_both p₁ (hI₀_sub h)).2.1 rfl
    have hp₂_not : p₂ ∉ insert p₁ I₀ := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hp_ne.symm, fun h => (hcomm_both p₂ (hI₀_sub h)).2.2.1 rfl⟩
    let I₂ := insert p₂ (insert p₁ I₀)
    have hI₂_W : I₂ ⊆ W := by
      refine Finset.insert_subset_iff.mpr ⟨hp₂W, Finset.insert_subset_iff.mpr ⟨hp₁W, ?_⟩⟩
      exact fun z hz => (hcomm_both z (hI₀_sub hz)).1
    have hI₂_ind : G.IsIndepSet (I₂ : Set V) := by
      intro x hx y hy hxy
      dsimp only [I₂] at hx hy
      rw [Finset.coe_insert, Finset.coe_insert, Set.mem_insert_iff, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | rfl | hx' <;> rcases hy with rfl | rfl | hy'
      · exact (hxy rfl).elim
      · exact fun h => hnot_pp h.symm
      · exact (hcomm_both y (hI₀_sub hy')).2.2.2.2
      · exact hnot_pp
      · exact (hxy rfl).elim
      · exact (hcomm_both y (hI₀_sub hy')).2.2.2.1
      · exact fun h => (hcomm_both x (hI₀_sub hx')).2.2.2.2 h.symm
      · exact fun h => (hcomm_both x (hI₀_sub hx')).2.2.2.1 h.symm
      · exact hI₀_ind hx' hy' hxy
    have hI₂_card : I₂.card = subIndepNum G (Z₁_comm ∪ Z₂_comm) + 2 := by
      dsimp only [I₂]
      rw [Finset.card_insert_of_notMem hp₂_not, Finset.card_insert_of_notMem hp₁_not, hI₀_card]
    rw [← hI₂_card]
    exact card_le_subIndepNum_of_subset hI₂_W hI₂_ind
  · -- 2. Poset incomparability, Sperner blockade, and chain-drop across `(Z₁_priv, Z₂_priv)`
    intro k I hI_inj hI_priv hI_ind
    have hI_A : ∀ i : Fin k,
        I i ∈ W.filter (fun a => a ≠ p₁ ∧ a ≠ p₂ ∧ ¬ G.Adj p₁ a ∧ G.Adj p₂ a) :=
      fun i => hZ₁_priv_A (hI_priv i)
    refine ⟨?_, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hn12 hn21
      exact adj_of_incomparable_probeNonNbrs_of_inducedFree_cycleGraph_six
        hfree hnot_pp W I hI_A hI_ind (hZ₂_priv_B hy₁) (hZ₂_priv_B hy₂) hn12 hn21
    · intro m S hanti
      have hfull := isCompleteBlockade_spernerAntichain_fibers_of_inducedFree_cycleGraph_six
        hfree hnot_pp W I hI_A hI_ind S hanti
      dsimp only at hfull
      intro r s hrs
      have hsub_r : exactCodegreeFiber G Z₂_priv I (S r) ⊆
          exactCodegreeFiber G
            (W.filter (fun b => b ≠ p₁ ∧ b ≠ p₂ ∧ G.Adj p₁ b ∧ ¬ G.Adj p₂ b)) I (S r) := by
        intro y hy
        obtain ⟨hyZ, hyeq⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hZ₂_priv_B hyZ, hyeq⟩
      have hsub_s : exactCodegreeFiber G Z₂_priv I (S s) ⊆
          exactCodegreeFiber G
            (W.filter (fun b => b ≠ p₁ ∧ b ≠ p₂ ∧ G.Adj p₁ b ∧ ¬ G.Adj p₂ b)) I (S s) := by
        intro y hy
        obtain ⟨hyZ, hyeq⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hZ₂_priv_B hyZ, hyeq⟩
      exact ⟨(hfull r s hrs).1.mono hsub_r hsub_s,
        fun x hx y hy => (hfull r s hrs).2 x (hsub_r hx) y (hsub_s hy)⟩
    · intro d₀ hd₀_le_k
      have hsub_ge : Z₂_priv.filter (fun y => d₀ ≤ (probeNonNbrs G I y).card) ⊆
          (W.filter (fun b => b ≠ p₁ ∧ b ≠ p₂ ∧ G.Adj p₁ b ∧ ¬ G.Adj p₂ b)).filter
            (fun y => d₀ ≤ (probeNonNbrs G I y).card) :=
        Finset.filter_subset_filter _ hZ₂_priv_B
      exact (Nat.add_le_add_right (subIndepNum_mono hsub_ge) d₀).trans
        (subIndepNum_codegreeThreshold_add_le_of_inducedFree_cycleGraph_six
          hfree hnot_pp hd₀_le_k I hI_inj hI_A hI_ind)
  · -- 3. Cross-slice `1/2 × 1/2` exact linear pure pair
    intro J₁ J₂ hJ₁ hJ₂ hJ₁_ind hJ₂_ind hJ₁_ne hJ₂_ne
    refine exists_half_purePair_of_nonadj_private_indepSets_of_inducedFree_cycleGraph_six
      hfree hp_ne.symm (fun h => hnot_pp h.symm) hJ₁_ind hJ₂_ind hJ₁_ne hJ₂_ne ?_ ?_
    · intro x hx
      have hxA := (Finset.mem_filter.mp (hZ₁_priv_A (hJ₁ hx))).2
      exact ⟨hxA.2.2.2, hxA.2.2.1⟩
    · intro y hy
      have hyB := (Finset.mem_filter.mp (hZ₂_priv_B (hJ₂ hy))).2
      exact ⟨hyB.2.2.1, hyB.2.2.2⟩

/-- **Cross-Slice Adjacent-Anchor Induced-`P_4` & `P_3` Non-Neighbor-Wing Structure**:
When two slices `Z₁, Z₂ ⊆ W` have **adjacent** anchors `G.Adj p₁ p₂`, any cross-slice non-edge
`¬ G.Adj z₁ z₂` between `z₁ ∈ Z₁` (`¬ G.Adj p₁ z₁`, `G.Adj p₂ z₁`) and `z₂ ∈ Z₂` (`¬ G.Adj p₂ z₂`,
`G.Adj p₁ z₂`, `z₁ ≠ z₂`) forms an induced `P_4` `(z₁, p₂, p₁, z₂)` in `G`, forcing:
1. `IsAnticompletePair G X₁ X₄` between private `z₁`-neighbors `X₁` and private `z₂`-neighbors `X₄`
   in `W`, **and**
2. for every common non-neighbor hub `y` (`¬ G.Adj y z₁ ∧ ¬ G.Adj y p₂ ∧ ¬ G.Adj y p₁`),
   `IsCompletePair G Y₀ Y₂` between the `(z₁, y)`-wing `Y₀` and `(p₁, y)`-wing `Y₂` in `W`. -/
theorem crossSlice_adj_anchors_inducedP4_and_wings_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    (W : Finset V) {p₁ p₂ z₁ z₂ : V}
    (hadj_pp : G.Adj p₁ p₂)
    (hnot_p₁z₁ : ¬ G.Adj p₁ z₁) (hadj_p₂z₁ : G.Adj p₂ z₁)
    (hnot_p₂z₂ : ¬ G.Adj p₂ z₂) (hadj_p₁z₂ : G.Adj p₁ z₂)
    (hnot_z₁z₂ : ¬ G.Adj z₁ z₂) :
    let X₁ := W.filter (fun x =>
      x ∉ ({z₁, p₂, p₁, z₂} : Finset V) ∧
      G.Adj x z₁ ∧ ¬ G.Adj x p₂ ∧ ¬ G.Adj x p₁ ∧ ¬ G.Adj x z₂)
    let X₄ := W.filter (fun y =>
      y ∉ ({z₁, p₂, p₁, z₂} : Finset V) ∧
      G.Adj y z₂ ∧ ¬ G.Adj y z₁ ∧ ¬ G.Adj y p₂ ∧ ¬ G.Adj y p₁)
    IsAnticompletePair G X₁ X₄ ∧
    (∀ y : V, ¬ G.Adj y z₁ → ¬ G.Adj y p₂ → ¬ G.Adj y p₁ →
      let Q : Finset V := {z₁, p₂, p₁, y}
      let Y₀ := W.filter (fun w =>
        w ∉ Q ∧ G.Adj w z₁ ∧ G.Adj w y ∧ ¬ G.Adj w p₂ ∧ ¬ G.Adj w p₁)
      let Y₂ := W.filter (fun w =>
        w ∉ Q ∧ G.Adj w p₁ ∧ G.Adj w y ∧ ¬ G.Adj w z₁ ∧ ¬ G.Adj w p₂)
      IsCompletePair G Y₀ Y₂) := by
  refine ⟨?_, ?_⟩
  · exact isAnticompletePair_privateNeighbors_of_induced_P4_of_inducedFree_cycleGraph_six
      hfree hadj_p₂z₁.symm hadj_pp.symm hadj_p₁z₂
      (fun h => hnot_p₁z₁ h.symm) hnot_z₁z₂ hnot_p₂z₂ W
  · intro y hyz₁ hyp₂ hyp₁
    exact isCompletePair_p3_nonneighbor_wings_of_inducedFree_cycleGraph_six
      hfree hadj_p₂z₁.symm hadj_pp.symm (fun h => hnot_p₁z₁ h.symm)
      hyz₁ hyp₂ hyp₁ W

/-! ## Part 3: Cross-Slice Independence Rebuilding, Forced Complete Pairs, & Active-Potential Closure -/

/-- **Half-Covering Independence Drop vs. Strictly Cross-Slice `k`-Independent-Set Packing**:
Let `Z' : Fin M → Finset V` be a family of slices inside `W` (`2 ≤ W.card`) whose union
`U' = Finset.univ.biUnion Z' ⊆ W` covers strictly more than `3 / 4` of `W` (`3 * W.card < 4 * U'.card`)
and where every slice satisfies `subIndepNum G (Z' j) ≤ b`.
For any rebuilding threshold `k` with `b < k`:
1. **Either** there exists a proper subset `U'' ⊂ W` (`U'' ⊆ U'`, `U''.card < W.card`) covering
   **at least half of `W`** (`W.card ≤ 2 * U''.card`) with `subIndepNum G U'' ≤ k - 1`, **or**
2. **Or** there exist `T ≥ 1` and pairwise-disjoint `k`-independent sets `J : Fin T → Finset V`
   inside `U'` covering **more than `1 / 4` of `W`** (`W.card < 4 * (Finset.univ.biUnion J).card`)
   such that **every** `J t` is strictly cross-slice: `∀ t j, k - b ≤ (J t \ Z' j).card`. -/
theorem halfCovering_indepDrop_or_crossSlice_indepPacking
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} (hW2 : 2 ≤ W.card)
    {M b k : ℕ} {Z' : Fin M → Finset V}
    (hZ'_W : ∀ j : Fin M, Z' j ⊆ W)
    (hcov34 : 3 * W.card < 4 * (Finset.univ.biUnion Z').card)
    (hZ'_ind : ∀ j : Fin M, subIndepNum G (Z' j) ≤ b)
    (hbk : b < k) :
    (∃ U'' ⊆ Finset.univ.biUnion Z',
      U'' ⊆ W ∧ U''.card < W.card ∧ W.card ≤ 2 * U''.card ∧
      subIndepNum G U'' ≤ k - 1) ∨
    (∃ (T : ℕ) (J : Fin T → Finset V),
      1 ≤ T ∧
      ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J ∧
      W.card < 4 * (Finset.univ.biUnion J).card ∧
      ∀ t : Fin T,
        J t ⊆ Finset.univ.biUnion Z' ∧
        G.IsIndepSet ((J t) : Set V) ∧
        (J t).card = k ∧
        ∀ j : Fin M, k - b ≤ (J t \ Z' j).card) := by
  let U' := Finset.univ.biUnion Z'
  have hU'W : U' ⊆ W := Finset.biUnion_subset.mpr (fun j _ => hZ'_W j)
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨T, R, J, hRU', hR_ind, hJ_props, hJ_disj, hU'_split⟩ :=
    exists_indep_packing_and_bounded_residual G hk_pos U'
  by_cases hR_half : W.card ≤ 2 * R.card
  · left
    have hRW : R ⊆ W := hRU'.trans hU'W
    by_cases hR_lt : R.card < W.card
    · exact ⟨R, hRU', hRW, hR_lt, hR_half, hR_ind⟩
    · have hR_eq : R.card = W.card := le_antisymm (Finset.card_le_card hRW) (not_lt.mp hR_lt)
      have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀R⟩ := hR_ne
      let U'' := R.erase v₀
      have hU''R : U'' ⊆ R := Finset.erase_subset v₀ R
      have hU''_card : U''.card = W.card - 1 := by
        rw [Finset.card_erase_of_mem hv₀R, hR_eq]
      refine ⟨U'', hU''R.trans hRU', hU''R.trans hRW, by omega, by omega,
        (subIndepNum_mono hU''R).trans hR_ind⟩
  · right
    have hdisj_set : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J :=
      fun t₁ _ t₂ _ hne => hJ_disj t₁ t₂ hne
    have hbiJ_card : (Finset.univ.biUnion J).card = T * k := by
      rw [Finset.card_biUnion hdisj_set]
      simp [fun t => (hJ_props t).2.2.2]
    have hW_lt_4biJ : W.card < 4 * (Finset.univ.biUnion J).card := by
      rw [hbiJ_card]
      change 3 * W.card < 4 * U'.card at hcov34
      omega
    have hT_pos : 1 ≤ T := by
      by_contra h0
      have hT0 : T = 0 := by omega
      subst hT0
      rw [zero_mul] at hbiJ_card
      omega
    refine ⟨T, J, hT_pos, hdisj_set, hW_lt_4biJ, fun t => ?_⟩
    refine ⟨(hJ_props t).1, (hJ_props t).2.2.1, (hJ_props t).2.2.2, fun j => ?_⟩
    -- `(J t ∩ Z' j)` is an independent subset of `Z' j`, so `(J t ∩ Z' j).card ≤ b`!
    have hinter_sub : J t ∩ Z' j ⊆ Z' j := Finset.inter_subset_right
    have hinter_ind : G.IsIndepSet (((J t ∩ Z' j : Finset V) : Set V)) :=
      ((hJ_props t).2.2.1).mono (by intro x hx; exact (Finset.mem_inter.mp hx).1)
    have hinter_le_b : (J t ∩ Z' j).card ≤ b :=
      (card_le_subIndepNum_of_subset hinter_sub hinter_ind).trans (hZ'_ind j)
    have hsplit_Jt : (J t \ Z' j).card + (J t ∩ Z' j).card = (J t).card :=
      Finset.card_sdiff_add_card_inter (J t) (Z' j)
    have hJt_card := (hJ_props t).2.2.2
    omega

/-- **Forced Linear Complete Pair vs. `2K_2`-Non-Edge Complete Residual Between Rebuilt Independent Sets**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `J₁, J₂ ⊆ W` be disjoint independent sets
in `G` with `subIndepNum G W ≤ a`, `a / 2 < J₁.card`, and `a / 2 < J₂.card`.
Then **either**:
1. **Chain-Graph Forced Exact Linear Complete Pair (Eliminating the Anticomplete Branch)**:
   there exist nonempty `A' ⊆ J₁` and `B' ⊆ J₂` with `J₁.card ≤ A'.card + a / 2`,
   `J₂.card ≤ B'.card + a / 2`, and `IsCompletePair G A' B'`, **or**
2. **Induced `2K_2` of Non-Edges with Exact Complete Common-Neighbor Residual `A₀₀ × B₀₀`**:
   there exist `u₁, u₂ ∈ J₁` (`u₁ ≠ u₂`) and `v₁, v₂ ∈ J₂` (`v₁ ≠ v₂`) with
   `¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁` such that
   `A₀₀ = J₁.filter (fun x => G.Adj x v₁ ∧ G.Adj x v₂)` and
   `B₀₀ = J₂.filter (fun y => G.Adj u₁ y ∧ G.Adj u₂ y)`
   form an exact complete pair `IsCompletePair G A₀₀ B₀₀`. -/
theorem completePair_or_twoK2_nonedges_between_rebuilt_indepSets_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W J₁ J₂ : Finset V} {a : ℕ}
    (hJ₁W : J₁ ⊆ W) (hJ₂W : J₂ ⊆ W) (hdisj : Disjoint J₁ J₂)
    (hJ₁_ind : G.IsIndepSet (J₁ : Set V)) (hJ₂_ind : G.IsIndepSet (J₂ : Set V))
    (hW_ind : subIndepNum G W ≤ a)
    (hJ₁_gt : a / 2 < J₁.card) (hJ₂_gt : a / 2 < J₂.card) :
    (∃ A' ⊆ J₁, ∃ B' ⊆ J₂,
      A'.Nonempty ∧ B'.Nonempty ∧
      J₁.card ≤ A'.card + a / 2 ∧ J₂.card ≤ B'.card + a / 2 ∧
      IsCompletePair G A' B') ∨
    (∃ u₁ ∈ J₁, ∃ u₂ ∈ J₁, ∃ v₁ ∈ J₂, ∃ v₂ ∈ J₂,
      u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
      ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁ ∧
      IsCompletePair G
        (J₁.filter (fun x => G.Adj x v₁ ∧ G.Adj x v₂))
        (J₂.filter (fun y => G.Adj u₁ y ∧ G.Adj u₂ y))) := by
  by_cases h2match : ∃ u₁ ∈ J₁, ∃ u₂ ∈ J₁, ∃ v₁ ∈ J₂, ∃ v₂ ∈ J₂,
      ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁
  · right
    obtain ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hnot11, hnot22, hadj12, hadj21⟩ := h2match
    have hu_ne : u₁ ≠ u₂ := fun h => hnot11 (h ▸ hadj21)
    have hv_ne : v₁ ≠ v₂ := fun h => hnot11 (h ▸ hadj12)
    let A₀₀ := J₁.filter (fun x => G.Adj x v₁ ∧ G.Adj x v₂)
    let B₀₀ := J₂.filter (fun y => G.Adj u₁ y ∧ G.Adj u₂ y)
    refine ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hu_ne, hv_ne,
      hnot11, hnot22, hadj12, hadj21,
      ⟨hdisj.mono (Finset.filter_subset _ J₁) (Finset.filter_subset _ J₂), ?_⟩⟩
    intro x hx y hy
    by_contra hnot_xy
    obtain ⟨hxJ₁, hxv₁, hxv₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyJ₂, hu₁y, hu₂y⟩ := Finset.mem_filter.mp hy
    let a_fn : Fin 3 → V
      | ⟨0, _⟩ => u₁
      | ⟨1, _⟩ => u₂
      | ⟨2, _⟩ => x
    let b_fn : Fin 3 → V
      | ⟨0, _⟩ => v₁
      | ⟨1, _⟩ => v₂
      | ⟨2, _⟩ => y
    have ha_mem : ∀ i : Fin 3, a_fn i ∈ (J₁ : Set V) := by
      intro i; fin_cases i <;> simp [a_fn, hu₁, hu₂, hxJ₁]
    have hb_mem : ∀ j : Fin 3, b_fn j ∈ (J₂ : Set V) := by
      intro j; fin_cases j <;> simp [b_fn, hv₁, hv₂, hyJ₂]
    have hcrown : ∀ i j : Fin 3, G.Adj (a_fn i) (b_fn j) ↔ i ≠ j := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [a_fn, b_fn, hnot11, hnot22, hadj12, hadj21, hu₁y, hu₂y, hxv₁, hxv₂, hnot_xy]
    exact no_three_crown_of_inducedFree_cycleGraph_six
      hfree hJ₁_ind hJ₂_ind a_fn b_fn ha_mem hb_mem hcrown
  · -- No `2K_2` of non-edges: non-neighborhoods in `J₂` are `⊆`-nested!
    left
    let nonNbr₂ : V → Finset V := fun x => J₂.filter (fun y => ¬ G.Adj x y)
    have hnested : ∀ {x₁ x₂ : V}, x₁ ∈ J₁ → x₂ ∈ J₁ →
        nonNbr₂ x₁ ⊆ nonNbr₂ x₂ ∨ nonNbr₂ x₂ ⊆ nonNbr₂ x₁ := by
      intro x₁ x₂ hx₁ hx₂
      by_contra hnot
      push Not at hnot
      obtain ⟨hn12, hn21⟩ := hnot
      rw [Finset.not_subset] at hn12 hn21
      obtain ⟨v₁, hv₁_in, hv₁_out⟩ := hn12
      obtain ⟨v₂, hv₂_in, hv₂_out⟩ := hn21
      obtain ⟨hv₁J₂, hnot11⟩ := Finset.mem_filter.mp hv₁_in
      obtain ⟨hv₂J₂, hnot22⟩ := Finset.mem_filter.mp hv₂_in
      have hadj21 : G.Adj x₂ v₁ := by
        by_contra h; exact hv₁_out (Finset.mem_filter.mpr ⟨hv₁J₂, h⟩)
      have hadj12 : G.Adj x₁ v₂ := by
        by_contra h; exact hv₂_out (Finset.mem_filter.mpr ⟨hv₂J₂, h⟩)
      exact h2match ⟨x₁, hx₁, x₂, hx₂, v₁, hv₁J₂, v₂, hv₂J₂, hnot11, hnot22, hadj12, hadj21⟩
    let A_heavy := J₁.filter (fun x => a / 2 + 1 ≤ (nonNbr₂ x).card)
    let A_light := J₁.filter (fun x => ¬ (a / 2 + 1 ≤ (nonNbr₂ x).card))
    have hpartA : A_heavy.card + A_light.card = J₁.card :=
      Finset.card_filter_add_card_filter_not (fun x => a / 2 + 1 ≤ (nonNbr₂ x).card)
    have hAh_le : A_heavy.card ≤ a / 2 := by
      by_contra hgt
      have hge : a / 2 + 1 ≤ A_heavy.card := by omega
      have hAh_ne : A_heavy.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x_min, hxmin_Ah, hxmin_min⟩ :=
        A_heavy.exists_min_image (fun x => (nonNbr₂ x).card) hAh_ne
      obtain ⟨hxmin_J₁, hxmin_deg⟩ := Finset.mem_filter.mp hxmin_Ah
      have hsub_all : ∀ x ∈ A_heavy, nonNbr₂ x_min ⊆ nonNbr₂ x := by
        intro x hxAh
        have hxJ₁ : x ∈ J₁ := (Finset.mem_filter.mp hxAh).1
        rcases hnested hxmin_J₁ hxJ₁ with h12 | h21
        · exact h12
        · have heq := Finset.eq_of_subset_of_card_le h21 (hxmin_min x hxAh)
          rw [heq]
      let B_bad := nonNbr₂ x_min
      have hB_bad_J₂ : B_bad ⊆ J₂ := Finset.filter_subset _ J₂
      have hdisj_bad : Disjoint A_heavy B_bad :=
        hdisj.mono (Finset.filter_subset _ J₁) hB_bad_J₂
      have hund_W : A_heavy ∪ B_bad ⊆ W :=
        Finset.union_subset ((Finset.filter_subset _ J₁).trans hJ₁W) (hB_bad_J₂.trans hJ₂W)
      have hund_ind : G.IsIndepSet (((A_heavy ∪ B_bad : Finset V) : Set V)) := by
        intro u hu v hv huv
        rw [Finset.coe_union, Set.mem_union] at hu hv
        rcases hu with huA | huB <;> rcases hv with hvA | hvB
        · exact hJ₁_ind (Finset.filter_subset _ J₁ huA) (Finset.filter_subset _ J₁ hvA) huv
        · exact (Finset.mem_filter.mp (hsub_all u huA hvB)).2
        · exact fun h => (Finset.mem_filter.mp (hsub_all v hvA huB)).2 h.symm
        · exact hJ₂_ind (hB_bad_J₂ huB) (hB_bad_J₂ hvB) huv
      have hcard_bad : (A_heavy ∪ B_bad).card ≤ a :=
        (card_le_subIndepNum_of_subset hund_W hund_ind).trans hW_ind
      rw [Finset.card_union_of_disjoint hdisj_bad] at hcard_bad
      change a / 2 + 1 ≤ B_bad.card at hxmin_deg
      omega
    have hAl_card : J₁.card ≤ A_light.card + a / 2 := by omega
    have hAl_ne : A_light.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x_max, hxmax_Al, hxmax_max⟩ :=
      A_light.exists_max_image (fun x => (nonNbr₂ x).card) hAl_ne
    obtain ⟨hxmax_J₁, hxmax_lt⟩ := Finset.mem_filter.mp hxmax_Al
    have hxmax_le : (nonNbr₂ x_max).card ≤ a / 2 := by omega
    have hsup_all : ∀ x ∈ A_light, nonNbr₂ x ⊆ nonNbr₂ x_max := by
      intro x hxAl
      have hxJ₁ : x ∈ J₁ := (Finset.mem_filter.mp hxAl).1
      rcases hnested hxJ₁ hxmax_J₁ with h12 | h21
      · exact h12
      · have heq := Finset.eq_of_subset_of_card_le h21 (hxmax_max x hxAl)
        rw [heq]
    let B_good := J₂.filter (fun y => G.Adj x_max y)
    have hpartB : B_good.card + (nonNbr₂ x_max).card = J₂.card :=
      Finset.card_filter_add_card_filter_not (fun y => G.Adj x_max y)
    have hBg_card : J₂.card ≤ B_good.card + a / 2 := by omega
    have hBg_ne : B_good.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨A_light, Finset.filter_subset _ J₁, B_good, Finset.filter_subset _ J₂,
      hAl_ne, hBg_ne, hAl_card, hBg_card,
      ⟨hdisj.mono (Finset.filter_subset _ J₁) (Finset.filter_subset _ J₂), ?_⟩⟩
    intro x hx y hy
    obtain ⟨hyJ₂, hadj_max⟩ := Finset.mem_filter.mp hy
    by_contra hnot_xy
    have hy_non : y ∈ nonNbr₂ x := Finset.mem_filter.mpr ⟨hyJ₂, hnot_xy⟩
    exact (Finset.mem_filter.mp (hsup_all x hx hy_non)).2 hadj_max

/-- **Active-Potential Scale-Free Blockade / Independence-Drop Induction Engine**:
Strengthens `subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop` by requiring the
dichotomy `hdich` **only at active nodes** where `(M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E < (W.card : ℝ) ^ c`
(at `E / c = Real.log 2 / (- Real.log (7 / 8)) > 5`, this automatically guarantees `M₁ * a ^ 5 < W.card`
at every recursive node without losing the inductive invariant when `W` shrinks!). -/
theorem subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop_of_activePotential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M₁ : ℕ} (hM₁ : 3 ≤ M₁)
    {c E : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3) (hE_pos : 0 < E)
    {U₀ : Finset V}
    (hdich : ∀ W ⊆ U₀, M₁ ≤ W.card → 3 ≤ subIndepNum G W →
      (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E < (W.card : ℝ) ^ c →
      (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
      (∃ (r : ℕ) (D' : Fin r → Finset V),
        2 ≤ r ∧
        (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
        IsCompleteBlockade G D' ∧
        (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c) ∨
      (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)) :
    ∀ {W : Finset V}, W ⊆ U₀ → W.Nonempty →
      (W.card : ℝ) ^ c ≤
        (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
  have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
  have hM₁c_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) ^ c := Real.one_le_rpow hM₁_ge1 hc_pos.le
  have hmain : ∀ (n : ℕ) (W : Finset V), W.card = n → W ⊆ U₀ → W.Nonempty →
      (W.card : ℝ) ^ c ≤
        (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W hWn hWU₀ hW_ne
      have h1_le_cl : (1 : ℝ) ≤ (subCliqueNum G W : ℝ) := by
        exact_mod_cast one_le_subCliqueNum hW_ne
      have h1_le_ind : (1 : ℝ) ≤ (subIndepNum G W : ℝ) := by
        exact_mod_cast one_le_subIndepNum hW_ne
      have h1_le_indE : (1 : ℝ) ≤ (subIndepNum G W : ℝ) ^ E :=
        Real.one_le_rpow h1_le_ind hE_pos.le
      have h1_le_pot : (1 : ℝ) ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E :=
        one_le_mul_of_one_le_of_one_le hM₁c_ge1 h1_le_indE
      by_cases hact : (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E < (W.card : ℝ) ^ c
      · by_cases hlarge : M₁ ≤ W.card
        · by_cases hα3 : 3 ≤ subIndepNum G W
          · rcases hdich W hWU₀ hlarge hα3 hact with
              hcl_base | ⟨r, D', hr2, hD'_props, hD'_comp, hD'_sum⟩ |
              ⟨Z, hZW, hZ_ne, hZ_lt, hZ_pot⟩
            · calc
                (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) := hcl_base
                _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
                  nlinarith [Nat.cast_nonneg (α := ℝ) (subCliqueNum G W)]
            · have hDs_lt : ∀ s : Fin r, (D' s).card < n := by
                intro s
                let s' : Fin r := if s.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                have hne_ss' : s ≠ s' := by
                  intro h
                  have hv := congr_arg Fin.val h
                  dsimp only [s'] at hv
                  by_cases hs0 : s.1 = 0 <;> simp [hs0] at hv
                have hdisj := (hD'_comp s s' hne_ss').1
                have hsum_le : (D' s).card + (D' s').card ≤ W.card := by
                  rw [← Finset.card_union_of_disjoint hdisj]
                  exact Finset.card_le_card (Finset.union_subset (hD'_props s).1 (hD'_props s').1)
                have hs'_pos : 1 ≤ (D' s').card := (hD'_props s').2.card_pos
                omega
              have hih_s : ∀ s : Fin r, ((D' s).card : ℝ) ^ c ≤
                  ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G (D' s) : ℝ) := by
                intro s
                have h1 := ih (D' s).card (hDs_lt s) (D' s) rfl
                  ((hD'_props s).1.trans hWU₀) (hD'_props s).2
                have hind_mono : (subIndepNum G (D' s) : ℝ) ^ E ≤ (subIndepNum G W : ℝ) ^ E :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _)
                    (by exact_mod_cast subIndepNum_mono (hD'_props s).1) hE_pos.le
                exact h1.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hind_mono (by positivity)) (Nat.cast_nonneg _))
              have hcl_sup :
                  (∑ s : Fin r, (subCliqueNum G (D' s) : ℝ)) ≤ (subCliqueNum G W : ℝ) := by
                exact_mod_cast sum_subCliqueNum_le_of_isCompleteBlockade
                  (fun s => (hD'_props s).1) hD'_comp
              calc
                (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c := hD'_sum
                _ ≤ ∑ s : Fin r,
                      (((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G (D' s) : ℝ)) :=
                  Finset.sum_le_sum (fun s _ => hih_s s)
                _ = ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) *
                      (∑ s : Fin r, (subCliqueNum G (D' s) : ℝ)) := by
                  rw [← Finset.mul_sum]
                _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) :=
                  mul_le_mul_of_nonneg_left hcl_sup (by positivity)
            · have ihZ := ih Z.card (by omega) Z rfl (hZW.trans hWU₀) hZ_ne
              have hclZ : (subCliqueNum G Z : ℝ) ≤ (subCliqueNum G W : ℝ) := by
                exact_mod_cast subCliqueNum_mono hZW
              have hZ_ind_pos : (0 : ℝ) < (subIndepNum G Z : ℝ) ^ E := by
                have h1 : (1 : ℝ) ≤ (subIndepNum G Z : ℝ) := by
                  exact_mod_cast one_le_subIndepNum hZ_ne
                positivity
              have hmul1 : (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
                  ((M₁ : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E * (subCliqueNum G W : ℝ)) *
                    (subIndepNum G W : ℝ) ^ E := by
                refine hZ_pot.trans ?_
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact ihZ.trans (mul_le_mul_of_nonneg_left hclZ (by positivity))
              have hmul2 : (subIndepNum G Z : ℝ) ^ E * (W.card : ℝ) ^ c ≤
                  (subIndepNum G Z : ℝ) ^ E *
                    ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ)) := by
                linarith
              exact le_of_mul_le_mul_left hmul2 hZ_ind_pos
          · have hα2 : subIndepNum G W ≤ 2 := by omega
            have hquad := two_mul_card_le_subCliqueNum_of_subIndepNum_le_two G hα2
            have hcl_ge1 : 1 ≤ subCliqueNum G W := one_le_subCliqueNum hW_ne
            have hcub : W.card ≤ (subCliqueNum G W) ^ 3 := by
              by_cases hcl2 : 2 ≤ subCliqueNum G W
              · have hq2 : subCliqueNum G W + 3 ≤ 2 * (subCliqueNum G W) ^ 2 := by nlinarith
                have hq3 : 2 * W.card ≤ 2 * (subCliqueNum G W) ^ 3 := by
                  calc
                    2 * W.card ≤ subCliqueNum G W * (subCliqueNum G W + 3) := hquad
                    _ ≤ subCliqueNum G W * (2 * (subCliqueNum G W) ^ 2) :=
                      Nat.mul_le_mul_left _ hq2
                    _ = 2 * (subCliqueNum G W) ^ 3 := by ring
                omega
              · have hcl1 : subCliqueNum G W = 1 := by omega
                rw [hcl1] at hquad; omega
            have hcub_r : (W.card : ℝ) ≤ (subCliqueNum G W : ℝ) ^ (3 : ℕ) := by exact_mod_cast hcub
            have hw_rpow : (W.card : ℝ) ^ (1 / 3 : ℝ) ≤ (subCliqueNum G W : ℝ) := by
              have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hcub_r (by norm_num : (0 : ℝ) ≤ 1 / 3)
              have hrhs : ((subCliqueNum G W : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) =
                  (subCliqueNum G W : ℝ) := by
                rw [← Real.rpow_natCast (subCliqueNum G W : ℝ) 3,
                  ← Real.rpow_mul (Nat.cast_nonneg _)]
                norm_num
              rwa [hrhs] at h1
            have hW_ge1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_ne.card_pos
            calc
              (W.card : ℝ) ^ c ≤ (W.card : ℝ) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hW_ge1 hc_le
              _ ≤ (subCliqueNum G W : ℝ) := hw_rpow
              _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
                nlinarith [Nat.cast_nonneg (α := ℝ) (subCliqueNum G W)]
        · -- `W.card < M₁` contradicts `hact` since `(W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c`!
          have hW_le_M₁ : (W.card : ℝ) ≤ (M₁ : ℝ) := by
            have : W.card ≤ M₁ := (not_le.mp hlarge).le
            exact_mod_cast this
          have hWc_le : (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
            calc
              (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hW_le_M₁ hc_pos.le
              _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
                nlinarith [Real.rpow_nonneg (Nat.cast_nonneg M₁) c]
          linarith
      · -- Inactive node: `(W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E`!
        have hle := not_lt.mp hact
        calc
          (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := hle
          _ ≤ ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G W : ℝ) := by
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg M₁) c,
              Real.rpow_nonneg (Nat.cast_nonneg (subIndepNum G W)) E]
          _ = (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by ring
  exact fun {W} hWU₀ hW_ne => hmain W.card W rfl hWU₀ hW_ne

/-- **Unconditional Closure of `HasErdosHajnalProperty (cycleGraph 6)` from Blocking Cross-Slice
`ρ₁`-Independence Rebuilding Across `> 3 / 4`-Covering Anchored Prime `ρ₀`-Drop Packings**:
Let `K ≥ 2`, `M₁ ≥ 3`, `0 < c ≤ 1 / 3`, and `0 ≤ ρ₀ ≤ ρ₁ < 1` (`0 < ρ₁`), with
`E = (c * Real.log 2) / (- Real.log ρ₁)` and `δ = min (1 / 4) (c / (2 * E))`.
Suppose on every `(1 / K)`-pure-pair-free `P_4 ∧ 2K_2 ∧ C_4` core `H` (`(H.indepNum : ℝ) ≤ (m : ℝ) ^ δ`),
every active subset `W : Finset (Fin m)` (`M₁ ≤ W.card`, `3 ≤ subIndepNum H W`,
`(M₁ : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E < (W.card : ℝ) ^ c`) satisfies **at least one** of:
1. `(W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ)`,
2. a scale-free `r`-block complete blockade (`2 ≤ r`, `IsCompleteBlockade H D'`,
   `(W.card : ℝ) ^ c ≤ ∑ s, ((D' s).card : ℝ) ^ c`), or
3. a `> 3 / 4`-covering slice packing `Z' : Fin M → Finset (Fin m)` inside `W`
   (`3 * W.card < 4 * (Finset.univ.biUnion Z').card`,
   `∀ j, (subIndepNum H (Z' j) : ℝ) ≤ ρ₀ * (subIndepNum H W : ℝ)`) across which strictly cross-slice
   `(⌊ρ₁ * α(H[W])⌋ + 1)`-independent sets **cannot** pack more than `1 / 4` of `W`.
Then **`HasErdosHajnalProperty (cycleGraph 6)` holds unconditionally for all finite graphs**. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_no_crossSlice_indepRebuilding
    {K M₁ : ℕ} (hK : 2 ≤ K) (hM₁ : 3 ≤ M₁)
    {c ρ₀ ρ₁ : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁) (hρ₁_pos : 0 < ρ₁) (hρ₁_lt1 : ρ₁ < 1)
    (hno_rebuild :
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
            ¬ ∃ (T : ℕ) (J : Fin T → Finset (Fin m)),
              1 ≤ T ∧
              ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J ∧
              W.card < 4 * (Finset.univ.biUnion J).card ∧
              ∀ t : Fin T,
                J t ⊆ Finset.univ.biUnion Z' ∧
                H.IsIndepSet ((J t) : Set (Fin m)) ∧
                (J t).card = k ∧
                ∀ j : Fin M, k - b ≤ (J t \ Z' j).card)) :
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
      rcases hno_rebuild m hm_ge1 H hfreeH hindH hnopureH hp4H h2k2H hc4H W hW_M₁ hW_α3 hact with
        hcl | hblock | ⟨M, Z', hZ'_props, hcov34, hnot_pack⟩
      · exact Or.inl hcl
      · exact Or.inr (Or.inl hblock)
      · right; right
        let b : ℕ := Nat.floor (ρ₀ * (subIndepNum H W : ℝ))
        let k : ℕ := Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) + 1
        have hW2 : 2 ≤ W.card := by omega
        have hZ'_W : ∀ j : Fin M, Z' j ⊆ W := fun j => (hZ'_props j).1
        have hZ'_b : ∀ j : Fin M, subIndepNum H (Z' j) ≤ b := by
          intro j
          exact Nat.le_floor (hZ'_props j).2
        have hbk : b < k := by
          have hle_fl : b ≤ Nat.floor (ρ₁ * (subIndepNum H W : ℝ)) :=
            Nat.floor_mono (mul_le_mul_of_nonneg_right hρ₀_le_ρ₁ (Nat.cast_nonneg _))
          dsimp only [k]; omega
        rcases halfCovering_indepDrop_or_crossSlice_indepPacking H hW2 hZ'_W hcov34 hZ'_b hbk with
          ⟨U'', _, hU''W, hU''_lt, hW_2U'', hU''_ind⟩ | hpack_ex
        · have hU''_ne : U''.Nonempty := Finset.card_pos.mp (by omega)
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
        · exact (hnot_pack hpack_ex).elim)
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

/-- **Non-Vacuity & Chain-Graph Complete-Pair Satisfiability Witness (`K_{3,3} \ e` on `Fin 6`)**:
Exhibits an explicit 6-vertex graph `G` (`K_{3,3}` minus a single cross-edge `{0, 3}`) satisfying
`InducedFree (cycleGraph 6) G`, `subIndepNum G univ ≤ 3`, with disjoint 3-independent sets
`J₁ = {0, 1, 2}` and `J₂ = {3, 4, 5}` (`3 / 2 = 1 < 3`, nontrivial cross-non-edge `¬ G.Adj 0 3`),
from which `completePair_or_twoK2_nonedges_between_rebuilt_indepSets_of_inducedFree_cycleGraph_six`
non-vacuously extracts an exact `2 × 2` complete pair `IsCompletePair G A' B'`. -/
theorem crossSlice_chainGraph_completePair_satisfiability_witness :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj)
      (J₁ J₂ : Finset (Fin 6)),
      InducedFree (cycleGraph 6) G ∧
      Disjoint J₁ J₂ ∧
      G.IsIndepSet (J₁ : Set (Fin 6)) ∧
      G.IsIndepSet (J₂ : Set (Fin 6)) ∧
      subIndepNum G Finset.univ ≤ 3 ∧
      J₁.card = 3 ∧ J₂.card = 3 ∧
      (∃ u ∈ J₁, ∃ v ∈ J₂, ¬ G.Adj u v) ∧
      ∃ A' ⊆ J₁, ∃ B' ⊆ J₂,
        2 ≤ A'.card ∧ 2 ≤ B'.card ∧ IsCompletePair G A' B' := by
  let adj : Fin 6 → Fin 6 → Prop := fun u v =>
    ((u.1 < 3 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 < 3)) ∧
    ¬ ((u.1 = 0 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 0))
  let G : SimpleGraph (Fin 6) :=
    { Adj := adj
      symm := ⟨by
        intro u v h
        dsimp only [adj] at h ⊢
        tauto⟩
      loopless := ⟨by
        intro u h
        dsimp only [adj] at h
        omega⟩ }
  let instDec : DecidableRel G.Adj := fun u v => by
    change Decidable (adj u v)
    dsimp only [adj]
    infer_instance
  let J₁ : Finset (Fin 6) := {0, 1, 2}
  let J₂ : Finset (Fin 6) := {3, 4, 5}
  have hfree : InducedFree (cycleGraph 6) G := by
    refine ⟨fun emb => ?_⟩
    -- Along `0 ∼ 1 ∼ 2 ∼ 3 ∼ 4` in `cycleGraph 6`, `G`-adjacency alternates `val < 3`!
    have halt : ∀ (x y : Fin 6), (cycleGraph 6).Adj x y →
        ((emb x).1 < 3 ↔ 3 ≤ (emb y).1) := by
      intro x y hxy
      have hG : adj (emb x) (emb y) := emb.map_adj_iff.mpr hxy
      dsimp only [adj] at hG
      omega
    have h01 : (cycleGraph 6).Adj 0 1 := by simp [cycleGraph]
    have h12 : (cycleGraph 6).Adj 1 2 := by simp [cycleGraph]
    have h23 : (cycleGraph 6).Adj 2 3 := by simp [cycleGraph]
    have h34 : (cycleGraph 6).Adj 3 4 := by simp [cycleGraph]
    have hnot03 : ¬ (cycleGraph 6).Adj 0 3 := by simp [cycleGraph]
    have hnot14 : ¬ (cycleGraph 6).Adj 1 4 := by simp [cycleGraph]
    have hnot_G03 : ¬ adj (emb 0) (emb 3) := fun h => hnot03 (emb.map_adj_iff.mp h)
    have hnot_G14 : ¬ adj (emb 1) (emb 4) := fun h => hnot14 (emb.map_adj_iff.mp h)
    have hp01 := halt 0 1 h01
    have hp12 := halt 1 2 h12
    have hp23 := halt 2 3 h23
    have hp34 := halt 3 4 h34
    -- Thus `(emb 0, emb 3)` and `(emb 1, emb 4)` are BOTH opposite-side non-edges `{0, 3}`,
    -- forcing `{emb 0, emb 3} = {0, 3} = {emb 1, emb 4}` against injectivity of `emb`!
    have hpair03 : ((emb 0).1 = 0 ∧ (emb 3).1 = 3) ∨ ((emb 0).1 = 3 ∧ (emb 3).1 = 0) := by
      dsimp only [adj] at hnot_G03
      by_cases h0 : (emb 0).1 < 3 <;> omega
    have hpair14 : ((emb 1).1 = 0 ∧ (emb 4).1 = 3) ∨ ((emb 1).1 = 3 ∧ (emb 4).1 = 0) := by
      dsimp only [adj] at hnot_G14
      by_cases h1 : (emb 1).1 < 3 <;> omega
    have h0_ne_1 : (emb 0).1 ≠ (emb 1).1 := fun h =>
      (by decide : (0 : Fin 6) ≠ 1) (emb.injective (Fin.ext h))
    have h0_ne_4 : (emb 0).1 ≠ (emb 4).1 := fun h =>
      (by decide : (0 : Fin 6) ≠ 4) (emb.injective (Fin.ext h))
    omega
  have hdisj : Disjoint J₁ J₂ := by decide
  have hJ₁_ind : G.IsIndepSet (J₁ : Set (Fin 6)) := by
    intro u hu v hv _ hG
    have hu3 : u.1 < 3 := by
      rcases (by simpa [J₁] using hu : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;> omega
    have hv3 : v.1 < 3 := by
      rcases (by simpa [J₂, J₁] using hv : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;> omega
    dsimp only [G, adj] at hG
    omega
  have hJ₂_ind : G.IsIndepSet (J₂ : Set (Fin 6)) := by
    intro u hu v hv _ hG
    have hu3 : 3 ≤ u.1 := by
      rcases (by simpa [J₂] using hu : u = 3 ∨ u = 4 ∨ u = 5) with rfl | rfl | rfl <;> omega
    have hv3 : 3 ≤ v.1 := by
      rcases (by simpa [J₂] using hv : v = 3 ∨ v = 4 ∨ v = 5) with rfl | rfl | rfl <;> omega
    dsimp only [G, adj] at hG
    omega
  have hW_ind : subIndepNum G Finset.univ ≤ 3 := by
    obtain ⟨I, _, hI_ind, hI_card⟩ := exists_isIndepSet_card_eq_subIndepNum G Finset.univ
    rw [← hI_card]
    by_contra hgt4
    have hge4 : 4 ≤ I.card := by omega
    -- Split `I` into `I_L = I ∩ J₁` and `I_R = I ∩ J₂`!
    have huniv : J₁ ∪ J₂ = (Finset.univ : Finset (Fin 6)) := by decide
    have hI_part : (I ∩ J₁).card + (I ∩ J₂).card = I.card := by
      rw [← Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
    have hL_le3 : (I ∩ J₁).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide : J₁.card ≤ 3)
    have hR_le3 : (I ∩ J₂).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide : J₂.card ≤ 3)
    -- Both `I ∩ J₁` and `I ∩ J₂` are nonempty, and at least one has size `≥ 2`!
    have hL_pos : 1 ≤ (I ∩ J₁).card := by omega
    have hR_pos : 1 ≤ (I ∩ J₂).card := by omega
    -- Every `u ∈ I ∩ J₁` and `v ∈ I ∩ J₂` are non-adjacent in `G`, forcing `u = 0` and `v = 3`!
    have hforce03 : ∀ u ∈ I ∩ J₁, ∀ v ∈ I ∩ J₂, u = 0 ∧ v = 3 := by
      intro u hu v hv
      obtain ⟨huI, huJ₁⟩ := Finset.mem_inter.mp hu
      obtain ⟨hvI, hvJ₂⟩ := Finset.mem_inter.mp hv
      have hu3 : u.1 < 3 := by
        rcases (by simpa [J₁] using huJ₁ : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;> omega
      have hv3 : 3 ≤ v.1 := by
        rcases (by simpa [J₂] using hvJ₂ : v = 3 ∨ v = 4 ∨ v = 5) with rfl | rfl | rfl <;> omega
      have hne_uv : u ≠ v := fun h => by subst h; omega
      have hnot_uv : ¬ adj u v := hI_ind huI hvI hne_uv
      dsimp only [adj] at hnot_uv
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hL_pos
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hR_pos
    have hL_sub0 : I ∩ J₁ ⊆ {0} := fun u hu =>
      Finset.mem_singleton.mpr (hforce03 u hu v₀ hv₀).1
    have hR_sub3 : I ∩ J₂ ⊆ {3} := fun v hv =>
      Finset.mem_singleton.mpr (hforce03 u₀ hu₀ v hv).2
    have hL_le1 : (I ∩ J₁).card ≤ 1 := (Finset.card_le_card hL_sub0).trans (by decide)
    have hR_le1 : (I ∩ J₂).card ≤ 1 := (Finset.card_le_card hR_sub3).trans (by decide)
    omega
  have hJ₁_card : J₁.card = 3 := by decide
  have hJ₂_card : J₂.card = 3 := by decide
  have hnonedge03 : ∃ u ∈ J₁, ∃ v ∈ J₂, ¬ G.Adj u v := by
    refine ⟨0, by decide, 3, by decide, ?_⟩
    change ¬ adj 0 3
    dsimp only [adj]
    omega
  rcases @completePair_or_twoK2_nonedges_between_rebuilt_indepSets_of_inducedFree_cycleGraph_six
    (Fin 6) _ G instDec hfree Finset.univ J₁ J₂ 3
    (Finset.subset_univ J₁) (Finset.subset_univ J₂) hdisj hJ₁_ind hJ₂_ind hW_ind
    (by omega : 3 / 2 < J₁.card) (by omega : 3 / 2 < J₂.card) with
    ⟨A', hA'J₁, B', hB'J₂, _, _, hA'_sz, hB'_sz, hcomp⟩ |
    ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hu_ne, hv_ne, hnot11, hnot22, _, _, _⟩
  · exact ⟨G, instDec, J₁, J₂, hfree, hdisj, hJ₁_ind, hJ₂_ind, hW_ind,
      hJ₁_card, hJ₂_card, hnonedge03, A', hA'J₁, B', hB'J₂, by omega, by omega, hcomp⟩
  · -- Impossible: `(0, 3)` is the unique cross-non-edge between `J₁` and `J₂`!
    exfalso
    have hu₁3 : u₁.1 < 3 := by
      rcases (by simpa [J₁] using hu₁ : u₁ = 0 ∨ u₁ = 1 ∨ u₁ = 2) with rfl | rfl | rfl <;> omega
    have hu₂3 : u₂.1 < 3 := by
      rcases (by simpa [J₁] using hu₂ : u₂ = 0 ∨ u₂ = 1 ∨ u₂ = 2) with rfl | rfl | rfl <;> omega
    have hv₁3 : 3 ≤ v₁.1 := by
      rcases (by simpa [J₂] using hv₁ : v₁ = 3 ∨ v₁ = 4 ∨ v₁ = 5) with rfl | rfl | rfl <;> omega
    have hv₂3 : 3 ≤ v₂.1 := by
      rcases (by simpa [J₂] using hv₂ : v₂ = 3 ∨ v₂ = 4 ∨ v₂ = 5) with rfl | rfl | rfl <;> omega
    change ¬ adj u₁ v₁ at hnot11
    change ¬ adj u₂ v₂ at hnot22
    dsimp only [adj] at hnot11 hnot22
    exact hu_ne (Fin.ext (by omega))

end TruthMines.ErdosHajnal
