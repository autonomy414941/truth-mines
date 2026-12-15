/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6WideDropThresholdsAndTwoBallExplosion

/-!
# Two-Way Cross-Half Heavy Non-Edge Probe Stars, Non-Adjacent Bridge-Hub Pair `(a / 8 + 1)` Complete-Pair Extraction, and Primal Second-Hub Dichotomy for Single-Forbidden `C_6`

This module resolves both surviving non-closing outputs of
`primal_crossBridge_wideDrop_or_threeQuarterIndepProbe_of_inducedFree_cycleGraph_six` on primal
single-layer `L_2(u₀)` active cross-halves `(U_left_act, U_right_act)`:

1. **Bipartite Cross-Half Non-Edge Density Two-Way Heavy Independent Probe Star**
   (`bipartite_crossHalf_nonedgeDensity_twoWayHeavyStar`):
   * Whenever pairwise-disjoint `k_L`-independent blocks `J_L : Fin T_L → Finset V` inside
     `U_L ⊆ W` and `k_R`-independent blocks `J_R : Fin T_R → Finset V` inside `U_R ⊆ W`
     (`Disjoint U_L U_R`, `1 ≤ T_L, T_R, k_L, k_R, B_den`) satisfy
     `U_JL.card * U_JR.card < B_den * bipNonedges G U_JL U_JR`
     (`U_JL = ⋃ J_L`, `U_JR = ⋃ J_R`), exact integer block-pigeonholing and Markov pruning pin:
     - a **left heavy independent probe** `H_L ⊆ J_L u_star` (`G.IsIndepSet H_L`,
       `k_L < 2 * B_den * H_L.card`) where every `x ∈ H_L` satisfies
       `U_JR.card < 2 * B_den * (U_JR.filter (fun w => ¬ G.Adj x w)).card` and
       `subIndepNum G (U_JR.filter (fun w => ¬ G.Adj x w)) + 1 ≤ subIndepNum G W`, and
     - a **right heavy independent probe** `H_R ⊆ J_R v_star` (`G.IsIndepSet H_R`,
       `k_R < 2 * B_den * H_R.card`) where every `w ∈ H_R` satisfies
       `U_JL.card < 2 * B_den * (U_JL.filter (fun x => ¬ G.Adj x w)).card` and
       `subIndepNum G (U_JL.filter (fun x => ¬ G.Adj x w)) + 1 ≤ subIndepNum G W`.
2. **Non-Adjacent Bridge-Hub Pair `(z_R ≁ w_R)` Common-Fiber Persistence vs. Private
   `(a / 8 + 1) × (a / 8 + 1)` Complete-Pair Extraction**
   (`nonAdj_bridgeHubPair_commonDrop_forces_completePair_of_inducedFree_cycleGraph_six`):
   * For any two distinct non-adjacent vertices `z_R, w_R` (`z_R ≠ w_R`, `¬ G.Adj z_R w_R`) and
     `U_L ⊆ W` (`subIndepNum G W ≤ a`, `1 ≤ a`) whose bridge fibers
     `F_1 := U_L.filter (G.Adj z_R)` and `F_2 := U_L.filter (G.Adj w_R)` both satisfy
     `3 * a < 4 * subIndepNum G F_1` and `3 * a < 4 * subIndepNum G F_2`, decomposing into common
     left neighbors `F_12 := U_L.filter (fun z => G.Adj z_R z ∧ G.Adj w_R z)` and private left
     neighborhoods `P_1 := U_L.filter (fun z => G.Adj z_R z ∧ ¬ G.Adj w_R z)`,
     `P_2 := U_L.filter (fun z => G.Adj w_R z ∧ ¬ G.Adj z_R z)` proves in any
     `InducedFree (cycleGraph 6)` graph `G` that **either**:
     - `a < 8 * subIndepNum G F_12` (the non-adjacent bridge hubs share a `(> a / 8)`-independent
       common left neighborhood `F_12`), **or**
     - `8 * subIndepNum G F_12 ≤ a`, `5 * a < 8 * subIndepNum G P_1`,
       `5 * a < 8 * subIndepNum G P_2`, and total neighborhood-inclusion ordering across
       independent `((5 * a) / 8 + 1)`-subsets of `(P_1, P_2)` extracts an **exact
       `(a / 8 + 1) × (a / 8 + 1)` complete pair `IsCompletePair G A_1 B_2`** between independent
       sets `A_1 ⊆ P_1` and `B_2 ⊆ P_2`!
3. **Primal Second-Bridge-Hub & Cross-Half Non-Edge Star Coupling on `U_right_non(z_R)`**
   (`primal_secondBridgeHub_dichotomy_of_inducedFree_cycleGraph_six`,
   `nonAdj_bridgeHubPair_completePair10_witness`):
   * Given a first bridge hub `z_R ∈ U_right_act` (`3 * a < 4 * subIndepNum G (F_L(z_R))`) on
     `U' ⊆ W` (`32 ≤ W.card`, `32 * (U'.filter (G.Adj z_R)).card < U'.card`), restricts to
     `U_right_non := U_right_act.filter (fun w => w ≠ z_R ∧ ¬ G.Adj z_R w)`
     (`7 * W.card < 64 * U_right_non.card`, `(1 + subIndepNum G Y_left) + subIndepNum G U_right_non ≤ subIndepNum G U'`)
     and couples `D_q = 5000000` bridge pinning, `threeQuarterDrop_2pow28_closes_scaleFree_potential`,
     `sevenEighthsDrop_16384_closes_scaleFree_potential`, Theorem 1 (`B_den = 37`), and Theorem 2;
     certified on a `10`-vertex `InducedFree (cycleGraph 6)` bipartite chain witness (`Fin 10`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Bipartite Cross-Half Non-Edge Density Two-Way Heavy Independent Probe Star -/

section ClassicalCrossHalfStarAndBridgePairSection

open Classical

private theorem bipNonedges_symm
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    bipNonedges G A B = bipNonedges G B A := by
  dsimp only [bipNonedges]
  calc ∑ x ∈ A, (B.filter (fun y => ¬ G.Adj x y)).card
      = ∑ x ∈ A, ∑ y ∈ B, (if ¬ G.Adj x y then 1 else 0) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.card_filter]
    _ = ∑ y ∈ B, ∑ x ∈ A, (if ¬ G.Adj x y then 1 else 0) := Finset.sum_comm
    _ = ∑ y ∈ B, ∑ x ∈ A, (if ¬ G.Adj y x then 1 else 0) := by
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
          simp only [G.adj_comm]
    _ = ∑ y ∈ B, (A.filter (fun x => ¬ G.Adj y x)).card := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.card_filter]

private theorem exists_heavyNondegBlock_and_indepProbe
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U_A U_B : Finset V} {T_A k_A B_den : ℕ} {J_A : Fin T_A → Finset V}
    (_hT_pos : 1 ≤ T_A) (_hk_pos : 1 ≤ k_A) (_hB_pos : 1 ≤ B_den)
    (_hUB_pos : 1 ≤ U_B.card)
    (hUA_W : U_A ⊆ W) (hUB_W : U_B ⊆ W) (hdisj_AB : Disjoint U_A U_B)
    (hJA_disj : ((Finset.univ : Finset (Fin T_A)) : Set (Fin T_A)).PairwiseDisjoint J_A)
    (hJA_props : ∀ u : Fin T_A,
      J_A u ⊆ U_A ∧ G.IsIndepSet ((J_A u) : Set V) ∧ (J_A u).card = k_A)
    (hdense_non :
      (Finset.univ.biUnion J_A).card * U_B.card <
        B_den * bipNonedges G (Finset.univ.biUnion J_A) U_B) :
    ∃ u_star : Fin T_A,
      let H_A := (J_A u_star).filter
        (fun x => U_B.card < 2 * B_den * (U_B.filter (fun y => ¬ G.Adj x y)).card)
      H_A ⊆ J_A u_star ∧
      G.IsIndepSet (H_A : Set V) ∧
      k_A < 2 * B_den * H_A.card ∧
      ∀ x ∈ H_A,
        U_B.card < 2 * B_den * (U_B.filter (fun y => ¬ G.Adj x y)).card ∧
        subIndepNum G (U_B.filter (fun y => ¬ G.Adj x y)) + 1 ≤ subIndepNum G W := by
  have hbiA_card : (Finset.univ.biUnion J_A).card = T_A * k_A := by
    rw [Finset.card_biUnion hJA_disj]
    calc ∑ u : Fin T_A, (J_A u).card
        = ∑ _u : Fin T_A, k_A := Finset.sum_congr rfl (fun u _ => (hJA_props u).2.2)
      _ = T_A * k_A := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_non :
      bipNonedges G (Finset.univ.biUnion J_A) U_B =
        ∑ u : Fin T_A, bipNonedges G (J_A u) U_B := by
    dsimp only [bipNonedges]
    exact Finset.sum_biUnion hJA_disj
  have hex_u : ∃ u_star : Fin T_A, k_A * U_B.card < B_den * bipNonedges G (J_A u_star) U_B := by
    by_contra hno
    push Not at hno
    have hle : B_den * bipNonedges G (Finset.univ.biUnion J_A) U_B ≤ (T_A * k_A) * U_B.card := by
      rw [hsum_non, Finset.mul_sum]
      calc ∑ u : Fin T_A, B_den * bipNonedges G (J_A u) U_B
          ≤ ∑ _u : Fin T_A, k_A * U_B.card := Finset.sum_le_sum (fun u _ => hno u)
        _ = T_A * (k_A * U_B.card) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = (T_A * k_A) * U_B.card := by ring
    rw [← hbiA_card] at hle
    omega
  obtain ⟨u_star, hu_gt⟩ := hex_u
  let J₀ := J_A u_star
  let d : V → ℕ := fun x => (U_B.filter (fun y => ¬ G.Adj x y)).card
  let H_A := J₀.filter (fun x => U_B.card < 2 * B_den * d x)
  have hHA_sub : H_A ⊆ J₀ := Finset.filter_subset _ J₀
  have hHA_ind : G.IsIndepSet (H_A : Set V) := (hJA_props u_star).2.1.mono hHA_sub
  have hpart :
      ∑ x ∈ J₀, 2 * B_den * d x =
        (∑ x ∈ H_A, 2 * B_den * d x) + (∑ x ∈ J₀ \ H_A, 2 * B_den * d x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hHA_sub]
  have hsum_H : ∑ x ∈ H_A, 2 * B_den * d x ≤ (2 * B_den * H_A.card) * U_B.card := by
    calc ∑ x ∈ H_A, 2 * B_den * d x
        ≤ ∑ _x ∈ H_A, 2 * B_den * U_B.card := by
          refine Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left _ ?_)
          exact Finset.card_le_card (Finset.filter_subset _ U_B)
      _ = H_A.card * (2 * B_den * U_B.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * B_den * H_A.card) * U_B.card := by ring
  have hsum_rest : ∑ x ∈ J₀ \ H_A, 2 * B_den * d x ≤ k_A * U_B.card := by
    have hrest_le : (J₀ \ H_A).card ≤ k_A := by
      rw [← (hJA_props u_star).2.2]
      exact Finset.card_le_card Finset.sdiff_subset
    calc ∑ x ∈ J₀ \ H_A, 2 * B_den * d x
        ≤ ∑ _x ∈ J₀ \ H_A, U_B.card := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hnot : ¬ (U_B.card < 2 * B_den * d x) :=
            fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h⟩)
          exact Nat.le_of_not_lt hnot
      _ = (J₀ \ H_A).card * U_B.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k_A * U_B.card := Nat.mul_le_mul_right _ hrest_le
  have h2k_lt : (2 * k_A) * U_B.card < (2 * B_den * H_A.card + k_A) * U_B.card := by
    have hsum_eq : 2 * B_den * bipNonedges G J₀ U_B = ∑ x ∈ J₀, 2 * B_den * d x := by
      dsimp only [bipNonedges, d]
      rw [Finset.mul_sum]
    calc (2 * k_A) * U_B.card
        = 2 * (k_A * U_B.card) := by ring
      _ < 2 * (B_den * bipNonedges G J₀ U_B) :=
          Nat.mul_lt_mul_of_pos_left hu_gt (by decide : 0 < 2)
      _ = 2 * B_den * bipNonedges G J₀ U_B := by ring
      _ = (∑ x ∈ H_A, 2 * B_den * d x) + (∑ x ∈ J₀ \ H_A, 2 * B_den * d x) := by
          rw [hsum_eq, hpart]
      _ ≤ (2 * B_den * H_A.card) * U_B.card + k_A * U_B.card := add_le_add hsum_H hsum_rest
      _ = (2 * B_den * H_A.card + k_A) * U_B.card := by ring
  have hk_lt : k_A < 2 * B_den * H_A.card := by
    have h1 := Nat.lt_of_mul_lt_mul_right h2k_lt
    omega
  refine ⟨u_star, hHA_sub, hHA_ind, hk_lt, fun x hx => ?_⟩
  have hx_gt : U_B.card < 2 * B_den * d x := (Finset.mem_filter.mp hx).2
  have hx_UA : x ∈ U_A := (hJA_props u_star).1 (hHA_sub hx)
  have hanti : IsAnticompletePair G ({x} : Finset V) (U_B.filter (fun y => ¬ G.Adj x y)) := by
    refine ⟨Finset.disjoint_singleton_left.mpr (fun hmem =>
      Finset.disjoint_left.mp hdisj_AB hx_UA (Finset.mem_filter.mp hmem).1), ?_⟩
    intro a ha y hy hadj
    rw [Finset.mem_singleton] at ha
    subst ha
    exact (Finset.mem_filter.mp hy).2 hadj
  have hind : subIndepNum G (U_B.filter (fun y => ¬ G.Adj x y)) + 1 ≤ subIndepNum G W := by
    have h1 := subIndepNum_add_le_of_isAnticompletePair G
      (Finset.singleton_subset_iff.mpr (hUA_W hx_UA))
      ((Finset.filter_subset _ U_B).trans hUB_W) hanti
    have hsing : 1 ≤ subIndepNum G ({x} : Finset V) :=
      one_le_subIndepNum (Finset.singleton_nonempty x)
    omega
  exact ⟨hx_gt, hind⟩

/-- **Bipartite Cross-Half Non-Edge Density Two-Way Heavy Independent Probe Star**:
Given pairwise-disjoint `k_L`-independent sets `J_L : Fin T_L → Finset V` inside `U_L ⊆ W` and
pairwise-disjoint `k_R`-independent sets `J_R : Fin T_R → Finset V` inside `U_R ⊆ W`
(`Disjoint U_L U_R`, `1 ≤ T_L, T_R, k_L, k_R, B_den`) such that
`(Finset.univ.biUnion J_L).card * (Finset.univ.biUnion J_R).card < B_den * bipNonedges G (Finset.univ.biUnion J_L) (Finset.univ.biUnion J_R)`,
two-way block pigeonholing and Markov pruning simultaneously pin:
1. A left heavy independent probe `H_L ⊆ J_L u_star` (`G.IsIndepSet H_L`,
   `k_L < 2 * B_den * H_L.card`) where every `x ∈ H_L` has
   `U_JR.card < 2 * B_den * (U_JR.filter (fun w => ¬ G.Adj x w)).card` and
   `subIndepNum G (U_JR.filter (fun w => ¬ G.Adj x w)) + 1 ≤ subIndepNum G W`, and
2. A right heavy independent probe `H_R ⊆ J_R v_star` (`G.IsIndepSet H_R`,
   `k_R < 2 * B_den * H_R.card`) where every `w ∈ H_R` has
   `U_JL.card < 2 * B_den * (U_JL.filter (fun x => ¬ G.Adj x w)).card` and
   `subIndepNum G (U_JL.filter (fun x => ¬ G.Adj x w)) + 1 ≤ subIndepNum G W`. -/
theorem bipartite_crossHalf_nonedgeDensity_twoWayHeavyStar
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U_L U_R : Finset V} {T_L T_R k_L k_R B_den : ℕ}
    {J_L : Fin T_L → Finset V} {J_R : Fin T_R → Finset V}
    (hTL_pos : 1 ≤ T_L) (hTR_pos : 1 ≤ T_R)
    (hkL_pos : 1 ≤ k_L) (hkR_pos : 1 ≤ k_R)
    (hB_pos : 1 ≤ B_den)
    (hUL_W : U_L ⊆ W) (hUR_W : U_R ⊆ W) (hdisj_LR : Disjoint U_L U_R)
    (hJL_disj : ((Finset.univ : Finset (Fin T_L)) : Set (Fin T_L)).PairwiseDisjoint J_L)
    (hJR_disj : ((Finset.univ : Finset (Fin T_R)) : Set (Fin T_R)).PairwiseDisjoint J_R)
    (hJL_props : ∀ u : Fin T_L,
      J_L u ⊆ U_L ∧ G.IsIndepSet ((J_L u) : Set V) ∧ (J_L u).card = k_L)
    (hJR_props : ∀ v : Fin T_R,
      J_R v ⊆ U_R ∧ G.IsIndepSet ((J_R v) : Set V) ∧ (J_R v).card = k_R)
    (hdense_non :
      (Finset.univ.biUnion J_L).card * (Finset.univ.biUnion J_R).card <
        B_den * bipNonedges G (Finset.univ.biUnion J_L) (Finset.univ.biUnion J_R)) :
    let U_JL := Finset.univ.biUnion J_L
    let U_JR := Finset.univ.biUnion J_R
    (∃ u_star : Fin T_L,
      let H_L := (J_L u_star).filter
        (fun x => U_JR.card < 2 * B_den * (U_JR.filter (fun w => ¬ G.Adj x w)).card)
      H_L ⊆ J_L u_star ∧
      G.IsIndepSet (H_L : Set V) ∧
      k_L < 2 * B_den * H_L.card ∧
      ∀ x ∈ H_L,
        U_JR.card < 2 * B_den * (U_JR.filter (fun w => ¬ G.Adj x w)).card ∧
        subIndepNum G (U_JR.filter (fun w => ¬ G.Adj x w)) + 1 ≤ subIndepNum G W) ∧
    (∃ v_star : Fin T_R,
      let H_R := (J_R v_star).filter
        (fun w => U_JL.card < 2 * B_den * (U_JL.filter (fun x => ¬ G.Adj x w)).card)
      H_R ⊆ J_R v_star ∧
      G.IsIndepSet (H_R : Set V) ∧
      k_R < 2 * B_den * H_R.card ∧
      ∀ w ∈ H_R,
        U_JL.card < 2 * B_den * (U_JL.filter (fun x => ¬ G.Adj x w)).card ∧
        subIndepNum G (U_JL.filter (fun x => ¬ G.Adj x w)) + 1 ≤ subIndepNum G W) := by
  let U_JL := Finset.univ.biUnion J_L
  let U_JR := Finset.univ.biUnion J_R
  have hUJL_UL : U_JL ⊆ U_L := Finset.biUnion_subset.mpr (fun u _ => (hJL_props u).1)
  have hUJR_UR : U_JR ⊆ U_R := Finset.biUnion_subset.mpr (fun v _ => (hJR_props v).1)
  have hUJL_pos : 1 ≤ U_JL.card := by
    let u₀ : Fin T_L := ⟨0, by omega⟩
    have hsub : J_L u₀ ⊆ U_JL := Finset.subset_biUnion_of_mem J_L (Finset.mem_univ u₀)
    have hle := Finset.card_le_card hsub
    rw [(hJL_props u₀).2.2] at hle
    exact hkL_pos.trans hle
  have hUJR_pos : 1 ≤ U_JR.card := by
    let v₀ : Fin T_R := ⟨0, by omega⟩
    have hsub : J_R v₀ ⊆ U_JR := Finset.subset_biUnion_of_mem J_R (Finset.mem_univ v₀)
    have hle := Finset.card_le_card hsub
    rw [(hJR_props v₀).2.2] at hle
    exact hkR_pos.trans hle
  have hleft := exists_heavyNondegBlock_and_indepProbe G hTL_pos hkL_pos hB_pos hUJR_pos
    hUL_W (hUJR_UR.trans hUR_W) (hdisj_LR.mono_right hUJR_UR) hJL_disj hJL_props hdense_non
  have hdense_symm :
      U_JR.card * U_JL.card < B_den * bipNonedges G U_JR U_JL := by
    rw [mul_comm U_JR.card U_JL.card, ← bipNonedges_symm]
    exact hdense_non
  obtain ⟨v_star, hHR_sub, hHR_ind, hkR_lt, hHR_all⟩ :=
    exists_heavyNondegBlock_and_indepProbe G hTR_pos hkR_pos hB_pos hUJL_pos
      hUR_W (hUJL_UL.trans hUL_W) (hdisj_LR.symm.mono_right hUJL_UL)
      hJR_disj hJR_props hdense_symm
  refine ⟨hleft, v_star, ?_⟩
  have hfilt_eq :
      (∀ w : V, U_JL.filter (fun x => ¬ G.Adj x w) = U_JL.filter (fun x => ¬ G.Adj w x)) := by
    intro w
    ext x
    simp only [Finset.mem_filter, G.adj_comm]
  have hHR_eq :
      (J_R v_star).filter
        (fun w => U_JL.card < 2 * B_den * (U_JL.filter (fun x => ¬ G.Adj x w)).card) =
      (J_R v_star).filter
        (fun w => U_JL.card < 2 * B_den * (U_JL.filter (fun x => ¬ G.Adj w x)).card) := by
    ext w
    simp only [Finset.mem_filter, hfilt_eq w]
  rw [hHR_eq]
  refine ⟨hHR_sub, hHR_ind, hkR_lt, fun w hw => ?_⟩
  rw [hfilt_eq w]
  exact hHR_all w hw

/-! ## Part 2: Non-Adjacent Bridge-Hub Pair `(z_R ≁ w_R)` `(a / 8 + 1)` Complete-Pair Extraction -/

private theorem subIndepNum_union_le_add
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    subIndepNum G (A ∪ B) ≤ subIndepNum G A + subIndepNum G B := by
  obtain ⟨I, hI_sub, hI_ind, hI_card⟩ := exists_isIndepSet_card_eq_subIndepNum G (A ∪ B)
  rw [← hI_card]
  have hcov : I ⊆ (I ∩ A) ∪ (I ∩ B) := by
    intro x hx
    rcases Finset.mem_union.mp (hI_sub hx) with hxA | hxB
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxB⟩)
  have hleA : (I ∩ A).card ≤ subIndepNum G A :=
    card_le_subIndepNum_of_subset Finset.inter_subset_right (hI_ind.mono Finset.inter_subset_left)
  have hleB : (I ∩ B).card ≤ subIndepNum G B :=
    card_le_subIndepNum_of_subset Finset.inter_subset_right (hI_ind.mono Finset.inter_subset_left)
  exact ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans (add_le_add hleA hleB)

/-- **Non-Adjacent Bridge-Hub Pair `(z_R ≁ w_R)` Common-Fiber Persistence vs. Private
`(a / 8 + 1) × (a / 8 + 1)` Complete-Pair Extraction**:
Let `z_R, w_R : V` satisfy `¬ G.Adj z_R w_R` and `U_L ⊆ W` (`1 ≤ a`, `subIndepNum G W ≤ a`) in an
`InducedFree (cycleGraph 6)` graph `G`. Suppose both bridge fibers
`F_1 := U_L.filter (fun z => G.Adj z_R z)` and `F_2 := U_L.filter (fun z => G.Adj w_R z)` satisfy
`3 * a < 4 * subIndepNum G F_1` and `3 * a < 4 * subIndepNum G F_2`. Setting
`F_12 := U_L.filter (fun z => G.Adj z_R z ∧ G.Adj w_R z)`,
`P_1 := U_L.filter (fun z => G.Adj z_R z ∧ ¬ G.Adj w_R z)`, and
`P_2 := U_L.filter (fun z => G.Adj w_R z ∧ ¬ G.Adj z_R z)`, **either**:
1. **`(> a / 8)`-Independent Shared Bridge Fiber**: `a < 8 * subIndepNum G F_12`, **or**
2. **Private `(a / 8 + 1) × (a / 8 + 1)` Complete Pair Inside `U_L`**:
   `8 * subIndepNum G F_12 ≤ a`, `5 * a < 8 * subIndepNum G P_1`, `5 * a < 8 * subIndepNum G P_2`,
   and there exist independent sets `A_1 ⊆ P_1`, `B_2 ⊆ P_2` satisfying
   `a / 8 + 1 ≤ A_1.card`, `a / 8 + 1 ≤ B_2.card`, and **`IsCompletePair G A_1 B_2`**. -/
theorem nonAdj_bridgeHubPair_commonDrop_forces_completePair_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U_L : Finset V} {z_R w_R : V} {a : ℕ}
    (ha_pos : 1 ≤ a)
    (hW_ind : subIndepNum G W ≤ a)
    (hUL_W : U_L ⊆ W)
    (hnon_zw : ¬ G.Adj z_R w_R)
    (hF1_ind : 3 * a < 4 * subIndepNum G (U_L.filter (fun z => G.Adj z_R z)))
    (hF2_ind : 3 * a < 4 * subIndepNum G (U_L.filter (fun z => G.Adj w_R z))) :
    let F_12 := U_L.filter (fun z => G.Adj z_R z ∧ G.Adj w_R z)
    let P_1 := U_L.filter (fun z => G.Adj z_R z ∧ ¬ G.Adj w_R z)
    let P_2 := U_L.filter (fun z => G.Adj w_R z ∧ ¬ G.Adj z_R z)
    (a < 8 * subIndepNum G F_12) ∨
    (8 * subIndepNum G F_12 ≤ a ∧
      5 * a < 8 * subIndepNum G P_1 ∧
      5 * a < 8 * subIndepNum G P_2 ∧
      ∃ A_1 ⊆ P_1, ∃ B_2 ⊆ P_2,
        G.IsIndepSet (A_1 : Set V) ∧
        G.IsIndepSet (B_2 : Set V) ∧
        a / 8 + 1 ≤ A_1.card ∧
        a / 8 + 1 ≤ B_2.card ∧
        IsCompletePair G A_1 B_2) := by
  let F_1 := U_L.filter (fun z => G.Adj z_R z)
  let F_2 := U_L.filter (fun z => G.Adj w_R z)
  let F_12 := U_L.filter (fun z => G.Adj z_R z ∧ G.Adj w_R z)
  let P_1 := U_L.filter (fun z => G.Adj z_R z ∧ ¬ G.Adj w_R z)
  let P_2 := U_L.filter (fun z => G.Adj w_R z ∧ ¬ G.Adj z_R z)
  by_cases hcommon : a < 8 * subIndepNum G F_12
  · exact Or.inl hcommon
  · right
    have hcommon_le : 8 * subIndepNum G F_12 ≤ a := Nat.le_of_not_lt hcommon
    have hF1_eq : F_1 = F_12 ∪ P_1 := by
      ext z
      simp only [F_1, F_12, P_1, Finset.mem_union, Finset.mem_filter]
      tauto
    have hF2_eq : F_2 = F_12 ∪ P_2 := by
      ext z
      simp only [F_2, F_12, P_2, Finset.mem_union, Finset.mem_filter]
      tauto
    have hsub1 : subIndepNum G F_1 ≤ subIndepNum G F_12 + subIndepNum G P_1 := by
      rw [hF1_eq]; exact subIndepNum_union_le_add G F_12 P_1
    have hsub2 : subIndepNum G F_2 ≤ subIndepNum G F_12 + subIndepNum G P_2 := by
      rw [hF2_eq]; exact subIndepNum_union_le_add G F_12 P_2
    have h5_P1 : 5 * a < 8 * subIndepNum G P_1 := by
      change 3 * a < 4 * subIndepNum G F_1 at hF1_ind
      omega
    have h5_P2 : 5 * a < 8 * subIndepNum G P_2 := by
      change 3 * a < 4 * subIndepNum G F_2 at hF2_ind
      omega
    let m := (5 * a) / 8 + 1
    have hm_le_P1 : m ≤ subIndepNum G P_1 := by dsimp only [m]; omega
    have hm_le_P2 : m ≤ subIndepNum G P_2 := by dsimp only [m]; omega
    obtain ⟨I₁_full, hI₁_P1, hI₁_ind_full, hI₁_card_full⟩ :=
      exists_isIndepSet_card_eq_subIndepNum G P_1
    obtain ⟨I₁, hI₁_sub, hI₁_card⟩ :=
      Finset.exists_subset_card_eq (hI₁_card_full ▸ hm_le_P1)
    have hI₁_P1' : I₁ ⊆ P_1 := hI₁_sub.trans hI₁_P1
    have hI₁_ind : G.IsIndepSet (I₁ : Set V) := hI₁_ind_full.mono hI₁_sub
    obtain ⟨I₂_full, hI₂_P2, hI₂_ind_full, hI₂_card_full⟩ :=
      exists_isIndepSet_card_eq_subIndepNum G P_2
    obtain ⟨I₂, hI₂_sub, hI₂_card⟩ :=
      Finset.exists_subset_card_eq (hI₂_card_full ▸ hm_le_P2)
    have hI₂_P2' : I₂ ⊆ P_2 := hI₂_sub.trans hI₂_P2
    have hI₂_ind : G.IsIndepSet (I₂ : Set V) := hI₂_ind_full.mono hI₂_sub
    have hdisj_P12 : Disjoint P_1 P_2 := by
      refine Finset.disjoint_left.mpr (fun z hz1 hz2 => ?_)
      exact (Finset.mem_filter.mp hz1).2.2 (Finset.mem_filter.mp hz2).2.1
    have hdisj_I12 : Disjoint I₁ I₂ := hdisj_P12.mono hI₁_P1' hI₂_P2'
    -- Total neighborhood-inclusion ordering on `(I₁, I₂)` via `InducedFree (cycleGraph 6)`!
    let N₂ : V → Finset V := fun x => I₂.filter (fun y => G.Adj x y)
    have hchain : ∀ x₁ ∈ I₁, ∀ x₂ ∈ I₁, N₂ x₁ ⊆ N₂ x₂ ∨ N₂ x₂ ⊆ N₂ x₁ := by
      intro x₁ hx₁ x₂ hx₂
      by_contra hnot
      push Not at hnot
      obtain ⟨hnot12, hnot21⟩ := hnot
      rw [Finset.not_subset] at hnot12 hnot21
      obtain ⟨y₁, hy₁_in, hy₁_out⟩ := hnot12
      obtain ⟨y₂, hy₂_in, hy₂_out⟩ := hnot21
      obtain ⟨hy₁_I₂, hx₁y₁⟩ := Finset.mem_filter.mp hy₁_in
      have hnx₂y₁ : ¬ G.Adj x₂ y₁ :=
        fun h => hy₁_out (Finset.mem_filter.mpr ⟨hy₁_I₂, h⟩)
      obtain ⟨hy₂_I₂, hx₂y₂⟩ := Finset.mem_filter.mp hy₂_in
      have hnx₁y₂ : ¬ G.Adj x₁ y₂ :=
        fun h => hy₂_out (Finset.mem_filter.mpr ⟨hy₂_I₂, h⟩)
      have hx₁_ne_x₂ : x₁ ≠ x₂ := fun h => by subst h; exact hnx₂y₁ hx₁y₁
      have hy₁_ne_y₂ : y₁ ≠ y₂ := fun h => by subst h; exact hnx₁y₂ hx₁y₁
      have hnx₁x₂ : ¬ G.Adj x₁ x₂ := hI₁_ind hx₁ hx₂ hx₁_ne_x₂
      have hny₁y₂ : ¬ G.Adj y₁ y₂ := hI₂_ind hy₁_I₂ hy₂_I₂ hy₁_ne_y₂
      obtain ⟨_, hzx₁, hnw_x₁⟩ := Finset.mem_filter.mp (hI₁_P1' hx₁)
      obtain ⟨_, hzx₂, hnw_x₂⟩ := Finset.mem_filter.mp (hI₁_P1' hx₂)
      obtain ⟨_, hwy₁, hnz_y₁⟩ := Finset.mem_filter.mp (hI₂_P2' hy₁_I₂)
      obtain ⟨_, hwy₂, hnz_y₂⟩ := Finset.mem_filter.mp (hI₂_P2' hy₂_I₂)
      let v : Fin 6 → V
        | ⟨0, _⟩ => z_R
        | ⟨1, _⟩ => x₁
        | ⟨2, _⟩ => y₁
        | ⟨3, _⟩ => w_R
        | ⟨4, _⟩ => y₂
        | ⟨5, _⟩ => x₂
      refine no_adjIff_hom_of_inducedFree_cycleGraph_six hfree v (fun i j => ?_)
      fin_cases i <;> fin_cases j
      all_goals
        dsimp only [v]
        first
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
        | exact iff_of_true hzx₁ (by decide)
        | exact iff_of_true hzx₁.symm (by decide)
        | exact iff_of_true hx₁y₁ (by decide)
        | exact iff_of_true hx₁y₁.symm (by decide)
        | exact iff_of_true hwy₁ (by decide)
        | exact iff_of_true hwy₁.symm (by decide)
        | exact iff_of_true hwy₂ (by decide)
        | exact iff_of_true hwy₂.symm (by decide)
        | exact iff_of_true hx₂y₂ (by decide)
        | exact iff_of_true hx₂y₂.symm (by decide)
        | exact iff_of_true hzx₂ (by decide)
        | exact iff_of_true hzx₂.symm (by decide)
        | exact iff_of_false hnz_y₁ (by decide)
        | exact iff_of_false (fun h => hnz_y₁ h.symm) (by decide)
        | exact iff_of_false hnon_zw (by decide)
        | exact iff_of_false (fun h => hnon_zw h.symm) (by decide)
        | exact iff_of_false hnz_y₂ (by decide)
        | exact iff_of_false (fun h => hnz_y₂ h.symm) (by decide)
        | exact iff_of_false hnw_x₁ (by decide)
        | exact iff_of_false (fun h => hnw_x₁ h.symm) (by decide)
        | exact iff_of_false hnx₁y₂ (by decide)
        | exact iff_of_false (fun h => hnx₁y₂ h.symm) (by decide)
        | exact iff_of_false hnx₁x₂ (by decide)
        | exact iff_of_false (fun h => hnx₁x₂ h.symm) (by decide)
        | exact iff_of_false hny₁y₂ (by decide)
        | exact iff_of_false (fun h => hny₁y₂ h.symm) (by decide)
        | exact iff_of_false hnx₂y₁ (by decide)
        | exact iff_of_false (fun h => hnx₂y₁ h.symm) (by decide)
        | exact iff_of_false hnw_x₂ (by decide)
        | exact iff_of_false (fun h => hnw_x₂ h.symm) (by decide)
    -- Extract `A_1 := {x ∈ I₁ | a / 8 + 1 ≤ (N₂ x).card}` and bound `(I₁ \ A_1).card` via max degree!
    let t := a / 8 + 1
    let A_1 := I₁.filter (fun x => t ≤ (N₂ x).card)
    have hA1_I1 : A_1 ⊆ I₁ := Finset.filter_subset _ I₁
    have hpart_A1 : (I₁ \ A_1).card + A_1.card = m := by
      rw [Finset.card_sdiff_add_card_eq_card hA1_I1, hI₁_card]
    have hlow_bound : (I₁ \ A_1).card + m ≤ a + (a / 8) := by
      by_cases hlow_ne : (I₁ \ A_1).Nonempty
      · obtain ⟨x_max, hx_max_mem, hx_max_ge⟩ :=
          Finset.exists_max_image (I₁ \ A_1) (fun x => (N₂ x).card) hlow_ne
        have hxmax_I1 : x_max ∈ I₁ := (Finset.mem_sdiff.mp hx_max_mem).1
        have hxmax_lt : (N₂ x_max).card < t := by
          by_contra hge
          exact (Finset.mem_sdiff.mp hx_max_mem).2
            (Finset.mem_filter.mpr ⟨hxmax_I1, Nat.le_of_not_lt hge⟩)
        have hxmax_le : (N₂ x_max).card ≤ a / 8 := by dsimp only [t] at hxmax_lt; omega
        have hall_sub : ∀ x ∈ I₁ \ A_1, N₂ x ⊆ N₂ x_max := by
          intro x hx
          have hx_I1 : x ∈ I₁ := (Finset.mem_sdiff.mp hx).1
          rcases hchain x hx_I1 x_max hxmax_I1 with hsub | hsup
          · exact hsub
          · exact (Finset.eq_of_subset_of_card_le hsup (hx_max_ge x hx)).symm.subset
        let J₂_rest := I₂ \ N₂ x_max
        have hNx_sub : N₂ x_max ⊆ I₂ := Finset.filter_subset _ I₂
        have hrest_card : J₂_rest.card + (N₂ x_max).card = m := by
          rw [Finset.card_sdiff_add_card_eq_card hNx_sub, hI₂_card]
        have hanti_low : IsAnticompletePair G (I₁ \ A_1) J₂_rest := by
          refine ⟨hdisj_I12.mono Finset.sdiff_subset Finset.sdiff_subset,
            fun x hx y hy hadj => ?_⟩
          obtain ⟨hy_I₂, hy_not⟩ := Finset.mem_sdiff.mp hy
          exact hy_not (hall_sub x hx (Finset.mem_filter.mpr ⟨hy_I₂, hadj⟩))
        have hind_sum :
            subIndepNum G (I₁ \ A_1) + subIndepNum G J₂_rest ≤ a := by
          refine (subIndepNum_add_le_of_isAnticompletePair G
            (Finset.sdiff_subset.trans (hI₁_P1'.trans ((Finset.filter_subset _ U_L).trans hUL_W)))
            (Finset.sdiff_subset.trans (hI₂_P2'.trans ((Finset.filter_subset _ U_L).trans hUL_W)))
            hanti_low).trans hW_ind
        have hind_low : (I₁ \ A_1).card ≤ subIndepNum G (I₁ \ A_1) :=
          card_le_subIndepNum_of_subset (Finset.Subset.refl _)
            (hI₁_ind.mono Finset.sdiff_subset)
        have hind_rest : J₂_rest.card ≤ subIndepNum G J₂_rest :=
          card_le_subIndepNum_of_subset (Finset.Subset.refl _)
            (hI₂_ind.mono Finset.sdiff_subset)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hlow_ne, Finset.card_empty]
        dsimp only [m]
        have hm_le_a : (5 * a) / 8 + 1 ≤ a :=
          Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul (by omega))
        omega
    have hA1_ge_t : t ≤ A_1.card := by
      dsimp only [t, m] at hpart_A1 hlow_bound ⊢
      have hmod5 := Nat.div_add_mod (5 * a) 8
      have hmod1 := Nat.div_add_mod a 8
      have hr5 := Nat.mod_lt (5 * a) (by decide : 0 < 8)
      have hr1 := Nat.mod_lt a (by decide : 0 < 8)
      omega
    have hA1_ne : A_1.Nonempty := Finset.card_pos.mp (by dsimp only [t] at hA1_ge_t; omega)
    obtain ⟨x_min, hx_min_mem, hx_min_le⟩ :=
      Finset.exists_min_image A_1 (fun x => (N₂ x).card) hA1_ne
    let B_2 := N₂ x_min
    have hB2_ge_t : t ≤ B_2.card := (Finset.mem_filter.mp hx_min_mem).2
    have hB2_I2 : B_2 ⊆ I₂ := Finset.filter_subset _ I₂
    have hxmin_I1 : x_min ∈ I₁ := hA1_I1 hx_min_mem
    have hcomp : IsCompletePair G A_1 B_2 := by
      refine ⟨hdisj_I12.mono hA1_I1 hB2_I2, fun x hx y hy => ?_⟩
      have hx_I1 : x ∈ I₁ := hA1_I1 hx
      have hB2_sub : B_2 ⊆ N₂ x := by
        rcases hchain x_min hxmin_I1 x hx_I1 with hsub | hsup
        · exact hsub
        · exact (Finset.eq_of_subset_of_card_le hsup (hx_min_le x hx)).symm.subset
      exact (Finset.mem_filter.mp (hB2_sub hy)).2
    exact ⟨hcommon_le, h5_P1, h5_P2, A_1, hA1_I1.trans hI₁_P1', B_2, hB2_I2.trans hI₂_P2',
      hI₁_ind.mono hA1_I1, hI₂_ind.mono hB2_I2, hA1_ge_t, hB2_ge_t, hcomp⟩

/-! ## Part 3: Primal Second-Bridge-Hub & Cross-Half Non-Edge Star Coupling on `U_right_non(z_R)` -/

/-- **Primal Second-Bridge-Hub & Cross-Half Non-Edge Star Dichotomy on `U_right_non(z_R)`**:
Suppose `z_R ∈ U_right_act` is a first primal bridge hub (`3 * a < 4 * subIndepNum G (U_left_act.filter (G.Adj z_R))`)
across disjoint active cross-halves `U_left_act, U_right_act ⊆ U' ⊆ W` (`32 ≤ W.card`, `1 ≤ a`,
`subIndepNum G W = a`, `5 * W.card < 32 * U_left_act.card`, `9 * W.card < 64 * U_right_act.card`,
`32 * (U'.filter (G.Adj z_R)).card < U'.card`, `0 < c`,
`(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`) in an `InducedFree (cycleGraph 6)` graph `G`.
Setting `U_right_non := U_right_act.filter (fun w => w ≠ z_R ∧ ¬ G.Adj z_R w)`:
* `5 * W.card < 64 * U_right_non.card` (and for every `Y_left ⊆ U'` with
  `IsAnticompletePair G Y_left U_right_act`,
  `1 + subIndepNum G Y_left + subIndepNum G U_right_non ≤ subIndepNum G U'`), and
* **either**:
  1. **Immediate Scale-Free Potential Closure**:
     `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`,
  2. **Non-Adjacent Dual-Bridge Pair `(z_R ≁ w_R)` With `(> a / 8)` Shared Fiber or Private
     `(a / 8 + 1) × (a / 8 + 1)` Complete Pair**:
     `∃ w_R ∈ U_right_non`, setting `F_2 := U_left_act.filter (G.Adj w_R)`,
     `F_12 := U_left_act.filter (fun z => G.Adj z_R z ∧ G.Adj w_R z)`,
     `P_1 := U_left_act.filter (fun z => G.Adj z_R z ∧ ¬ G.Adj w_R z)`, and
     `P_2 := U_left_act.filter (fun z => G.Adj w_R z ∧ ¬ G.Adj z_R z)`:
     `W.card < 2 ^ 28 * F_2.card`, `3 * a < 4 * subIndepNum G F_2`,
     `1 + subCliqueNum G F_2 ≤ subCliqueNum G W`, and
     `(a < 8 * subIndepNum G F_12 ∨ (8 * subIndepNum G F_12 ≤ a ∧ ∃ A_1 ⊆ P_1, ∃ B_2 ⊆ P_2, G.IsIndepSet (A_1 : Set V) ∧ G.IsIndepSet (B_2 : Set V) ∧ a / 8 + 1 ≤ A_1.card ∧ a / 8 + 1 ≤ B_2.card ∧ IsCompletePair G A_1 B_2))`, **or**
  3. **Two-Way Heavy Independent Cross-Half Non-Edge Probe Star `(H_L, H_Rn)`**:
     `∃ H_L ⊆ U_left_act, ∃ H_Rn ⊆ U_right_non`,
     `G.IsIndepSet (H_L : Set V) ∧ G.IsIndepSet (H_Rn : Set V)` with
     `(15 * a) / 16 + 1 < 74 * H_L.card` and `(15 * a) / 16 + 1 < 74 * H_Rn.card`, where every
     `x ∈ H_L` satisfies `W.card < 1263 * (U_right_non.filter (fun w => ¬ G.Adj x w)).card` and
     `7 * a < 8 * subIndepNum G (U_right_non.filter (fun w => ¬ G.Adj x w))`, and every `w ∈ H_Rn`
     satisfies `W.card < 632 * (U_left_act.filter (fun x => ¬ G.Adj x w)).card` and
     `7 * a < 8 * subIndepNum G (U_left_act.filter (fun x => ¬ G.Adj x w))`. -/
theorem primal_secondBridgeHub_dichotomy_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U' U_left_act U_right_act : Finset V} {z_R : V} {a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_32 : 32 ≤ W.card)
    (ha_pos : 1 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hU'_W : U' ⊆ W)
    (hUl_U' : U_left_act ⊆ U')
    (hUr_U' : U_right_act ⊆ U')
    (hdisj_LR : Disjoint U_left_act U_right_act)
    (h5_32 : 5 * W.card < 32 * U_left_act.card)
    (h9_64 : 9 * W.card < 64 * U_right_act.card)
    (hzR_mem : z_R ∈ U_right_act)
    (hzR_deg : 32 * (U'.filter (fun w => G.Adj z_R w)).card < U'.card)
    (hF1_ind : 3 * a < 4 * subIndepNum G (U_left_act.filter (fun z => G.Adj z_R z))) :
    let U_right_non := U_right_act.filter (fun w => w ≠ z_R ∧ ¬ G.Adj z_R w)
    5 * W.card < 64 * U_right_non.card ∧
    (∀ Y_left ⊆ U', IsAnticompletePair G Y_left U_right_act →
      1 + subIndepNum G Y_left + subIndepNum G U_right_non ≤ subIndepNum G U') ∧
    ((∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
     (∃ w_R ∈ U_right_non,
        let F_2 := U_left_act.filter (fun z => G.Adj w_R z)
        let F_12 := U_left_act.filter (fun z => G.Adj z_R z ∧ G.Adj w_R z)
        let P_1 := U_left_act.filter (fun z => G.Adj z_R z ∧ ¬ G.Adj w_R z)
        let P_2 := U_left_act.filter (fun z => G.Adj w_R z ∧ ¬ G.Adj z_R z)
        W.card < 2 ^ 28 * F_2.card ∧
        3 * a < 4 * subIndepNum G F_2 ∧
        1 + subCliqueNum G F_2 ≤ subCliqueNum G W ∧
        (a < 8 * subIndepNum G F_12 ∨
          (8 * subIndepNum G F_12 ≤ a ∧
            ∃ A_1 ⊆ P_1, ∃ B_2 ⊆ P_2,
              G.IsIndepSet (A_1 : Set V) ∧
              G.IsIndepSet (B_2 : Set V) ∧
              a / 8 + 1 ≤ A_1.card ∧
              a / 8 + 1 ≤ B_2.card ∧
              IsCompletePair G A_1 B_2))) ∨
     (∃ H_L ⊆ U_left_act, ∃ H_Rn ⊆ U_right_non,
        G.IsIndepSet (H_L : Set V) ∧
        G.IsIndepSet (H_Rn : Set V) ∧
        (15 * a) / 16 + 1 < 74 * H_L.card ∧
        (15 * a) / 16 + 1 < 74 * H_Rn.card ∧
        (∀ x ∈ H_L,
          W.card < 1263 * (U_right_non.filter (fun w => ¬ G.Adj x w)).card ∧
          7 * a < 8 * subIndepNum G (U_right_non.filter (fun w => ¬ G.Adj x w))) ∧
        (∀ w ∈ H_Rn,
          W.card < 632 * (U_left_act.filter (fun x => ¬ G.Adj x w)).card ∧
          7 * a < 8 * subIndepNum G (U_left_act.filter (fun x => ¬ G.Adj x w))))) := by
  let U_right_non := U_right_act.filter (fun w => w ≠ z_R ∧ ¬ G.Adj z_R w)
  have hUl_W : U_left_act ⊆ W := hUl_U'.trans hU'_W
  have hUr_W : U_right_act ⊆ W := hUr_U'.trans hU'_W
  have hUrn_W : U_right_non ⊆ W := (Finset.filter_subset _ U_right_act).trans hUr_W
  have hU'_le_W : U'.card ≤ W.card := Finset.card_le_card hU'_W
  let B_zR := insert z_R (U'.filter (fun w => G.Adj z_R w))
  have hBzR_le : B_zR.card ≤ 1 + (U'.filter (fun w => G.Adj z_R w)).card := by
    have h1 := Finset.card_insert_le z_R (U'.filter (fun w => G.Adj z_R w))
    dsimp only [B_zR]; omega
  have h16_BzR : 16 * B_zR.card ≤ W.card := by omega
  have hUr_cov : U_right_act ⊆ U_right_non ∪ B_zR := by
    intro w hw
    by_cases hwz : w = z_R
    · subst hwz
      exact Finset.mem_union_right _ (Finset.mem_insert_self w _)
    · by_cases hadj : G.Adj z_R w
      · exact Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hUr_U' hw, hadj⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwz, hadj⟩)
  have hUr_le_sum : U_right_act.card ≤ U_right_non.card + B_zR.card :=
    (Finset.card_le_card hUr_cov).trans (Finset.card_union_le _ _)
  have h5_64_Urn : 5 * W.card < 64 * U_right_non.card := by omega
  have hY_drop : ∀ Y_left ⊆ U', IsAnticompletePair G Y_left U_right_act →
      1 + subIndepNum G Y_left + subIndepNum G U_right_non ≤ subIndepNum G U' := by
    intro Y_left hY_U' hanti_YU
    have hanti_zY : IsAnticompletePair G ({z_R} : Finset V) Y_left := by
      refine ⟨Finset.disjoint_singleton_left.mpr (fun hzY =>
        Finset.disjoint_left.mp hanti_YU.1 hzY hzR_mem), ?_⟩
      intro x hx y hy hadj
      have hxz : x = z_R := Finset.mem_singleton.mp hx
      rw [hxz] at hadj
      exact hanti_YU.2 y hy z_R hzR_mem hadj.symm
    have h1Y_le : 1 + subIndepNum G Y_left ≤ subIndepNum G (insert z_R Y_left) := by
      have h1 := subIndepNum_add_le_of_isAnticompletePair G
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self z_R Y_left))
        (Finset.subset_insert z_R Y_left) hanti_zY
      have hsing : 1 ≤ subIndepNum G ({z_R} : Finset V) :=
        one_le_subIndepNum (Finset.singleton_nonempty z_R)
      omega
    have hanti_ins : IsAnticompletePair G (insert z_R Y_left) U_right_non := by
      refine ⟨Finset.disjoint_left.mpr (fun x hx hw => ?_), fun x hx w hw hadj => ?_⟩
      · obtain ⟨hw_Ur, hw_ne, _⟩ := Finset.mem_filter.mp hw
        rcases Finset.mem_insert.mp hx with rfl | hxY
        · exact hw_ne rfl
        · exact Finset.disjoint_left.mp hanti_YU.1 hxY hw_Ur
      · obtain ⟨hw_Ur, _, hw_nadj⟩ := Finset.mem_filter.mp hw
        rcases Finset.mem_insert.mp hx with rfl | hxY
        · exact hw_nadj hadj
        · exact hanti_YU.2 x hxY w hw_Ur hadj
    have hUrn_U' : U_right_non ⊆ U' := (Finset.filter_subset _ U_right_act).trans hUr_U'
    have hsum_U' : subIndepNum G (insert z_R Y_left) + subIndepNum G U_right_non ≤
        subIndepNum G U' :=
      subIndepNum_add_le_of_isAnticompletePair G
        (Finset.insert_subset_iff.mpr ⟨hUr_U' hzR_mem, hY_U'⟩) hUrn_U' hanti_ins
    exact (Nat.add_le_add_right h1Y_le _).trans hsum_U'
  refine ⟨h5_64_Urn, hY_drop, ?_⟩
  have hW_pos : 1 ≤ W.card := by omega
  rcases activeCrossHalf_threeQuarter_fifteenSixteenthsPacking_or_dropClosure G
      hc_pos hE_pivot hW_pos ha_pos hW_ind hUl_W (by omega) with
    ⟨Z_L, hZL_sub, hZL_ne, hZL_lt, _, _, hZL_pot⟩ |
    ⟨T_L, J_L, hTL_pos, hJL_disj, h3_4_L, _, hJL_props⟩
  · exact Or.inl ⟨Z_L, hZL_sub.trans hUl_W, hZL_ne, hZL_lt, hZL_pot⟩
  · rcases activeCrossHalf_threeQuarter_fifteenSixteenthsPacking_or_dropClosure G
        hc_pos hE_pivot hW_pos ha_pos hW_ind hUrn_W (by omega) with
      ⟨Z_R, hZR_sub, hZR_ne, hZR_lt, _, _, hZR_pot⟩ |
      ⟨T_Rn, J_Rn, hTRn_pos, hJRn_disj, h3_4_Rn, _, hJRn_props⟩
    · exact Or.inl ⟨Z_R, hZR_sub.trans hUrn_W, hZR_ne, hZR_lt, hZR_pot⟩
    · have hdisj_LRn : Disjoint U_left_act U_right_non :=
        hdisj_LR.mono_right (Finset.filter_subset _ U_right_act)
      rcases bipartite_crossHalf_hubPinning_or_quadraticNonEdges_of_inducedFree_cycleGraph_six
          (a := a) hfree hTL_pos hTRn_pos (D_q := 5000000) (by decide)
          hUl_W hUrn_W hdisj_LRn
          (fun u => (hJL_props u).1) (fun v => (hJRn_props v).1)
          hJL_disj hJRn_disj
          (fun u => (hJL_props u).2.1) (fun v => (hJRn_props v).2.1)
          (fun u => (hJL_props u).2.2) (fun v => (hJRn_props v).2.2) with
        ⟨v₀, w_R, hwR_J, h49_256, hclq_F2⟩ | hquad_grid
      · -- Second bridge hub `w_R ∈ J_Rn v₀ ⊆ U_right_non`!
        have hwR_Urn : w_R ∈ U_right_non := (hJRn_props v₀).1 hwR_J
        let F_2 := U_left_act.filter (fun z => G.Adj w_R z)
        have hF2_W : F_2 ⊆ W := (Finset.filter_subset _ U_left_act).trans hUl_W
        have h15_128_JL : 15 * W.card < 128 * (Finset.univ.biUnion J_L).card := by omega
        have h735_W : 735 * W.card < 163840000000 * F_2.card := by
          calc 735 * W.card = 49 * (15 * W.card) := by ring
            _ < 49 * (128 * (Finset.univ.biUnion J_L).card) :=
                Nat.mul_lt_mul_of_pos_left h15_128_JL (by decide)
            _ = 128 * (49 * (Finset.univ.biUnion J_L).card) := by ring
            _ < 128 * (256 * 5000000 * F_2.card) :=
                Nat.mul_lt_mul_of_pos_left h49_256 (by decide)
            _ = 163840000000 * F_2.card := by ring
        have hW_lt_28 : W.card < 2 ^ 28 * F_2.card := by omega
        by_cases hdrop4 : 4 * subIndepNum G F_2 ≤ 3 * a
        · left
          have hF2_ne : F_2.Nonempty := by
            refine Finset.card_pos.mp ?_
            by_contra h0
            have hf0 : F_2.card = 0 := by omega
            rw [hf0, mul_zero] at hW_lt_28; omega
          have hF2_lt : F_2.card < W.card := by
            refine lt_of_le_of_ne (Finset.card_le_card hF2_W) (fun heq => ?_)
            have h_eq : F_2 = W := Finset.eq_of_subset_of_card_le hF2_W heq.ge
            rw [h_eq, hW_ind] at hdrop4; omega
          have hdropW : 4 * subIndepNum G F_2 ≤ 3 * subIndepNum G W := by rwa [hW_ind]
          have hpot := threeQuarterDrop_2pow28_closes_scaleFree_potential G
            hc_pos hE_pivot hW_lt_28.le hdropW
          rw [hW_ind] at hpot
          exact ⟨F_2, hF2_W, hF2_ne, hF2_lt, hpot⟩
        · right; left
          have h3a_lt : 3 * a < 4 * subIndepNum G F_2 := Nat.lt_of_not_le hdrop4
          have hnon_zw : ¬ G.Adj z_R w_R := (Finset.mem_filter.mp hwR_Urn).2.2
          rcases nonAdj_bridgeHubPair_commonDrop_forces_completePair_of_inducedFree_cycleGraph_six
              hfree ha_pos hW_ind.le hUl_W hnon_zw hF1_ind h3a_lt with
            hcom | ⟨hcom_le, _, _, hcp⟩
          · exact ⟨w_R, hwR_Urn, hW_lt_28, h3a_lt, hclq_F2, Or.inl hcom⟩
          · exact ⟨w_R, hwR_Urn, hW_lt_28, h3a_lt, hclq_F2, Or.inr ⟨hcom_le, hcp⟩⟩
      · -- Two-way heavy independent cross-half non-edge star at `B_den = 37`!
        let U_JL := Finset.univ.biUnion J_L
        let U_JRn := Finset.univ.biUnion J_Rn
        have h15_128_JL : 15 * W.card < 128 * U_JL.card := by
          dsimp only [U_JL]; omega
        have h15_256_JRn : 15 * W.card < 256 * U_JRn.card := by
          dsimp only [U_JRn]; omega
        have hprod_pos : 1 ≤ U_JL.card * U_JRn.card := by
          have h1 : 1 ≤ U_JL.card := by omega
          have h2 : 1 ≤ U_JRn.card := by omega
          exact Nat.mul_pos h1 h2
        have h37_non : U_JL.card * U_JRn.card < 37 * bipNonedges G U_JL U_JRn := by
          change (4999999 * U_JL.card) * U_JRn.card ≤
            180000000 * bipNonedges G U_JL U_JRn at hquad_grid
          rw [Nat.mul_assoc] at hquad_grid
          omega
        let k_15 := (15 * a) / 16 + 1
        have hk_pos : 1 ≤ k_15 := by dsimp only [k_15]; omega
        obtain ⟨⟨u_star, hHL_sub, hHL_ind, hk_HL, hHL_all⟩,
                ⟨v_star, hHRn_sub, hHRn_ind, hk_HRn, hHRn_all⟩⟩ :=
          bipartite_crossHalf_nonedgeDensity_twoWayHeavyStar G
            hTL_pos hTRn_pos hk_pos hk_pos (B_den := 37) (by decide)
            hUl_W hUrn_W hdisj_LRn hJL_disj hJRn_disj hJL_props hJRn_props h37_non
        let H_L := (J_L u_star).filter
          (fun x => U_JRn.card < 2 * 37 * (U_JRn.filter (fun w => ¬ G.Adj x w)).card)
        let H_Rn := (J_Rn v_star).filter
          (fun w => U_JL.card < 2 * 37 * (U_JL.filter (fun x => ¬ G.Adj x w)).card)
        have hUJRn_sub : U_JRn ⊆ U_right_non :=
          Finset.biUnion_subset.mpr (fun v _ => (hJRn_props v).1)
        have hUJL_sub : U_JL ⊆ U_left_act :=
          Finset.biUnion_subset.mpr (fun u _ => (hJL_props u).1)
        have hHL_scale : ∀ x ∈ H_L,
            W.card < 1263 * (U_right_non.filter (fun w => ¬ G.Adj x w)).card := by
          intro x hx
          have hx1 := (hHL_all x hx).1
          have hle := Finset.card_le_card
            (Finset.filter_subset_filter (fun w => ¬ G.Adj x w) hUJRn_sub)
          dsimp only [U_JRn] at hle h15_256_JRn
          omega
        have hHRn_scale : ∀ w ∈ H_Rn,
            W.card < 632 * (U_left_act.filter (fun x => ¬ G.Adj x w)).card := by
          intro w hw
          have hw1 := (hHRn_all w hw).1
          have hle := Finset.card_le_card
            (Finset.filter_subset_filter (fun x => ¬ G.Adj x w) hUJL_sub)
          dsimp only [U_JL] at hle h15_128_JL
          omega
        by_cases hex_L_drop :
            ∃ x ∈ H_L, 8 * subIndepNum G (U_right_non.filter (fun w => ¬ G.Adj x w)) ≤ 7 * a
        · left
          obtain ⟨x, hx, hdrop⟩ := hex_L_drop
          let Z := U_right_non.filter (fun w => ¬ G.Adj x w)
          have hZ_W : Z ⊆ W := (Finset.filter_subset _ U_right_non).trans hUrn_W
          have hW_1263 : W.card < 1263 * Z.card := hHL_scale x hx
          have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
          have hZ_lt : Z.card < W.card := by
            refine lt_of_le_of_ne (Finset.card_le_card hZ_W) (fun heq => ?_)
            have h_eq : Z = W := Finset.eq_of_subset_of_card_le hZ_W heq.ge
            change 8 * subIndepNum G Z ≤ 7 * a at hdrop
            rw [h_eq, hW_ind] at hdrop; omega
          have hdropW : 8 * subIndepNum G Z ≤ 7 * subIndepNum G W := by rwa [hW_ind]
          have hpot := sevenEighthsDrop_16384_closes_scaleFree_potential G
            hc_pos hE_pivot (by omega) hdropW
          rw [hW_ind] at hpot
          exact ⟨Z, hZ_W, hZ_ne, hZ_lt, hpot⟩
        · by_cases hex_R_drop :
              ∃ w ∈ H_Rn, 8 * subIndepNum G (U_left_act.filter (fun x => ¬ G.Adj x w)) ≤ 7 * a
          · left
            obtain ⟨w, hw, hdrop⟩ := hex_R_drop
            let Z := U_left_act.filter (fun x => ¬ G.Adj x w)
            have hZ_W : Z ⊆ W := (Finset.filter_subset _ U_left_act).trans hUl_W
            have hW_632 : W.card < 632 * Z.card := hHRn_scale w hw
            have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
            have hZ_lt : Z.card < W.card := by
              refine lt_of_le_of_ne (Finset.card_le_card hZ_W) (fun heq => ?_)
              have h_eq : Z = W := Finset.eq_of_subset_of_card_le hZ_W heq.ge
              change 8 * subIndepNum G Z ≤ 7 * a at hdrop
              rw [h_eq, hW_ind] at hdrop; omega
            have hdropW : 8 * subIndepNum G Z ≤ 7 * subIndepNum G W := by rwa [hW_ind]
            have hpot := sevenEighthsDrop_16384_closes_scaleFree_potential G
              hc_pos hE_pivot (by omega) hdropW
            rw [hW_ind] at hpot
            exact ⟨Z, hZ_W, hZ_ne, hZ_lt, hpot⟩
          · right; right
            push Not at hex_L_drop hex_R_drop
            refine ⟨H_L, hHL_sub.trans (hJL_props u_star).1,
              H_Rn, hHRn_sub.trans (hJRn_props v_star).1,
              hHL_ind, hHRn_ind, ?_, ?_,
              fun x hx => ⟨hHL_scale x hx, hex_L_drop x hx⟩,
              fun w hw => ⟨hHRn_scale w hw, hex_R_drop w hw⟩⟩
            · simpa [k_15] using hk_HL
            · simpa [k_15] using hk_HRn

end ClassicalCrossHalfStarAndBridgePairSection

/-! ## Part 4: Concrete `Fin 10` Non-Adjacent Bridge-Hub Pair Complete-Pair Witness -/

private def bridgePairChain10Adj (u v : Fin 10) : Bool :=
  let p1 (x : Fin 10) : Bool := decide (2 ≤ x.1 ∧ x.1 ≤ 5)
  let p2 (x : Fin 10) : Bool := decide (6 ≤ x.1 ∧ x.1 ≤ 9)
  ((u.1 == 0) && p1 v) || ((v.1 == 0) && p1 u) ||
  ((u.1 == 1) && p2 v) || ((v.1 == 1) && p2 u) ||
  (p1 u && p2 v) || (p2 u && p1 v)

private def bridgePairChain10Graph : SimpleGraph (Fin 10) where
  Adj u v := bridgePairChain10Adj u v = true
  symm := by
    have h : ∀ u v : Fin 10, bridgePairChain10Adj u v = true → bridgePairChain10Adj v u = true := by
      decide
    exact ⟨fun _ _ huv => h _ _ huv⟩
  loopless := by
    have h : ∀ u : Fin 10, ¬ (bridgePairChain10Adj u u = true) := by decide
    exact ⟨h⟩

private instance instDecidableBridgePairChain10Adj : DecidableRel bridgePairChain10Graph.Adj :=
  fun u v => by
    change Decidable (bridgePairChain10Adj u v = true)
    infer_instance

/-- **Concrete `Fin 10` Non-Adjacent Bridge-Hub Pair Complete-Pair Extraction Witness**:
Certifies a `10`-vertex `InducedFree (cycleGraph 6)` bipartite chain graph (`subIndepNum G univ = 5`)
with non-adjacent right hubs `z_R = 0`, `w_R = 1` (`¬ G.Adj 0 1`) and left half
`U_L = {2, ..., 9}` whose bridge fibers `F_1 = {2, 3, 4, 5}` and `F_2 = {6, 7, 8, 9}` satisfy
`3 * 5 < 4 * subIndepNum G F_1 = 16`, `3 * 5 < 4 * subIndepNum G F_2 = 16`, and `F_1 ∩ F_2 = ∅`,
directly exercising `nonAdj_bridgeHubPair_commonDrop_forces_completePair_of_inducedFree_cycleGraph_six`
to extract an independent complete pair `IsCompletePair G A_1 B_2` inside `P_1 × P_2`. -/
theorem nonAdj_bridgeHubPair_completePair10_witness :
    ∃ (G : SimpleGraph (Fin 10)) (_ : DecidableRel G.Adj),
      InducedFree (cycleGraph 6) G ∧
      ¬ G.Adj 0 1 ∧
      subIndepNum G Finset.univ = 5 ∧
      let U_L := (Finset.univ : Finset (Fin 10)).filter (fun z => 2 ≤ z.1)
      let P_1 := U_L.filter (fun z => G.Adj 0 z ∧ ¬ G.Adj 1 z)
      let P_2 := U_L.filter (fun z => G.Adj 1 z ∧ ¬ G.Adj 0 z)
      3 * 5 < 4 * subIndepNum G (U_L.filter (fun z => G.Adj 0 z)) ∧
      3 * 5 < 4 * subIndepNum G (U_L.filter (fun z => G.Adj 1 z)) ∧
      (∃ A_1 ⊆ P_1, ∃ B_2 ⊆ P_2,
        G.IsIndepSet (A_1 : Set (Fin 10)) ∧
        G.IsIndepSet (B_2 : Set (Fin 10)) ∧
        1 ≤ A_1.card ∧ 1 ≤ B_2.card ∧
        IsCompletePair G A_1 B_2) := by
  -- `bridgePairChain10Graph` has zero induced `2K_2`, hence is `InducedFree (cycleGraph 6)`.
  have hno2k2 : ∀ a b c d : Fin 10,
      ¬ (bridgePairChain10Graph.Adj a b ∧ bridgePairChain10Graph.Adj c d ∧
         ¬ bridgePairChain10Graph.Adj a c ∧ ¬ bridgePairChain10Graph.Adj a d ∧
         ¬ bridgePairChain10Graph.Adj b c ∧ ¬ bridgePairChain10Graph.Adj b d) := by
    decide
  have hfree : InducedFree (cycleGraph 6) bridgePairChain10Graph := by
    refine ⟨fun emb => ?_⟩
    exact hno2k2 (emb 0) (emb 1) (emb 3) (emb 4)
      ⟨emb.map_rel_iff.mpr (by decide),
       emb.map_rel_iff.mpr (by decide),
       fun h => (by decide : ¬ (cycleGraph 6).Adj 0 3) (emb.map_rel_iff.mp h),
       fun h => (by decide : ¬ (cycleGraph 6).Adj 0 4) (emb.map_rel_iff.mp h),
       fun h => (by decide : ¬ (cycleGraph 6).Adj 1 3) (emb.map_rel_iff.mp h),
       fun h => (by decide : ¬ (cycleGraph 6).Adj 1 4) (emb.map_rel_iff.mp h)⟩
  have hind_univ : subIndepNum bridgePairChain10Graph Finset.univ = 5 := by
    apply le_antisymm
    · obtain ⟨I, _, hI_ind, hI_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum bridgePairChain10Graph Finset.univ
      rw [← hI_card]
      let pair5 : Fin 10 → Fin 5 := fun u =>
        if u.1 = 0 ∨ u.1 = 2 then ⟨0, by decide⟩
        else if u.1 = 1 ∨ u.1 = 6 then ⟨1, by decide⟩
        else if u.1 = 3 ∨ u.1 = 7 then ⟨2, by decide⟩
        else if u.1 = 4 ∨ u.1 = 8 then ⟨3, by decide⟩
        else ⟨4, by decide⟩
      have hpair_adj : ∀ x y : Fin 10, x ≠ y → pair5 x = pair5 y →
          bridgePairChain10Graph.Adj x y := by decide
      have hinj : Set.InjOn pair5 (I : Set (Fin 10)) := by
        intro x hx y hy hp
        by_contra hne
        exact hI_ind hx hy hne (hpair_adj x y hne hp)
      calc I.card = (I.image pair5).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 5 := by simp
    · let I5 : Finset (Fin 10) := Finset.univ.filter (fun u => u.1 = 1 ∨ (2 ≤ u.1 ∧ u.1 ≤ 5))
      have hind : bridgePairChain10Graph.IsIndepSet (I5 : Set (Fin 10)) := by
        intro x hx y hy hne; revert x y hx hy hne; decide
      have hle := card_le_subIndepNum_of_subset (Finset.subset_univ I5) hind
      have hc : I5.card = 5 := by decide
      omega
  let U_L := (Finset.univ : Finset (Fin 10)).filter (fun z => 2 ≤ z.1)
  have hind_F1 : 3 * 5 < 4 * subIndepNum bridgePairChain10Graph
      (U_L.filter (fun z => bridgePairChain10Graph.Adj 0 z)) := by
    have hind : bridgePairChain10Graph.IsIndepSet
        ((U_L.filter (fun z => bridgePairChain10Graph.Adj 0 z)) : Set (Fin 10)) := by
      intro x hx y hy hne; revert x y hx hy hne; decide
    have hle := card_le_subIndepNum_of_subset (Finset.Subset.refl _) hind
    have hc : (U_L.filter (fun z => bridgePairChain10Graph.Adj 0 z)).card = 4 := by decide
    omega
  have hind_F2 : 3 * 5 < 4 * subIndepNum bridgePairChain10Graph
      (U_L.filter (fun z => bridgePairChain10Graph.Adj 1 z)) := by
    have hind : bridgePairChain10Graph.IsIndepSet
        ((U_L.filter (fun z => bridgePairChain10Graph.Adj 1 z)) : Set (Fin 10)) := by
      intro x hx y hy hne; revert x y hx hy hne; decide
    have hle := card_le_subIndepNum_of_subset (Finset.Subset.refl _) hind
    have hc : (U_L.filter (fun z => bridgePairChain10Graph.Adj 1 z)).card = 4 := by decide
    omega
  have hnon01 : ¬ bridgePairChain10Graph.Adj 0 1 := by decide
  have hF12_empty :
      U_L.filter (fun z => bridgePairChain10Graph.Adj 0 z ∧ bridgePairChain10Graph.Adj 1 z) = ∅ := by
    decide
  rcases nonAdj_bridgeHubPair_commonDrop_forces_completePair_of_inducedFree_cycleGraph_six
      hfree (W := Finset.univ) (U_L := U_L) (z_R := 0) (w_R := 1) (a := 5)
      (by decide) hind_univ.le (Finset.subset_univ U_L) hnon01 hind_F1 hind_F2 with
    hcom | ⟨_, _, _, A_1, hA1, B_2, hB2, hA1_ind, hB2_ind, hA1_c, hB2_c, hcp⟩
  · exfalso
    change 5 < 8 * subIndepNum bridgePairChain10Graph
      (U_L.filter (fun z => bridgePairChain10Graph.Adj 0 z ∧ bridgePairChain10Graph.Adj 1 z)) at hcom
    rw [hF12_empty] at hcom
    obtain ⟨I, hI_emp, _, hI_c⟩ :=
      exists_isIndepSet_card_eq_subIndepNum bridgePairChain10Graph ∅
    rw [Finset.subset_empty.mp hI_emp, Finset.card_empty] at hI_c
    rw [← hI_c] at hcom
    omega
  · exact ⟨bridgePairChain10Graph, instDecidableBridgePairChain10Adj, hfree, hnon01, hind_univ,
      hind_F1, hind_F2, A_1, hA1, B_2, hB2, hA1_ind, hB2_ind, hA1_c, hB2_c, hcp⟩

end TruthMines.ErdosHajnal
