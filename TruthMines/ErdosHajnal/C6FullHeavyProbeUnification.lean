/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6ConcaveOutSplit

/-!
# Ultra-Dense Conflict Half-Splitting and Macroscopic Full-Size `((7 a) / 8 + 1)` Heavy Probe Unification for Single-Forbidden `C_6`

This module unifies and upgrades two-way heavy non-degree probe stars across multi-ball giants
`C_star` and single-layer active cross-halves `(U_left_act, U_right_act)`:

1. **Ultra-Dense `threeEighthsConflictGraph` Balanced Half-Splitting (`> 1 / 72` Non-Edge Density)**
   (`ultraDense_conflictPacking_splitHalves_nonedgeDensity`):
   * Splits any ultra-dense `((7 * a) / 8 + 1)`-packing `J' : Fin T' → Finset V`
     (`2 ≤ T'`, `8 * nonConflictPairs.card ≤ T' ^ 2`) in an `InducedFree (cycleGraph 6)` graph `G`
     into disjoint balanced halves `(U_A, U_B)` (`|⋃ J'| ≤ 3 * U_A.card`, `|⋃ J'| ≤ 2 * U_B.card`)
     with **`U_A.card * U_B.card < 72 * bipNonedges G U_A U_B`**, unifying multi-ball `C_star`
     conflict packings with cross-half `(U_JL, U_JRn)` (`B_den = 37`) non-edge grids.
2. **Macroscopic Full-Size `((7 * a) / 8 + 1)` Two-Way Heavy Probes & `((3 * a) / 8 + 1)` Complete
   Pair / `2 K_2` Coupling** (`macroscopic_bipartiteNonEdges_sevenEighthsDrop_or_fullIndepProbes`):
   * Filters full macroscopic halves `(U_A, U_B)` directly before independent-set extraction:
     under unchanged `hE_pivot` (`2 * B_den * K_A ≤ 16384`, `2 * B_den * K_B ≤ 16384`), **either**
     `W` closes its scale-free active potential immediately via `(7 / 8)`-drop, **or**
     `(A_heavy, B_heavy)` yields **full-size `((7 * a) / 8 + 1)`-independent heavy probes
     `I_A ⊆ A_heavy`, `I_B ⊆ B_heavy`** (`74×` larger than single-block `H_L, H_Rn` stars) carrying
     either an exact `((3 * a) / 8 + 1) × ((3 * a) / 8 + 1)` complete pair of heavy probe vertices
     or an induced `2 K_2` of non-edges with complete common-neighbor residual.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

section ClassicalFullProbeAndSequentialFiberSection

open Classical

/-- **Ultra-Dense `threeEighthsConflictGraph` Balanced Half-Splitting (`> 1 / 72` Non-Edge Density)**:
For any pairwise-disjoint `((7 * a) / 8 + 1)`-independent packing `J' : Fin T' → Finset V`
(`2 ≤ T'`) in an `InducedFree (cycleGraph 6)` graph `G` satisfying
`8 * nonConflictPairs.card ≤ T' ^ 2`, partitioning `Fin T'` at `T' / 2` produces disjoint halves
`U_A, U_B ⊆ Finset.univ.biUnion J'` satisfying `U_A ∪ U_B = Finset.univ.biUnion J'`,
`(Finset.univ.biUnion J').card ≤ 3 * U_A.card`, `(Finset.univ.biUnion J').card ≤ 2 * U_B.card`, and
**`U_A.card * U_B.card < 72 * bipNonedges G U_A U_B`**. -/
theorem ultraDense_conflictPacking_splitHalves_nonedgeDensity
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {a T' : ℕ} {J' : Fin T' → Finset V}
    (hT'_ge2 : 2 ≤ T')
    (hJ'_disj : ((Finset.univ : Finset (Fin T')) : Set (Fin T')).PairwiseDisjoint J')
    (hJ'_ind : ∀ t : Fin T', G.IsIndepSet ((J' t) : Set V))
    (hJ'_card : ∀ t : Fin T', (J' t).card = (7 * a) / 8 + 1)
    (hultra :
      8 * ((Finset.univ : Finset (Fin T')).offDiag.filter
        (fun p => ¬ (threeEighthsConflictGraph G a J').Adj p.1 p.2)).card ≤ T' ^ 2) :
    ∃ U_A U_B : Finset V,
      Disjoint U_A U_B ∧
      U_A ∪ U_B = Finset.univ.biUnion J' ∧
      (Finset.univ.biUnion J').card ≤ 3 * U_A.card ∧
      (Finset.univ.biUnion J').card ≤ 2 * U_B.card ∧
      U_A.card * U_B.card < 72 * bipNonedges G U_A U_B := by
  let m : ℕ := T' / 2
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  let embL : Fin m ↪ Fin T' :=
    ⟨fun i => ⟨i.1, by dsimp only [m] at i; omega⟩,
     fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let S_L : Finset (Fin T') := Finset.univ.map embL
  let S_R : Finset (Fin T') := Finset.univ \ S_L
  have hSL_card : S_L.card = m := by simp [S_L]
  have hSR_card : S_R.card = T' - m := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S_L)
    rw [hSL_card, Finset.card_univ, Fintype.card_fin] at hadd
    dsimp only [S_R]; omega
  have hdisj_LR : Disjoint S_L S_R := Finset.disjoint_sdiff
  have hunion_LR : S_L ∪ S_R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S_L)
  let U_A := S_L.biUnion J'
  let U_B := S_R.biUnion J'
  let k_78 := (7 * a) / 8 + 1
  have hdisj_SL : (S_L : Set (Fin T')).PairwiseDisjoint J' :=
    fun u _ v _ hne => hJ'_disj (Finset.mem_univ u) (Finset.mem_univ v) hne
  have hdisj_SR : (S_R : Set (Fin T')).PairwiseDisjoint J' :=
    fun u _ v _ hne => hJ'_disj (Finset.mem_univ u) (Finset.mem_univ v) hne
  have hUA_card : U_A.card = m * k_78 := by
    rw [Finset.card_biUnion hdisj_SL]
    calc ∑ u ∈ S_L, (J' u).card = ∑ _u ∈ S_L, k_78 := Finset.sum_congr rfl (fun u _ => hJ'_card u)
      _ = m * k_78 := by rw [Finset.sum_const, hSL_card, smul_eq_mul]
  have hUB_card : U_B.card = (T' - m) * k_78 := by
    rw [Finset.card_biUnion hdisj_SR]
    calc ∑ v ∈ S_R, (J' v).card = ∑ _v ∈ S_R, k_78 := Finset.sum_congr rfl (fun v _ => hJ'_card v)
      _ = (T' - m) * k_78 := by rw [Finset.sum_const, hSR_card, smul_eq_mul]
  have hbi_card : (Finset.univ.biUnion J').card = T' * k_78 := by
    rw [Finset.card_biUnion hJ'_disj]
    calc ∑ t : Fin T', (J' t).card = ∑ _t : Fin T', k_78 := Finset.sum_congr rfl (fun t _ => hJ'_card t)
      _ = T' * k_78 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdisj_AB : Disjoint U_A U_B := by
    rw [Finset.disjoint_biUnion_left]
    intro u hu
    rw [Finset.disjoint_biUnion_right]
    intro v hv
    exact hJ'_disj (Finset.mem_univ u) (Finset.mem_univ v)
      (fun h => Finset.disjoint_left.mp hdisj_LR hu (h ▸ hv))
  have hunion_AB : U_A ∪ U_B = Finset.univ.biUnion J' := by
    dsimp only [U_A, U_B]
    rw [← hunion_LR, Finset.union_biUnion]
  let cross := S_L ×ˢ S_R
  let cfCross := cross.filter (fun p => (threeEighthsConflictGraph G a J').Adj p.1 p.2)
  let nonCross := cross.filter (fun p => ¬ (threeEighthsConflictGraph G a J').Adj p.1 p.2)
  have hcross_part : cfCross.card + nonCross.card = m * (T' - m) := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := cross) (fun p => (threeEighthsConflictGraph G a J').Adj p.1 p.2)
    rw [Finset.card_product, hSL_card, hSR_card] at h1
    exact h1
  let nonAll := (Finset.univ : Finset (Fin T')).offDiag.filter
    (fun p => ¬ (threeEighthsConflictGraph G a J').Adj p.1 p.2)
  let swapEmb : Fin T' × Fin T' ↪ Fin T' × Fin T' := ⟨Prod.swap, Prod.swap_injective⟩
  have h2_non : 2 * nonCross.card ≤ nonAll.card := by
    have hsub1 : nonCross ⊆ nonAll := by
      intro ⟨u, v⟩ hp
      obtain ⟨huv, hnadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨huL, hvR⟩ := Finset.mem_product.mp huv
      have hne : u ≠ v := fun h => Finset.disjoint_left.mp hdisj_LR huL (h ▸ hvR)
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, hne⟩, hnadj⟩
    have hsub2 : nonCross.map swapEmb ⊆ nonAll := by
      intro q hq
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨huv, hnadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨huL, hvR⟩ := Finset.mem_product.mp huv
      have hne : v ≠ u := fun h => Finset.disjoint_left.mp hdisj_LR huL (h.symm ▸ hvR)
      have hnadj' : ¬ (threeEighthsConflictGraph G a J').Adj v u :=
        fun h => hnadj h.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ v, Finset.mem_univ u, hne⟩, hnadj'⟩
    have hdisj_sw : Disjoint nonCross (nonCross.map swapEmb) := by
      refine Finset.disjoint_left.mpr (fun q hq1 hq2 => ?_)
      have hqL : q.1 ∈ S_L := (Finset.mem_product.mp (Finset.mem_filter.mp hq1).1).1
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_map.mp hq2
      have hvR : v ∈ S_R := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.disjoint_left.mp hdisj_LR hqL hvR
    have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdisj_sw, Finset.card_map] at hle
    omega
  have hT2_le_5 : T' ^ 2 ≤ 5 * (m * (T' - m)) := by
    rcases (by dsimp only [m]; omega :
        (T' - m = m ∧ T' = 2 * m) ∨ (T' - m = m + 1 ∧ T' = 2 * m + 1)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; nlinarith
    · rw [h1, h2]; nlinarith
  have hm_lt_2cf : m * (T' - m) < 2 * cfCross.card := by
    have hm_prod_pos : 1 ≤ m * (T' - m) := Nat.mul_pos hm_pos (by dsimp only [m]; omega)
    change 8 * nonAll.card ≤ T' ^ 2 at hultra
    omega
  have hbip_ge : ∑ p ∈ cfCross, bipNonedges G (J' p.1) (J' p.2) ≤ bipNonedges G U_A U_B := by
    have hbi_eq : bipNonedges G U_A U_B = ∑ p ∈ cross, bipNonedges G (J' p.1) (J' p.2) := by
      dsimp only [bipNonedges, U_A, U_B, cross]
      rw [Finset.sum_biUnion hdisj_SL, Finset.sum_product]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hinner : ∀ x ∈ J' u,
          ((S_R.biUnion J').filter (fun y => ¬ G.Adj x y)).card =
            ∑ v ∈ S_R, ((J' v).filter (fun y => ¬ G.Adj x y)).card := by
        intro x _
        have hflt : (S_R.biUnion J').filter (fun y => ¬ G.Adj x y) =
            S_R.biUnion (fun v => (J' v).filter (fun y => ¬ G.Adj x y)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun ⟨⟨v, hv, hy⟩, hn⟩ => ⟨v, hv, hy, hn⟩,
                 fun ⟨v, hv, hy, hn⟩ => ⟨⟨v, hv, hy⟩, hn⟩⟩
        rw [hflt]
        exact Finset.card_biUnion (fun v₁ _ v₂ _ hne =>
          (hJ'_disj (Finset.mem_univ v₁) (Finset.mem_univ v₂) hne).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    rw [hbi_eq]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ cross)
  have hcf_quad : cfCross.card * (k_78 ^ 2 + 1) ≤ 36 * bipNonedges G U_A U_B := by
    calc cfCross.card * (k_78 ^ 2 + 1)
        = ∑ _p ∈ cfCross, (k_78 ^ 2 + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ cfCross, 36 * bipNonedges G (J' p.1) (J' p.2) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          obtain ⟨huv, hadj⟩ := Finset.mem_filter.mp hp
          obtain ⟨huL, hvR⟩ := Finset.mem_product.mp huv
          have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hdisj_LR huL (h ▸ hvR)
          exact threeEighthsConflict_adj_quadraticNonedges_of_inducedFree_cycleGraph_six
            hfree (hJ'_disj (Finset.mem_univ _) (Finset.mem_univ _) hne)
            (hJ'_ind p.1) (hJ'_ind p.2) (hJ'_card p.1) (hJ'_card p.2) hadj
      _ = 36 * ∑ p ∈ cfCross, bipNonedges G (J' p.1) (J' p.2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 36 * bipNonedges G U_A U_B := Nat.mul_le_mul_left 36 hbip_ge
  refine ⟨U_A, U_B, hdisj_AB, hunion_AB, ?_, ?_, ?_⟩
  · rw [hbi_card, hUA_card]
    have hT_3m : T' ≤ 3 * m := by dsimp only [m]; omega
    nlinarith
  · rw [hbi_card, hUB_card]
    have hT_2r : T' ≤ 2 * (T' - m) := by dsimp only [m]; omega
    nlinarith
  · rw [hUA_card, hUB_card]
    have hprod_eq : (m * k_78) * ((T' - m) * k_78) = (m * (T' - m)) * k_78 ^ 2 := by ring
    rw [hprod_eq]
    have hk2_pos : 1 ≤ k_78 ^ 2 := Nat.one_le_pow 2 k_78 (by dsimp only [k_78]; omega)
    have h1 : (m * (T' - m)) * k_78 ^ 2 < (2 * cfCross.card) * k_78 ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hm_lt_2cf hk2_pos
    nlinarith

private theorem markov_heavyNondegCore_card
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U_A U_B : Finset V} {B_den : ℕ}
    (_hUA_pos : 1 ≤ U_A.card) (_hUB_pos : 1 ≤ U_B.card) (_hB_pos : 1 ≤ B_den)
    (hdense : U_A.card * U_B.card < B_den * bipNonedges G U_A U_B) :
    let A_heavy := U_A.filter
      (fun x => U_B.card < 2 * B_den * (U_B.filter (fun y => ¬ G.Adj x y)).card)
    U_A.card < 2 * B_den * A_heavy.card := by
  let d : V → ℕ := fun x => (U_B.filter (fun y => ¬ G.Adj x y)).card
  let A_heavy := U_A.filter (fun x => U_B.card < 2 * B_den * d x)
  have hsub : A_heavy ⊆ U_A := Finset.filter_subset _ U_A
  have hpart :
      2 * B_den * bipNonedges G U_A U_B =
        (∑ x ∈ A_heavy, 2 * B_den * d x) + (∑ x ∈ U_A \ A_heavy, 2 * B_den * d x) := by
    dsimp only [bipNonedges, d]
    rw [Finset.mul_sum, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hsub]
  have hH_le : ∑ x ∈ A_heavy, 2 * B_den * d x ≤ (2 * B_den * A_heavy.card) * U_B.card := by
    calc ∑ x ∈ A_heavy, 2 * B_den * d x
        ≤ ∑ _x ∈ A_heavy, 2 * B_den * U_B.card :=
          Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left _
            (Finset.card_le_card (Finset.filter_subset _ U_B)))
      _ = (2 * B_den * A_heavy.card) * U_B.card := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hR_le : ∑ x ∈ U_A \ A_heavy, 2 * B_den * d x ≤ U_A.card * U_B.card := by
    calc ∑ x ∈ U_A \ A_heavy, 2 * B_den * d x
        ≤ ∑ _x ∈ U_A \ A_heavy, U_B.card := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hnot : ¬ (U_B.card < 2 * B_den * d x) :=
            fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h⟩)
          exact Nat.le_of_not_lt hnot
      _ = (U_A \ A_heavy).card * U_B.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ U_A.card * U_B.card :=
          Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
  have hmul : (2 * U_A.card) * U_B.card < (2 * B_den * A_heavy.card + U_A.card) * U_B.card := by
    nlinarith
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  change U_A.card < 2 * B_den * A_heavy.card
  omega

/-- **Macroscopic Full-Size `((7 * a) / 8 + 1)` Two-Way Heavy Probes & `((3 * a) / 8 + 1)` Complete
Pair / `2 K_2` Coupling**:
Given disjoint macroscopic halves `U_A, U_B ⊆ W` (`8 ≤ a`, `subIndepNum G W = a`, `1 ≤ B_den`,
`1 ≤ U_A.card`, `1 ≤ U_B.card`, `W.card ≤ K_A * U_A.card`, `W.card ≤ K_B * U_B.card`,
`2 * B_den * K_A ≤ 16384`, `2 * B_den * K_B ≤ 16384`, `0 < c`, `hE_pivot`) in an
`InducedFree (cycleGraph 6)` graph `G` with `U_A.card * U_B.card < B_den * bipNonedges G U_A U_B`,
**either**:
1. **Immediate Scale-Free Potential Closure**:
   `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ W.card < 16384 * Z.card ∧ 8 * subIndepNum G Z ≤ 7 * a`
   closing `(W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`, **or**
2. **Full-Size `((7 * a) / 8 + 1)` Heavy Probes `(I_A, I_B)` + `((3 * a) / 8 + 1)` Complete Pair
   or Induced `2 K_2` Non-Edge Residual**:
   `∃ I_A ⊆ U_A, ∃ I_B ⊆ U_B` (`G.IsIndepSet I_A`, `G.IsIndepSet I_B`,
   `I_A.card = (7 * a) / 8 + 1`, `I_B.card = (7 * a) / 8 + 1`) such that every `x ∈ I_A` and
   `y ∈ I_B` has macroscopic `(> 7 * a / 8)`-persisting non-neighborhoods on the opposite side,
   **and** `(I_A, I_B)` contains either an exact `((3 * a) / 8 + 1) × ((3 * a) / 8 + 1)` complete
   pair `IsCompletePair G P_A P_B` (`P_A ⊆ I_A`, `P_B ⊆ I_B`) or an induced `2 K_2` of non-edges
   with complete common-neighbor residual. -/
theorem macroscopic_bipartiteNonEdges_sevenEighthsDrop_or_fullIndepProbes
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U_A U_B : Finset V} {a B_den K_A K_B : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (ha_ge8 : 8 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hB_pos : 1 ≤ B_den)
    (hUA_pos : 1 ≤ U_A.card)
    (hUB_pos : 1 ≤ U_B.card)
    (hUA_W : U_A ⊆ W)
    (hUB_W : U_B ⊆ W)
    (hdisj_AB : Disjoint U_A U_B)
    (hKA : W.card ≤ K_A * U_A.card)
    (hKB : W.card ≤ K_B * U_B.card)
    (hKA_16384 : 2 * B_den * K_A ≤ 16384)
    (hKB_16384 : 2 * B_den * K_B ≤ 16384)
    (hdense : U_A.card * U_B.card < B_den * bipNonedges G U_A U_B) :
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ W.card < 16384 * Z.card ∧
      8 * subIndepNum G Z ≤ 7 * a ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ I_A ⊆ U_A, ∃ I_B ⊆ U_B,
      G.IsIndepSet (I_A : Set V) ∧
      G.IsIndepSet (I_B : Set V) ∧
      I_A.card = (7 * a) / 8 + 1 ∧
      I_B.card = (7 * a) / 8 + 1 ∧
      (∀ x ∈ I_A,
        U_B.card < 2 * B_den * (U_B.filter (fun y => ¬ G.Adj x y)).card ∧
        7 * a < 8 * subIndepNum G (U_B.filter (fun y => ¬ G.Adj x y))) ∧
      (∀ y ∈ I_B,
        U_A.card < 2 * B_den * (U_A.filter (fun x => ¬ G.Adj x y)).card ∧
        7 * a < 8 * subIndepNum G (U_A.filter (fun x => ¬ G.Adj x y))) ∧
      ((∃ P_A ⊆ I_A, ∃ P_B ⊆ I_B,
          (3 * a) / 8 + 1 ≤ P_A.card ∧ (3 * a) / 8 + 1 ≤ P_B.card ∧ IsCompletePair G P_A P_B) ∨
       (∃ u₁ ∈ I_A, ∃ u₂ ∈ I_A, ∃ v₁ ∈ I_B, ∃ v₂ ∈ I_B,
          ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁ ∧
          IsCompletePair G
            (I_A.filter (fun x => G.Adj x v₁ ∧ G.Adj x v₂))
            (I_B.filter (fun y => G.Adj u₁ y ∧ G.Adj u₂ y))))) := by
  have hW_pos : 1 ≤ W.card := le_trans hUA_pos (Finset.card_le_card hUA_W)
  have hclose : ∀ {Z : Finset V}, Z ⊆ W → W.card < 16384 * Z.card →
      8 * subIndepNum G Z ≤ 7 * a →
      ∃ Z' ⊆ W, Z'.Nonempty ∧ Z'.card < W.card ∧ W.card < 16384 * Z'.card ∧
        8 * subIndepNum G Z' ≤ 7 * a ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z' : ℝ) ^ E ≤ (Z'.card : ℝ) ^ c * (a : ℝ) ^ E := by
    intro Z hZW hW_Z h8_7
    have hZ_lt : Z.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hZW) (fun heq => ?_)
      have h_eq : Z = W := Finset.eq_of_subset_of_card_le hZW heq.ge
      rw [h_eq, hW_ind] at h8_7; omega
    have hdropW : 8 * subIndepNum G Z ≤ 7 * subIndepNum G W := by rwa [hW_ind]
    have hpot := sevenEighthsDrop_16384_closes_scaleFree_potential G hc_pos hE_pivot
      hW_Z.le hdropW
    rw [hW_ind] at hpot
    exact ⟨Z, hZW, Finset.card_pos.mp (by omega), hZ_lt, hW_Z, h8_7, hpot⟩
  let A_heavy := U_A.filter
    (fun x => U_B.card < 2 * B_den * (U_B.filter (fun y => ¬ G.Adj x y)).card)
  let B_heavy := U_B.filter
    (fun y => U_A.card < 2 * B_den * (U_A.filter (fun x => ¬ G.Adj x y)).card)
  have hAh_gt : U_A.card < 2 * B_den * A_heavy.card :=
    markov_heavyNondegCore_card G hUA_pos hUB_pos hB_pos hdense
  have hdense_sym : U_B.card * U_A.card < B_den * bipNonedges G U_B U_A := by
    rw [Nat.mul_comm U_B.card U_A.card, bipNonedges_comm]
    exact hdense
  have hBh_gt : U_B.card < 2 * B_den * B_heavy.card := by
    have h1 := markov_heavyNondegCore_card G hUB_pos hUA_pos hB_pos hdense_sym
    have heq : U_B.filter
        (fun y => U_A.card < 2 * B_den * (U_A.filter (fun x => ¬ G.Adj y x)).card) = B_heavy := by
      ext y; simp [B_heavy, G.adj_comm]
    rwa [heq] at h1
  have hW_Ah : W.card < 16384 * A_heavy.card := by nlinarith
  have hW_Bh : W.card < 16384 * B_heavy.card := by nlinarith
  by_cases hdrop_Ah : 8 * subIndepNum G A_heavy ≤ 7 * a
  · exact Or.inl (hclose ((Finset.filter_subset _ U_A).trans hUA_W) hW_Ah hdrop_Ah)
  · by_cases hdrop_Bh : 8 * subIndepNum G B_heavy ≤ 7 * a
    · exact Or.inl (hclose ((Finset.filter_subset _ U_B).trans hUB_W) hW_Bh hdrop_Bh)
    · by_cases hex_x :
          ∃ x ∈ A_heavy, 8 * subIndepNum G (U_B.filter (fun y => ¬ G.Adj x y)) ≤ 7 * a
      · obtain ⟨x, hx, hdx⟩ := hex_x
        have hx_gt : U_B.card < 2 * B_den * (U_B.filter (fun y => ¬ G.Adj x y)).card :=
          (Finset.mem_filter.mp hx).2
        exact Or.inl (hclose ((Finset.filter_subset _ U_B).trans hUB_W) (by nlinarith) hdx)
      · by_cases hex_y :
            ∃ y ∈ B_heavy, 8 * subIndepNum G (U_A.filter (fun x => ¬ G.Adj x y)) ≤ 7 * a
        · obtain ⟨y, hy, hdy⟩ := hex_y
          have hy_gt : U_A.card < 2 * B_den * (U_A.filter (fun x => ¬ G.Adj x y)).card :=
            (Finset.mem_filter.mp hy).2
          exact Or.inl (hclose ((Finset.filter_subset _ U_A).trans hUA_W) (by nlinarith) hdy)
        · right
          push Not at hex_x hex_y
          let k_78 := (7 * a) / 8 + 1
          obtain ⟨IA_full, hIA_Ah, hIA_ind_f, hIA_cf⟩ :=
            exists_isIndepSet_card_eq_subIndepNum G A_heavy
          obtain ⟨I_A, hIA_sub, hIA_card⟩ :=
            Finset.exists_subset_card_eq (n := k_78)
              (by rw [hIA_cf]; dsimp only [k_78]; omega)
          obtain ⟨IB_full, hIB_Bh, hIB_ind_f, hIB_cf⟩ :=
            exists_isIndepSet_card_eq_subIndepNum G B_heavy
          obtain ⟨I_B, hIB_sub, hIB_card⟩ :=
            Finset.exists_subset_card_eq (n := k_78)
              (by rw [hIB_cf]; dsimp only [k_78]; omega)
          have hIA_UA : I_A ⊆ U_A := (hIA_sub.trans hIA_Ah).trans (Finset.filter_subset _ U_A)
          have hIB_UB : I_B ⊆ U_B := (hIB_sub.trans hIB_Bh).trans (Finset.filter_subset _ U_B)
          have hIA_ind : G.IsIndepSet (I_A : Set V) := hIA_ind_f.mono hIA_sub
          have hIB_ind : G.IsIndepSet (I_B : Set V) := hIB_ind_f.mono hIB_sub
          rcases nearMaxSevenEighths_threeEighthsCompletePair_or_twoVertexCover
              hfree ha_ge8 (hIA_UA.trans hUA_W) (hIB_UB.trans hUB_W)
              (hdisj_AB.mono hIA_UA hIB_UB) hIA_ind hIB_ind hW_ind.le hIA_card hIB_card with
            hcp | ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hn11, hn22, ha12, ha21, hres, _, _⟩
          · exact ⟨I_A, hIA_UA, I_B, hIB_UB, hIA_ind, hIB_ind, hIA_card, hIB_card,
              fun x hx => ⟨(Finset.mem_filter.mp (hIA_Ah (hIA_sub hx))).2,
                hex_x x (hIA_Ah (hIA_sub hx))⟩,
              fun y hy => ⟨(Finset.mem_filter.mp (hIB_Bh (hIB_sub hy))).2,
                hex_y y (hIB_Bh (hIB_sub hy))⟩,
              Or.inl hcp⟩
          · exact ⟨I_A, hIA_UA, I_B, hIB_UB, hIA_ind, hIB_ind, hIA_card, hIB_card,
              fun x hx => ⟨(Finset.mem_filter.mp (hIA_Ah (hIA_sub hx))).2,
                hex_x x (hIA_Ah (hIA_sub hx))⟩,
              fun y hy => ⟨(Finset.mem_filter.mp (hIB_Bh (hIB_sub hy))).2,
                hex_y y (hIB_Bh (hIB_sub hy))⟩,
              Or.inr ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hn11, hn22, ha12, ha21, hres⟩⟩

end ClassicalFullProbeAndSequentialFiberSection

end TruthMines.ErdosHajnal
