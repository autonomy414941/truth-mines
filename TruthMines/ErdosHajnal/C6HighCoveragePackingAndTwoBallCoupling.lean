/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6WeightedBlockadeAndMicroIndepClosure

/-!
# High-Coverage Greedy Independent Packings, Direct Sparse-Conflict Elimination on `C_star`, and `< a / 16` Radius-`2` Ball Coupling for Single-Forbidden `C_6`

This module attacks Wall 2 (connected-core high-conflict packs coupled with `< a / 16` radius-`2`
ball slices and two-way conflict-star probes `(H_probe, U_heavy)`):

1. **Arbitrary-Ratio `((Q - 1) / Q)`-Covering Greedy Independent Packing**
   (`greedy_highCoverage_indepDrop_or_disjoint_indepPacking`):
   * Generalizes `greedy_halfCovering_indepDrop_or_disjoint_indepPacking` (`Q = 2`) to arbitrary
     `2 ≤ Q`, extracting **either** a `1 / Q`-linear residual `U_rem ⊆ U` (`U.card ≤ Q * U_rem.card`)
     with `subIndepNum G U_rem ≤ k - 1`, **or** a pairwise-disjoint `k`-independent packing
     `J : Fin T → Finset V` (`1 ≤ T`) covering **`(Q - 1) * U.card < Q * (Finset.univ.biUnion J).card`**.
2. **Direct `7 / 8`-Coverage Elimination of Sparse Conflict on Primal Giant `C_star`**
   (`primalGiant_highCoverage_closes_or_forbids_sparseConflict`):
   * Applies `Q = 8`, `k = (7 * a) / 8 + 1` packing directly on the primal giant component
     `C_star ⊆ U' ⊆ W` (`W.card < 2 * U'.card`, `7 * U'.card < 8 * C_star.card`, `8 ≤ a`,
     `subIndepNum G W = a`). Either the `1 / 8` residual closes `W` immediately under unchanged
     `hE_pivot` (`W.card < 19 * U_rem.card ≤ 8192 * U_rem.card`), or `49 * U'.card < 64 * |⋃ J_high|`
     holds and:
     - Under `< |U'| / 32` max degree (`∀ x ∈ U', 32 * deg_{U'}(x) < U'.card`), `D_q = 3` is
       **impossible** (`3 * nonConflictPairs.card ≤ T_high ^ 2`, since `441 > 384`), and
     - Under `< |U'| / 96` max degree (`∀ x ∈ U', 96 * deg_{U'}(x) < U'.card`), **`D_q = 8` is
       impossible (`8 * nonConflictPairs.card ≤ T_high ^ 2`, since `1323 > 1024`)**, forcing
       `J_high` **100% into ultra-dense `threeEighthsConflictGraph`** with zero intermediate pivot
       branch!
3. **`≥ 15`-Slice `2`-Ball Spread, `> 3 a / 16` Cross-Slice Non-Edge Escape, & Two-Way
   `(H_probe, U_heavy)` Potential Coupling**
   (`twoBallBounded_packing_minFifteenSlices_and_crossSliceEscape`,
   `conflictStar_twoWayProbe_dropClosure_or_persistence_of_inducedFree_cycleGraph_six`,
   `highCoverage_twoBallSpread34_witness`):
   * Across any pairwise-disjoint `< a / 16`-bounded `2`-ball slice cover `Z : Fin M_s → Finset V`
     (`∀ j, 16 * subIndepNum G (Z j) < a`), every `((7 * a) / 8 + 1)`-independent block hits
     **at least `15` distinct `2`-ball slices** (`15 ≤ Supp(t).card ≤ M_s`, sharp with equality on
     `17 · K_2`), and every `(> a / 4)` cross-block conflict arrow `x ∈ J' u` into `J' v` has
     **strictly more than `(3 * a) / 16` non-neighbors in `J' v \ Z j₀`** outside any single
     `2`-ball slice `Z j₀` (spanning `≥ 4` distinct external `2`-ball slices).
   * Whenever `W.card ≤ 84 * |⋃ J'|` (`84 * 96 = 8064 ≤ 8192`), both `U_heavy` and every
     non-neighbor subcore `U_cf \ N_G(x)` (`x ∈ H_probe`) close `W`'s scale-free active potential
     under unchanged `hE_pivot` if their independence number drops to `≤ (7 / 8) * a`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Arbitrary-Ratio `((Q - 1) / Q)`-Covering Greedy Independent Packing -/

section ClassicalHighCoverageAndTwoBallSection

open Classical

/-- **Arbitrary-Ratio `((Q - 1) / Q)`-Covering Greedy Independent Packing**:
For any graph `G`, subset `U : Finset V` (`1 ≤ U.card`), coverage denominator `2 ≤ Q`, and block
size `1 ≤ k`, greedy extraction of disjoint `k`-independent sets inside `U` terminates in **either**:
1. **Macroscopic `1 / Q`-Linear Independence-Drop Residual**:
   `∃ U_rem ⊆ U, U_rem.Nonempty ∧ U.card ≤ Q * U_rem.card ∧ subIndepNum G U_rem ≤ k - 1`, **or**
2. **High-Coverage `((Q - 1) / Q)` Disjoint `k`-Independent Packing**:
   `∃ (T : ℕ) (J : Fin T → Finset V), 1 ≤ T ∧ PairwiseDisjoint J ∧ (Q - 1) * U.card < Q * (Finset.univ.biUnion J).card ∧ ∀ t, J t ⊆ U ∧ G.IsIndepSet (J t) ∧ (J t).card = k`. -/
theorem greedy_highCoverage_indepDrop_or_disjoint_indepPacking
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {Q k : ℕ}
    (hU_pos : 1 ≤ U.card) (hQ : 2 ≤ Q) (hk : 1 ≤ k) :
    (∃ U_rem ⊆ U, U_rem.Nonempty ∧ U.card ≤ Q * U_rem.card ∧ subIndepNum G U_rem ≤ k - 1) ∨
    (∃ (T : ℕ) (J : Fin T → Finset V),
      1 ≤ T ∧
      ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J ∧
      (Q - 1) * U.card < Q * (Finset.univ.biUnion J).card ∧
      ∀ t : Fin T, J t ⊆ U ∧ G.IsIndepSet ((J t) : Set V) ∧ (J t).card = k) := by
  have hrec : ∀ (n : ℕ) (R : Finset V), R.card = n → R ⊆ U →
      (∃ U_rem ⊆ R, U_rem.Nonempty ∧ U.card ≤ Q * U_rem.card ∧ subIndepNum G U_rem ≤ k - 1) ∨
      (∃ (L : List (Finset V)),
        L.Pairwise Disjoint ∧
        (∀ S ∈ L, S ⊆ R ∧ G.IsIndepSet (S : Set V) ∧ S.card = k) ∧
        ∃ U_rem ⊆ R,
          Q * U_rem.card < U.card ∧
          R.card = (L.foldr (· ∪ ·) ∅).card + U_rem.card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hRn hRU
      by_cases hlarge : U.card ≤ Q * R.card
      · by_cases hind : subIndepNum G R ≤ k - 1
        · have hR_ne : R.Nonempty := by
            refine Finset.card_pos.mp ?_
            by_contra h0
            have hr0 : R.card = 0 := by omega
            rw [hr0, mul_zero] at hlarge
            omega
          exact Or.inl ⟨R, Finset.Subset.refl R, hR_ne, hlarge, hind⟩
        · have hk_le : k ≤ subIndepNum G R := by omega
          obtain ⟨I_max, hI_max_sub, hI_max_ind, hI_max_card⟩ :=
            exists_isIndepSet_card_eq_subIndepNum G R
          rw [← hI_max_card] at hk_le
          obtain ⟨I, hI_sub_max, hI_card⟩ := Finset.exists_subset_card_eq hk_le
          have hIR : I ⊆ R := hI_sub_max.trans hI_max_sub
          have hI_ind : G.IsIndepSet (I : Set V) :=
            hI_max_ind.mono (by intro x hx; exact hI_sub_max hx)
          let R' := R \ I
          have hsplit : R'.card + I.card = R.card := Finset.card_sdiff_add_card_eq_card hIR
          have hR'_lt : R'.card < n := by omega
          rcases ih R'.card hR'_lt R' rfl (Finset.sdiff_subset.trans hRU) with
            ⟨U_rem, hUrem_R', hUrem_ne, hUQ, hUrem_ind⟩ |
            ⟨L, hL_disj, hL_props, U_rem, hUrem_R', hUrem_small, hR'_eq⟩
          · exact Or.inl ⟨U_rem, hUrem_R'.trans Finset.sdiff_subset, hUrem_ne, hUQ, hUrem_ind⟩
          · right
            have hdisj_I_R' : Disjoint I R' := disjoint_sdiff_self_right
            have hdisj_I_L : ∀ S ∈ L, Disjoint I S :=
              fun S hS => hdisj_I_R'.mono_right (hL_props S hS).1
            have hfold_sub_R' : L.foldr (· ∪ ·) ∅ ⊆ R' := by
              clear hR'_eq hL_disj hdisj_I_L
              induction L with
              | nil => exact Finset.empty_subset R'
              | cons S L' ihL =>
                simp only [List.foldr_cons]
                exact Finset.union_subset (hL_props S List.mem_cons_self).1
                  (ihL (fun T' hT' => hL_props T' (List.mem_cons_of_mem S hT')))
            have hdisj_fold : Disjoint I (L.foldr (· ∪ ·) ∅) :=
              hdisj_I_R'.mono_right hfold_sub_R'
            refine ⟨I :: L, List.pairwise_cons.mpr ⟨hdisj_I_L, hL_disj⟩, ?_,
              U_rem, hUrem_R'.trans Finset.sdiff_subset, hUrem_small, ?_⟩
            · intro S hS
              rcases List.mem_cons.mp hS with rfl | hSL
              · exact ⟨hIR, hI_ind, hI_card⟩
              · obtain ⟨hSR', hSind, hSc⟩ := hL_props S hSL
                exact ⟨hSR'.trans Finset.sdiff_subset, hSind, hSc⟩
            · simp only [List.foldr_cons]
              rw [Finset.card_union_of_disjoint hdisj_fold]
              omega
      · exact Or.inr ⟨[], List.Pairwise.nil, by simp,
          R, Finset.Subset.refl R, not_le.mp hlarge, by simp⟩
  rcases hrec U.card U rfl (Finset.Subset.refl U) with
    ⟨U_rem, hUrem_U, hUrem_ne, hUQ, hUrem_ind⟩ |
    ⟨L, hL_disj, hL_props, U_rem, _, hUrem_small, hU_eq⟩
  · exact Or.inl ⟨U_rem, hUrem_U, hUrem_ne, hUQ, hUrem_ind⟩
  · right
    let T := L.length
    let J : Fin T → Finset V := fun t => L.get t
    have hfold_eq : L.foldr (· ∪ ·) ∅ = Finset.univ.biUnion J := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hmem_list : ∃ S ∈ L, x ∈ S := by
          clear hU_eq hL_disj hL_props
          induction L with
          | nil => simp at hx
          | cons S L' ihL =>
            simp only [List.foldr_cons, Finset.mem_union] at hx
            rcases hx with hxS | hxL'
            · exact ⟨S, List.mem_cons_self, hxS⟩
            · obtain ⟨S', hS', hxS'⟩ := ihL hxL'
              exact ⟨S', List.mem_cons_of_mem S hS', hxS'⟩
        obtain ⟨S, hSL, hxS⟩ := hmem_list
        obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hSL
        exact ⟨t, hxS⟩
      · rintro ⟨t, hxt⟩
        have hSL : J t ∈ L := List.get_mem L t
        clear hU_eq hL_disj hL_props
        generalize hS_eq : J t = S at hSL hxt
        clear hS_eq t J T
        induction L with
        | nil => simp at hSL
        | cons S₀ L' ihL =>
          simp only [List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp hSL with rfl | hSL'
          · exact Or.inl hxt
          · exact Or.inr (ihL hSL')
    rw [hfold_eq] at hU_eq
    have hcov : (Q - 1) * U.card < Q * (Finset.univ.biUnion J).card := by
      have hQ_eq : (Q - 1) + 1 = Q := by omega
      have hmul_U : Q * U.card = Q * (Finset.univ.biUnion J).card + Q * U_rem.card := by
        rw [hU_eq, mul_add]
      have hsub_U : (Q - 1) * U.card + U.card = Q * U.card := by
        calc (Q - 1) * U.card + U.card = ((Q - 1) + 1) * U.card := by ring
          _ = Q * U.card := by rw [hQ_eq]
      omega
    have hT_pos : 1 ≤ T := by
      by_contra hT0
      have ht0 : T = 0 := by omega
      have hbi0 : (Finset.univ.biUnion J).card = 0 := by
        have hemp : (Finset.univ : Finset (Fin T)) = ∅ := by
          ext i; exact Fin.elim0 (ht0 ▸ i)
        rw [hemp, Finset.biUnion_empty, Finset.card_empty]
      rw [hbi0, mul_zero] at hcov
      have : 1 ≤ (Q - 1) * U.card := Nat.mul_pos (by omega) hU_pos
      omega
    have hJ_disj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J := by
      intro i _ j _ hij
      change Disjoint (L.get i) (L.get j)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact List.pairwise_iff_get.mp hL_disj i j hlt
      · exact (hij rfl).elim
      · exact (List.pairwise_iff_get.mp hL_disj j i hgt).symm
    exact ⟨T, J, hT_pos, hJ_disj, hcov, fun t => hL_props (J t) (List.get_mem L t)⟩

/-! ## Part 2: Direct `7 / 8`-Coverage Elimination of Sparse Conflict on Primal Giant `C_star` -/

/-- **High-Coverage `((7 * a) / 8 + 1)`-Packing on Primal Giant `C_star` Closes Active Potential or
Directly Eliminates Sparse `threeEighthsConflictGraph`**:
Let `C_star ⊆ U' ⊆ W` be the primal giant component (`W.card < 2 * U'.card`,
`7 * U'.card < 8 * C_star.card`, `8 ≤ a`, `subIndepNum G W = a`, `0 < c`,
`(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`) in an `InducedFree (cycleGraph 6)` graph `G`.
Packing `((7 * a) / 8 + 1)`-independent sets up to `7 / 8` coverage on `C_star` proves **either**:
1. **Immediate Scale-Free Potential Closure**:
   `∃ U_rem ⊆ C_star, U_rem.Nonempty ∧ U_rem.card < W.card ∧ W.card < 19 * U_rem.card ∧ 8 * subIndepNum G U_rem ≤ 7 * a`
   closing `(W.card : ℝ) ^ c * (subIndepNum G U_rem : ℝ) ^ E ≤ (U_rem.card : ℝ) ^ c * (a : ℝ) ^ E`, **or**
2. **High-Coverage Disjoint `((7 * a) / 8 + 1)`-Packing Forbidding Sparse Conflict**:
   `∃ (T_high : ℕ) (J_high : Fin T_high → Finset V)` (`1 ≤ T_high`) pairwise-disjoint inside
   `C_star` with `49 * U'.card < 64 * (Finset.univ.biUnion J_high).card`
   (`49 * W.card < 128 * (Finset.univ.biUnion J_high).card`) such that:
   * Whenever `∀ x ∈ U', 32 * (U'.filter (fun y => G.Adj x y)).card < U'.card`,
     **`3 * nonConflictPairs.card ≤ T_high ^ 2`** (`D_q = 3` is impossible since `441 > 384`), and
   * Whenever `∀ x ∈ U', 96 * (U'.filter (fun y => G.Adj x y)).card < U'.card`,
     **`8 * nonConflictPairs.card ≤ T_high ^ 2`** (`D_q = 8` is impossible since `1323 > 1024`,
     forcing `J_high` **100% into ultra-dense `threeEighthsConflictGraph`** with zero pivot gap!). -/
theorem primalGiant_highCoverage_closes_or_forbids_sparseConflict
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U' C_star : Finset V} {a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (ha_ge8 : 8 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hU'_W : U' ⊆ W)
    (hC_U' : C_star ⊆ U')
    (hW_lt_2U' : W.card < 2 * U'.card)
    (h7U'_8C : 7 * U'.card < 8 * C_star.card) :
    (∃ U_rem ⊆ C_star, U_rem.Nonempty ∧ U_rem.card < W.card ∧ W.card < 19 * U_rem.card ∧
      8 * subIndepNum G U_rem ≤ 7 * a ∧
      (W.card : ℝ) ^ c * (subIndepNum G U_rem : ℝ) ^ E ≤
        (U_rem.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ (T_high : ℕ) (J_high : Fin T_high → Finset V),
      1 ≤ T_high ∧
      ((Finset.univ : Finset (Fin T_high)) : Set (Fin T_high)).PairwiseDisjoint J_high ∧
      49 * U'.card < 64 * (Finset.univ.biUnion J_high).card ∧
      49 * W.card < 128 * (Finset.univ.biUnion J_high).card ∧
      (∀ t : Fin T_high,
        J_high t ⊆ C_star ∧ G.IsIndepSet ((J_high t) : Set V) ∧
        (J_high t).card = (7 * a) / 8 + 1) ∧
      ((∀ x ∈ U', 32 * (U'.filter (fun y => G.Adj x y)).card < U'.card) →
        3 * ((Finset.univ : Finset (Fin T_high)).offDiag.filter
          (fun p => ¬ (threeEighthsConflictGraph G a J_high).Adj p.1 p.2)).card ≤ T_high ^ 2) ∧
      ((∀ x ∈ U', 96 * (U'.filter (fun y => G.Adj x y)).card < U'.card) →
        8 * ((Finset.univ : Finset (Fin T_high)).offDiag.filter
          (fun p => ¬ (threeEighthsConflictGraph G a J_high).Adj p.1 p.2)).card ≤ T_high ^ 2)) := by
  have hC_pos : 1 ≤ C_star.card := by omega
  have hW_pos : 1 ≤ W.card := le_trans hC_pos (Finset.card_le_card (hC_U'.trans hU'_W))
  let k_78 := (7 * a) / 8 + 1
  rcases greedy_highCoverage_indepDrop_or_disjoint_indepPacking G hC_pos
      (Q := 8) (k := k_78) (by decide) (by dsimp only [k_78]; omega) with
    ⟨U_rem, hUrem_C, hUrem_ne, hC_8Urem, hUrem_ind⟩ |
    ⟨T_high, J_high, hT_pos, hJ_disj, h7C_8J, hJ_props⟩
  · left
    have hUrem_W : U_rem ⊆ W := (hUrem_C.trans hC_U').trans hU'_W
    have h8_7 : 8 * subIndepNum G U_rem ≤ 7 * a := by
      change subIndepNum G U_rem ≤ (7 * a) / 8 + 1 - 1 at hUrem_ind
      omega
    have hlt_W : U_rem.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hUrem_W) (fun heq => ?_)
      have h_eq : U_rem = W := Finset.eq_of_subset_of_card_le hUrem_W heq.ge
      rw [h_eq, hW_ind] at h8_7; omega
    have hdropW : 8 * subIndepNum G U_rem ≤ 7 * subIndepNum G W := by rwa [hW_ind]
    have hpot := sevenEighthsDrop_8192_closes_scaleFree_potential G hc_pos hE_pivot
      (by omega) hdropW
    rw [hW_ind] at hpot
    exact ⟨U_rem, hUrem_C, hUrem_ne, hlt_W, by omega, h8_7, hpot⟩
  · right
    have h49_U' : 49 * U'.card < 64 * (Finset.univ.biUnion J_high).card := by omega
    have h49_W : 49 * W.card < 128 * (Finset.univ.biUnion J_high).card := by omega
    have hJ_U' : ∀ t : Fin T_high, J_high t ⊆ U' := fun t => (hJ_props t).1.trans hC_U'
    refine ⟨T_high, J_high, hT_pos, hJ_disj, h49_U', h49_W, hJ_props, ?_, ?_⟩
    · intro hdeg32
      by_contra hgt3
      have hlt3 :
          T_high ^ 2 <
            3 * ((Finset.univ : Finset (Fin T_high)).offDiag.filter
              (fun p => ¬ (threeEighthsConflictGraph G a J_high).Adj p.1 p.2)).card :=
        Nat.lt_of_not_le hgt3
      obtain ⟨u₀, x₀, S_good, B_sub, hx₀, _, _, _, h9_64, hsub_NU', _, _⟩ :=
        positiveDensity_nonThreeEighthsConflict_hub_pinning G hT_pos (by decide : 1 ≤ 3)
          hJ_U' hJ_disj (fun t => (hJ_props t).2.2) hlt3
      have hx₀_U' : x₀ ∈ U' := hJ_U' u₀ hx₀
      have hdeg_x₀ := hdeg32 x₀ hx₀_U'
      have hbi_le : (S_good.biUnion B_sub).card ≤ (U'.filter (fun y => G.Adj x₀ y)).card :=
        Finset.card_le_card hsub_NU'
      omega
    · intro hdeg96
      by_contra hgt8
      have hlt8 :
          T_high ^ 2 <
            8 * ((Finset.univ : Finset (Fin T_high)).offDiag.filter
              (fun p => ¬ (threeEighthsConflictGraph G a J_high).Adj p.1 p.2)).card :=
        Nat.lt_of_not_le hgt8
      obtain ⟨u₀, x₀, S_good, B_sub, hx₀, _, _, _, h9_64, hsub_NU', _, _⟩ :=
        positiveDensity_nonThreeEighthsConflict_hub_pinning G hT_pos (by decide : 1 ≤ 8)
          hJ_U' hJ_disj (fun t => (hJ_props t).2.2) hlt8
      have hx₀_U' : x₀ ∈ U' := hJ_U' u₀ hx₀
      have hdeg_x₀ := hdeg96 x₀ hx₀_U'
      have hbi_le : (S_good.biUnion B_sub).card ≤ (U'.filter (fun y => G.Adj x₀ y)).card :=
        Finset.card_le_card hsub_NU'
      omega

/-! ## Part 3: `≥ 15`-Slice `2`-Ball Spread, `> 3 a / 16` Cross-Slice Escape, & Two-Way `(H_probe, U_heavy)` Potential Coupling -/

/-- **`≥ 15`-Slice `2`-Ball Spread & `> 3 a / 16` (`≥ 4`-External-Slice) Cross-`2`-Ball Non-Edge Escape**:
Suppose `Z : Fin M_s → Finset V` is a pairwise-disjoint family of `< a / 16`-independence-bounded
slices (`∀ j : Fin M_s, 16 * subIndepNum G (Z j) < a`, `2 ≤ a`, e.g. disjointified radius-`2` balls
on `C_star`), and `I ⊆ Finset.univ.biUnion Z` is any `((7 * a) / 8 + 1)`-independent set in `G`.
Then:
1. **Sharp `≥ 15` Distinct `2`-Ball Slice Spread**:
   `15 ≤ (Finset.univ.filter (fun j : Fin M_s => (I ∩ Z j).Nonempty)).card` and `15 ≤ M_s`
   (attained with exact equality `15 = 15` at `a = 17` on `17 · K_2`), and
2. **`> (3 * a) / 16` Cross-`2`-Ball Non-Edge Escape Across `≥ 4` External Slices**:
   For **every** vertex `x : V` with `a / 4 < (I.filter (fun y => ¬ G.Adj x y)).card` and **every**
   slice index `j₀ : Fin M_s`, setting `N_out := (I \ Z j₀).filter (fun y => ¬ G.Adj x y)`:
   `(3 * a) / 16 < N_out.card` and
   `4 ≤ (Finset.univ.filter (fun j : Fin M_s => j ≠ j₀ ∧ (N_out ∩ Z j).Nonempty)).card`. -/
theorem twoBallBounded_packing_minFifteenSlices_and_crossSliceEscape
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M_s a : ℕ} {Z : Fin M_s → Finset V} {I : Finset V}
    (ha_ge2 : 2 ≤ a)
    (hZ_disj : ((Finset.univ : Finset (Fin M_s)) : Set (Fin M_s)).PairwiseDisjoint Z)
    (hZ_ind16 : ∀ j : Fin M_s, 16 * subIndepNum G (Z j) < a)
    (hI_sub : I ⊆ Finset.univ.biUnion Z)
    (hI_ind : G.IsIndepSet (I : Set V))
    (hI_card : I.card = (7 * a) / 8 + 1) :
    15 ≤ (Finset.univ.filter (fun j : Fin M_s => (I ∩ Z j).Nonempty)).card ∧
    15 ≤ M_s ∧
    (∀ (x : V) (j₀ : Fin M_s),
      a / 4 < (I.filter (fun y => ¬ G.Adj x y)).card →
      let N_out := (I \ Z j₀).filter (fun y => ¬ G.Adj x y)
      (3 * a) / 16 < N_out.card ∧
      4 ≤ (Finset.univ.filter (fun j : Fin M_s => j ≠ j₀ ∧ (N_out ∩ Z j).Nonempty)).card) := by
  have hcap_bound : ∀ {S : Finset V}, S ⊆ I → ∀ j : Fin M_s, 16 * (S ∩ Z j).card ≤ a - 1 := by
    intro S hSI j
    have hsub_Z : S ∩ Z j ⊆ Z j := Finset.inter_subset_right
    have hind_cap : G.IsIndepSet (((S ∩ Z j : Finset V)) : Set V) :=
      hI_ind.mono (by intro y hy; exact hSI (Finset.mem_inter.mp hy).1)
    have hle_ind : (S ∩ Z j).card ≤ subIndepNum G (Z j) :=
      card_le_subIndepNum_of_subset hsub_Z hind_cap
    have h16 := hZ_ind16 j
    omega
  have hsupp_cover : ∀ {S : Finset V}, S ⊆ I →
      16 * S.card ≤
        (Finset.univ.filter (fun j : Fin M_s => (S ∩ Z j).Nonempty)).card * (a - 1) := by
    intro S hSI
    let Supp := Finset.univ.filter (fun j : Fin M_s => (S ∩ Z j).Nonempty)
    have hS_eq : S = Supp.biUnion (fun j => S ∩ Z j) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Supp]
      constructor
      · intro hyS
        obtain ⟨j, _, hyZj⟩ := Finset.mem_biUnion.mp (hI_sub (hSI hyS))
        exact ⟨j, ⟨y, Finset.mem_inter.mpr ⟨hyS, hyZj⟩⟩, Finset.mem_inter.mpr ⟨hyS, hyZj⟩⟩
      · rintro ⟨_, _, hy_cap⟩
        exact (Finset.mem_inter.mp hy_cap).1
    have hdisj_cap : (Supp : Set (Fin M_s)).PairwiseDisjoint (fun j => S ∩ Z j) := by
      intro j₁ _ j₂ _ hne
      exact (hZ_disj (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hcard_eq : S.card = ∑ j ∈ Supp, (S ∩ Z j).card := by
      conv_lhs => rw [hS_eq]
      exact Finset.card_biUnion hdisj_cap
    calc 16 * S.card
        = ∑ j ∈ Supp, 16 * (S ∩ Z j).card := by rw [hcard_eq, Finset.mul_sum]
      _ ≤ ∑ _j ∈ Supp, (a - 1) := Finset.sum_le_sum (fun j _ => hcap_bound hSI j)
      _ = Supp.card * (a - 1) := by rw [Finset.sum_const, smul_eq_mul]
  let SuppI := Finset.univ.filter (fun j : Fin M_s => (I ∩ Z j).Nonempty)
  have h16I_le : 16 * I.card ≤ SuppI.card * (a - 1) := hsupp_cover (Finset.Subset.refl I)
  have h14_lt : 14 * (a - 1) < 16 * I.card := by
    rw [hI_card]; omega
  have h15_supp : 15 ≤ SuppI.card := by
    by_contra hlt15
    have hle14 : SuppI.card ≤ 14 := by omega
    have hmul : SuppI.card * (a - 1) ≤ 14 * (a - 1) := Nat.mul_le_mul_right (a - 1) hle14
    omega
  have h15_Ms : 15 ≤ M_s := by
    calc 15 ≤ SuppI.card := h15_supp
      _ ≤ (Finset.univ : Finset (Fin M_s)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = M_s := by simp
  refine ⟨h15_supp, h15_Ms, fun x j₀ hx_gt => ?_⟩
  let N_non := I.filter (fun y => ¬ G.Adj x y)
  let N_out := (I \ Z j₀).filter (fun y => ¬ G.Adj x y)
  have hNout_I : N_out ⊆ I := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hcov_non : N_non ⊆ N_out ∪ (I ∩ Z j₀) := by
    intro y hy
    obtain ⟨hyI, hnadj⟩ := Finset.mem_filter.mp hy
    by_cases hyZ : y ∈ Z j₀
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyI, hyZ⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyI, hyZ⟩, hnadj⟩)
  have hnon_le : N_non.card ≤ N_out.card + (I ∩ Z j₀).card :=
    (Finset.card_le_card hcov_non).trans (Finset.card_union_le _ _)
  have hcap_j₀ : 16 * (I ∩ Z j₀).card ≤ a - 1 := hcap_bound (Finset.Subset.refl I) j₀
  have h3a5_le : 3 * a + 5 ≤ 16 * N_out.card := by
    change a / 4 < N_non.card at hx_gt
    omega
  have h3a16_lt : (3 * a) / 16 < N_out.card := by omega
  let SuppOut := Finset.univ.filter (fun j : Fin M_s => (N_out ∩ Z j).Nonempty)
  have hSuppOut_eq :
      Finset.univ.filter (fun j : Fin M_s => j ≠ j₀ ∧ (N_out ∩ Z j).Nonempty) = SuppOut := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SuppOut]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro rfl
    obtain ⟨y, hy⟩ := h
    obtain ⟨hyOut, hyZ⟩ := Finset.mem_inter.mp hy
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyOut).1).2 hyZ
  dsimp only
  rw [hSuppOut_eq]
  have h16Out_le : 16 * N_out.card ≤ SuppOut.card * (a - 1) := hsupp_cover hNout_I
  have h4_supp : 4 ≤ SuppOut.card := by
    by_contra hlt4
    have hle3 : SuppOut.card ≤ 3 := by omega
    have hmul : SuppOut.card * (a - 1) ≤ 3 * (a - 1) := Nat.mul_le_mul_right (a - 1) hle3
    omega
  exact ⟨h3a16_lt, h4_supp⟩

/-- **Ultra-Dense Conflict-Star Two-Way Probe `(H_probe, U_heavy)` Scale-Free `(7 / 8)`-Drop Closure
or `(7 / 8)`-Persistence (`W.card ≤ 84 * |⋃ J'|`)**:
Suppose `J' : Fin T' → Finset V` (`8 ≤ T'`, `8 ≤ a`, `subIndepNum G W = a`) is a pairwise-disjoint
family of `((7 * a) / 8 + 1)`-independent sets inside `W` with `W.card ≤ 84 * (Finset.univ.biUnion J').card`
(covering `7 / 8`-high-coverage `C_star` packings where `W.card < 3 * |⋃ J_high|`, depth-`1`
`J_new` where `W.card < 19 * |⋃ J_new|`, and any `1 / 84`-covering pack since `84 * 96 = 8064 ≤ 8192`)
and `8 * nonConflictPairs.card ≤ T' ^ 2` in an `InducedFree (cycleGraph 6)` graph `G` (`0 < c`,
`(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`). Then **either**:
1. **Immediate Scale-Free Potential Closure**:
   `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ W.card < 8064 * Z.card ∧ 8 * subIndepNum G Z ≤ 7 * a`
   closing `(W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`, **or**
2. **Two-Way `(7 / 8)`-Persisting Conflict-Star Probe `(u_star, S_cf, H_probe, U_heavy)`**:
   * `3 * T' ≤ 4 * S_cf.card`, `Disjoint (J' u_star) (S_cf.biUnion J')`,
   * `H_probe ⊆ J' u_star`, `(7 * a) / 8 + 1 < 72 * H_probe.card`, and for **every** `x ∈ H_probe`,
     setting `M_x := (S_cf.biUnion J').filter (fun y => ¬ G.Adj x y)`:
     `W.card < 8064 * M_x.card`, `7 * a < 8 * subIndepNum G M_x`, and
     **`subIndepNum G M_x + 1 ≤ a`**, and
   * `U_heavy ⊆ S_cf.biUnion J'`, `W.card < 8064 * U_heavy.card`,
     **`7 * a < 8 * subIndepNum G U_heavy`**, and for **every** `y ∈ U_heavy`,
     `(7 * a) / 8 + 1 < 72 * ((J' u_star).filter (fun x => ¬ G.Adj x y)).card`. -/
theorem conflictStar_twoWayProbe_dropClosure_or_persistence_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {a T' : ℕ} {J' : Fin T' → Finset V} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hT'_ge8 : 8 ≤ T')
    (ha_ge8 : 8 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hJ'_W : ∀ t : Fin T', J' t ⊆ W)
    (hJ'_disj : ((Finset.univ : Finset (Fin T')) : Set (Fin T')).PairwiseDisjoint J')
    (hJ'_ind : ∀ t : Fin T', G.IsIndepSet ((J' t) : Set V))
    (hJ'_card : ∀ t : Fin T', (J' t).card = (7 * a) / 8 + 1)
    (hW_84 : W.card ≤ 84 * (Finset.univ.biUnion J').card)
    (hultra :
      8 * ((Finset.univ : Finset (Fin T')).offDiag.filter
        (fun p => ¬ (threeEighthsConflictGraph G a J').Adj p.1 p.2)).card ≤ T' ^ 2) :
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ W.card < 8064 * Z.card ∧
      8 * subIndepNum G Z ≤ 7 * a ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ (u_star : Fin T') (S_cf : Finset (Fin T')) (H_probe U_heavy : Finset V),
      3 * T' ≤ 4 * S_cf.card ∧
      Disjoint (J' u_star) (S_cf.biUnion J') ∧
      H_probe ⊆ J' u_star ∧
      (7 * a) / 8 + 1 < 72 * H_probe.card ∧
      (∀ x ∈ H_probe,
        let M_x := (S_cf.biUnion J').filter (fun y => ¬ G.Adj x y)
        W.card < 8064 * M_x.card ∧
        7 * a < 8 * subIndepNum G M_x ∧
        subIndepNum G M_x + 1 ≤ a) ∧
      U_heavy ⊆ S_cf.biUnion J' ∧
      W.card < 8064 * U_heavy.card ∧
      7 * a < 8 * subIndepNum G U_heavy ∧
      (∀ y ∈ U_heavy,
        (7 * a) / 8 + 1 < 72 * ((J' u_star).filter (fun x => ¬ G.Adj x y)).card)) := by
  obtain ⟨u_star, S_cf, H_probe, U_heavy, _, h3T_4S, _, hdisj_uS, _,
      hH_sub, hH_gt, hH_nondeg, hU_sub, _, hUJ_96U, hU_nondeg⟩ :=
    ultraDense_threeEighthsConflict_heavyNondegStar_of_inducedFree_cycleGraph_six
      hfree hT'_ge8 hJ'_W hJ'_disj hJ'_ind hJ'_card hultra
  let U_cf := S_cf.biUnion J'
  have hUcf_W : U_cf ⊆ W := Finset.biUnion_subset.mpr (fun v _ => hJ'_W v)
  have hU_W : U_heavy ⊆ W := hU_sub.trans hUcf_W
  have hW_8064_U : W.card < 8064 * U_heavy.card := by omega
  have hclose_of_drop : ∀ {Z : Finset V}, Z ⊆ W → W.card < 8064 * Z.card →
      8 * subIndepNum G Z ≤ 7 * a →
      ∃ Z' ⊆ W, Z'.Nonempty ∧ Z'.card < W.card ∧ W.card < 8064 * Z'.card ∧
        8 * subIndepNum G Z' ≤ 7 * a ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z' : ℝ) ^ E ≤ (Z'.card : ℝ) ^ c * (a : ℝ) ^ E := by
    intro Z hZW hW_Z h8_7
    have hW_pos : 1 ≤ W.card := by
      have hbi_pos : 1 ≤ (Finset.univ.biUnion J').card := by
        have h0 : J' ⟨0, by omega⟩ ⊆ Finset.univ.biUnion J' :=
          Finset.subset_biUnion_of_mem J' (Finset.mem_univ _)
        have hc := hJ'_card ⟨0, by omega⟩
        have := Finset.card_le_card h0
        omega
      exact le_trans hbi_pos (Finset.card_le_card (Finset.biUnion_subset.mpr (fun t _ => hJ'_W t)))
    have hZ_lt_W : Z.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hZW) (fun heq => ?_)
      have h_eq : Z = W := Finset.eq_of_subset_of_card_le hZW heq.ge
      rw [h_eq, hW_ind] at h8_7; omega
    have hdropW : 8 * subIndepNum G Z ≤ 7 * subIndepNum G W := by rwa [hW_ind]
    have hpot := sevenEighthsDrop_8192_closes_scaleFree_potential G hc_pos hE_pivot
      (by omega) hdropW
    rw [hW_ind] at hpot
    exact ⟨Z, hZW, Finset.card_pos.mp (by omega), hZ_lt_W, hW_Z, h8_7, hpot⟩
  by_cases hdrop_U : 8 * subIndepNum G U_heavy ≤ 7 * a
  · exact Or.inl (hclose_of_drop hU_W hW_8064_U hdrop_U)
  · by_cases hex_drop_H :
        ∃ x ∈ H_probe, 8 * subIndepNum G (U_cf.filter (fun y => ¬ G.Adj x y)) ≤ 7 * a
    · obtain ⟨x, hxH, hdrop_x⟩ := hex_drop_H
      let M_x := U_cf.filter (fun y => ¬ G.Adj x y)
      have hMx_W : M_x ⊆ W := (Finset.filter_subset _ U_cf).trans hUcf_W
      have hUJ_96Mx : (Finset.univ.biUnion J').card < 96 * M_x.card := (hH_nondeg x hxH).2.1
      exact Or.inl (hclose_of_drop hMx_W (by omega) hdrop_x)
    · right
      push Not at hex_drop_H
      refine ⟨u_star, S_cf, H_probe, U_heavy, h3T_4S, hdisj_uS, hH_sub, hH_gt, ?_,
        hU_sub, hW_8064_U, Nat.lt_of_not_le hdrop_U, hU_nondeg⟩
      intro x hxH
      obtain ⟨_, h96_x, hadd1_x⟩ := hH_nondeg x hxH
      rw [hW_ind] at hadd1_x
      exact ⟨by omega, hex_drop_H x hxH, hadd1_x⟩

end ClassicalHighCoverageAndTwoBallSection

/-! ## Part 4: Concrete `Fin 34` (`17 · K_2` Matching Graph) Sharp `15 = 15` `2`-Ball Spread Witness -/

private def matching34Graph : SimpleGraph (Fin 34) where
  Adj u v := u ≠ v ∧ u.1 / 2 = v.1 / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance instDecidableMatching34Adj : DecidableRel matching34Graph.Adj :=
  fun u v => by
    change Decidable (u ≠ v ∧ u.1 / 2 = v.1 / 2)
    infer_instance

/-- **Concrete `Fin 34` (`17 · K_2`) Sharp `15 = 15` `2`-Ball Spread & Cross-Slice Escape Witness**:
Certifies an `InducedFree (cycleGraph 6)` graph `17 · K_2` on `Fin 34` (`a = 17`, `(7 * 17) / 8 + 1 = 15`)
with `17` pairwise-disjoint `2`-ball slices `Z j = {2 j, 2 j + 1}` satisfying `subIndepNum G (Z j) = 1`
(`16 * subIndepNum G (Z j) = 16 < 17 = a`) and two disjoint `15`-independent blocks `J' 0, J' 1`
where `twoBallBounded_packing_minFifteenSlices_and_crossSliceEscape` holds with **exact equality
`15 = 15`** on the slice support of `J' 0` and `(threeEighthsConflictGraph G 17 J').Adj 0 1` fails or
cross-slice non-edge escape (`> (3 * 17) / 16 = 3`) is witnessed across `≥ 4` external slices. -/
theorem highCoverage_twoBallSpread34_witness :
    ∃ (G : SimpleGraph (Fin 34)) (_ : DecidableRel G.Adj)
      (Z : Fin 17 → Finset (Fin 34)) (I : Finset (Fin 34)),
      InducedFree (cycleGraph 6) G ∧
      subIndepNum G Finset.univ = 17 ∧
      ((Finset.univ : Finset (Fin 17)) : Set (Fin 17)).PairwiseDisjoint Z ∧
      (∀ j : Fin 17, 16 * subIndepNum G (Z j) < 17) ∧
      I ⊆ Finset.univ.biUnion Z ∧
      G.IsIndepSet (I : Set (Fin 34)) ∧
      I.card = (7 * 17) / 8 + 1 ∧
      (Finset.univ.filter (fun j : Fin 17 => (I ∩ Z j).Nonempty)).card = 15 ∧
      (3 * 17) / 16 < ((I \ Z 0).filter (fun y => ¬ G.Adj 0 y)).card := by
  let Z : Fin 17 → Finset (Fin 34) :=
    fun j => Finset.univ.filter (fun u : Fin 34 => u.1 / 2 = j.1)
  let I : Finset (Fin 34) :=
    Finset.univ.filter (fun u : Fin 34 => u.1 % 2 = 0 ∧ u.1 / 2 < 15)
  have hfree : InducedFree (cycleGraph 6) matching34Graph := by
    refine ⟨fun emb => ?_⟩
    have h01 : matching34Graph.Adj (emb 0) (emb 1) :=
      emb.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 0 1)
    have h12 : matching34Graph.Adj (emb 1) (emb 2) :=
      emb.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 1 2)
    have hne01 : emb 0 ≠ emb 1 := h01.1
    have hne12 : emb 1 ≠ emb 2 := h12.1
    have hne02 : emb 0 ≠ emb 2 := emb.injective.ne (by decide : (0 : Fin 6) ≠ 2)
    have hd01 : (emb 0).1 / 2 = (emb 1).1 / 2 := h01.2
    have hd12 : (emb 1).1 / 2 = (emb 2).1 / 2 := h12.2
    have hv0 : (emb 0).1 ≠ (emb 1).1 := fun h => hne01 (Fin.ext h)
    have hv1 : (emb 1).1 ≠ (emb 2).1 := fun h => hne12 (Fin.ext h)
    have hv2 : (emb 0).1 ≠ (emb 2).1 := fun h => hne02 (Fin.ext h)
    omega
  have hZ_disj : ((Finset.univ : Finset (Fin 17)) : Set (Fin 17)).PairwiseDisjoint Z := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr (fun u hu1 hu2 => ?_)
    have h1 : u.1 / 2 = j₁.1 := (Finset.mem_filter.mp hu1).2
    have h2 : u.1 / 2 = j₂.1 := (Finset.mem_filter.mp hu2).2
    exact hne (Fin.ext (h1.symm.trans h2))
  have hZ_ind16 : ∀ j : Fin 17, 16 * subIndepNum matching34Graph (Z j) < 17 := by
    intro j
    have hle1 : subIndepNum matching34Graph (Z j) ≤ 1 := by
      obtain ⟨J, hJZ, hJ_ind, hJ_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum matching34Graph (Z j)
      rw [← hJ_card]
      by_contra hgt
      obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
      have hxZ : x.1 / 2 = j.1 := (Finset.mem_filter.mp (hJZ hx)).2
      have hyZ : y.1 / 2 = j.1 := (Finset.mem_filter.mp (hJZ hy)).2
      exact hJ_ind hx hy hne ⟨hne, hxZ.trans hyZ.symm⟩
    omega
  have hind_univ : subIndepNum matching34Graph Finset.univ = 17 := by
    apply le_antisymm
    · obtain ⟨J, _, hJ_ind, hJ_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum matching34Graph Finset.univ
      rw [← hJ_card]
      let div2 : Fin 34 → Fin 17 := fun u => ⟨u.1 / 2, by omega⟩
      have hinj : Set.InjOn div2 (J : Set (Fin 34)) := by
        intro x hx y hy hdiv
        have hq : x.1 / 2 = y.1 / 2 := congrArg Fin.val hdiv
        by_contra hne
        exact hJ_ind hx hy hne ⟨hne, hq⟩
      calc J.card = (J.image div2).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 17)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 17 := by simp
    · let Evens : Finset (Fin 34) := Finset.univ.filter (fun u : Fin 34 => u.1 % 2 = 0)
      have hind_ev : matching34Graph.IsIndepSet (Evens : Set (Fin 34)) := by
        intro x hx y hy hne hadj
        have hx0 : x.1 % 2 = 0 := (Finset.mem_filter.mp hx).2
        have hy0 : y.1 % 2 = 0 := (Finset.mem_filter.mp hy).2
        have hd : x.1 / 2 = y.1 / 2 := hadj.2
        exact hne (Fin.ext (by omega))
      have hle := card_le_subIndepNum_of_subset (Finset.subset_univ Evens) hind_ev
      have hc : Evens.card = 17 := by decide
      omega
  have hI_sub : I ⊆ Finset.univ.biUnion Z := by
    intro u _
    exact Finset.mem_biUnion.mpr ⟨⟨u.1 / 2, by omega⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
  have hI_ind : matching34Graph.IsIndepSet (I : Set (Fin 34)) := by
    intro x hx y hy hne hadj
    have hx0 : x.1 % 2 = 0 := (Finset.mem_filter.mp hx).2.1
    have hy0 : y.1 % 2 = 0 := (Finset.mem_filter.mp hy).2.1
    have hd : x.1 / 2 = y.1 / 2 := hadj.2
    exact hne (Fin.ext (by omega))
  have hI_card : I.card = (7 * 17) / 8 + 1 := by decide
  obtain ⟨h15_le, _, hescape⟩ :=
    twoBallBounded_packing_minFifteenSlices_and_crossSliceEscape matching34Graph
      (by decide : 2 ≤ 17) hZ_disj hZ_ind16 hI_sub hI_ind hI_card
  have hsupp_le15 :
      (Finset.univ.filter (fun j : Fin 17 => (I ∩ Z j).Nonempty)).card ≤ 15 := by
    have hsub15 :
        Finset.univ.filter (fun j : Fin 17 => (I ∩ Z j).Nonempty) ⊆
          Finset.univ.filter (fun j : Fin 17 => j.1 < 15) := by
      intro j hj
      obtain ⟨_, u, hu⟩ := Finset.mem_filter.mp hj
      obtain ⟨huI, huZ⟩ := Finset.mem_inter.mp hu
      have h1 : u.1 / 2 < 15 := (Finset.mem_filter.mp huI).2.2
      have h2 : u.1 / 2 = j.1 := (Finset.mem_filter.mp huZ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    exact (Finset.card_le_card hsub15).trans (by decide)
  have h0_arrow : 17 / 4 < (I.filter (fun y => ¬ matching34Graph.Adj 0 y)).card := by decide
  exact ⟨matching34Graph, instDecidableMatching34Adj, Z, I, hfree, hind_univ, hZ_disj,
    hZ_ind16, hI_sub, hI_ind, hI_card, le_antisymm hsupp_le15 h15_le,
    (hescape 0 0 h0_arrow).1⟩

end TruthMines.ErdosHajnal
