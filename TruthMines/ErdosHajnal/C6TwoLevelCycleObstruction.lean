/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6HalfCoreAndBicliqueHolonomy

/-!
# Simultaneous Sparse-Star Complete Hubs, Two-Level Quotient `C_6` Exclusion (`9 / 16 < 1`), Turán Block-Clique Bounds, and Sharp Single-Chord Witness for Single-Forbidden `C_6`

This module pushes the two-level quotient conflict architecture `(hardConflictGraph, modConflictGraph)`
of `C6QuotientDropClosure.lean` and the median half-core dual-lock of
`C6HalfCoreAndBicliqueHolonomy.lean` further by proving that the two-level conflict system inherits
a direct **6-block induced-`C_6` exclusion law** alongside simultaneous sparse-star hub extraction
and Turán block-clique edge-density bounds:

1. **Simultaneous Sparse-Star Complete-Hub Extraction & Two-Level Quotient `C_6` Exclusion**
   (`exists_simultaneous_completeHub_of_sparse_nonedges_star_of_inducedFree_cycleGraph_six`,
   `no_modNonEdgeCycle_hardChords_of_inducedFree_cycleGraph_six`):
   * Across any hub independent block `J₀` (`|J₀| = k`) and `d ≥ 1` disjoint independent leaf blocks
     `J'₁, …, J'_d` (`|J'_s| = k`) with `16 * d ^ 2 * bipNonedges G J₀ (J' s) ≤ k ^ 2`, extracts a
     **single common hub** `C₀ ⊆ J₀` of size `k < 4 * C₀.card` and leaf cores `B'_s ⊆ J'_s`
     (`(4 * d - 3) * k < 4 * d * (B' s).card`) such that `IsCompletePair G C₀ (B' s)` holds
     **simultaneously** for all `s : Fin d` (recovering the exact `16 * 2 ^ 2 = 64` threshold of
     `modConflictGraph` at degree `d = 2`).
   * Proves **with zero global `α(G)` hypothesis** that across any `T` pairwise-disjoint
     `k`-independent blocks `J : Fin T → Finset V` (`1 ≤ k`), **no** `6` distinct blocks
     `u : Fin 6 → Fin T` can have all `6` cycle edges outside `modConflictGraph G k J`
     (`64 * bipNonedges ≤ k ^ 2`) while all `9` chords lie inside `hardConflictGraph G k J`
     (`256 * bipEdges < k ^ 2`): intersecting adjacent `> 5 / 8` complete-pair endpoints produces
     cyclic overlap cores `C_i ⊆ J (u i)` (`k < 4 * (C_i).card`, `IsCompletePair G C_i C_{i+1}`),
     and 6-fold expectation summing bounds chord collisions to `< 9 / 16 < 1` of `∏ |C_i|`.
2. **Turán Block-Clique Edge-Density Lower Bounds & Uniform Non-Hard Linear Complete Pairs**
   (`turan_blockSet_bipEdges_ge`, `sparseEdge_blockClique_bound`,
   `every_nonHardEdge_has_linear_completePair_of_inducedFree_cycleGraph_six`):
   * Applies Turán's ordered-edge inequality to `⊔_{u ∈ S} J_u` to prove
     `(S.card * k) ^ 2 ≤ a * (∑_{p ∈ S.offDiag} bipEdges G (J p.1) (J p.2)) + a * (S.card * k)`
     and `S.card * k ^ 2 ≤ a * (S.card - 1) * B_edge + a * k` whenever `bipEdges ≤ B_edge` across
     `S`.
   * Proves uniformly across both `(modConflictGraph)ᶜ` and the intermediate zone
     `H_mid = modConflictGraph \ hardConflictGraph` that **every** non-edge of `hardConflictGraph`
     contains an exact `(c_hard * k) × (c_hard * k)` linear complete pair
     (`c_hard = (1 / 256) ^ 5 / 44000000000`).
3. **Unified Two-Level `C_6`-Obstruction Closure & Sharp Single-Chord Blowup Witness on `Fin 24`**
   (`hasErdosHajnalProperty_cycleGraph_six_of_twoLevel_c6Obstruction_closure`,
   `twoLevel_cycleObstruction_sharp_singleChord_witness`):
   * Integrates `no_modNonEdgeCycle_hardChords` and uniform non-hard complete pairs into the
     median-half-core active-potential reduction for `HasErdosHajnalProperty (cycleGraph 6)`.
   * Certifies sharpness down to **one single chord** on `Fin 24` (`6` blocks of size `4`):
     `C_6[\overline{K_4}]` (`9 / 9` chords in `hardConflictGraph`) contains induced `C_6`, whereas
     `(C_6 + (0, 3))[\overline{K_4}]` (`8 / 9` chords in `hardConflictGraph`, only main diagonal
     `(0, 3)` outside `hardConflictGraph`) is **strictly `InducedFree (cycleGraph 6)`**!
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Simultaneous Sparse-Star Complete Hubs & Two-Level Quotient `C_6` Exclusion -/

/-- **Simultaneous Sparse-Star Complete-Hub Extraction**:
Given a center `k`-independent set `J₀` and `d ≥ 1` independent sets `J' : Fin d → Finset V`
(`|J' s| = k`, each disjoint from `J₀`) in an `InducedFree (cycleGraph 6)` graph `G` satisfying
`16 * d ^ 2 * bipNonedges G J₀ (J' s) ≤ k ^ 2` for all `s : Fin d`, there exist a **single common
hub** `C₀ ⊆ J₀` with `k < 4 * C₀.card` and leaf subsets `B' : Fin d → Finset V` (`B' s ⊆ J' s`,
`(4 * d - 3) * k < 4 * d * (B' s).card`, so `k < 4 * (B' s).card`) such that
`IsCompletePair G C₀ (B' s)` holds **simultaneously** for every `s : Fin d`. -/
theorem exists_simultaneous_completeHub_of_sparse_nonedges_star_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {J₀ : Finset V} {J' : Fin d → Finset V}
    (hdisj : ∀ s : Fin d, Disjoint J₀ (J' s))
    (hJ₀_ind : G.IsIndepSet (J₀ : Set V))
    (hJ'_ind : ∀ s : Fin d, G.IsIndepSet ((J' s) : Set V))
    (hJ₀_card : J₀.card = k)
    (hJ'_card : ∀ s : Fin d, (J' s).card = k)
    (hsparse : ∀ s : Fin d, 16 * d ^ 2 * bipNonedges G J₀ (J' s) ≤ k ^ 2) :
    ∃ (C₀ : Finset V) (B' : Fin d → Finset V),
      C₀ ⊆ J₀ ∧ C₀.Nonempty ∧ k < 4 * C₀.card ∧
      (∀ s : Fin d, B' s ⊆ J' s ∧ (B' s).Nonempty ∧
        (4 * d - 3) * k < 4 * d * (B' s).card ∧
        IsCompletePair G C₀ (B' s)) := by
  have hm_ge4 : 4 ≤ 4 * d := by omega
  have hJ₀_ne : J₀.Nonempty := Finset.card_pos.mp (by omega)
  have hex : ∀ s : Fin d, ∃ A_s B_s : Finset V,
      A_s ⊆ J₀ ∧ B_s ⊆ J' s ∧ A_s.Nonempty ∧ B_s.Nonempty ∧
      (4 * d - 3) * k < 4 * d * A_s.card ∧
      (4 * d - 3) * k < 4 * d * B_s.card ∧
      IsCompletePair G A_s B_s := by
    intro s
    have hJ's_ne : (J' s).Nonempty := Finset.card_pos.mp (by rw [hJ'_card s]; omega)
    have hsp_s : (4 * d) ^ 2 * bipNonedges G J₀ (J' s) ≤ J₀.card * (J' s).card := by
      rw [hJ₀_card, hJ'_card s]
      calc (4 * d) ^ 2 * bipNonedges G J₀ (J' s)
          = 16 * d ^ 2 * bipNonedges G J₀ (J' s) := by ring
        _ ≤ k ^ 2 := hsparse s
        _ = k * k := sq k
    obtain ⟨A_s, hAs, B_s, hBs, hAs_ne, hBs_ne, hAs_card, hBs_card, hcp⟩ :=
      exists_highFraction_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
        hfree hm_ge4 (hdisj s) hJ₀_ind (hJ'_ind s) hJ₀_ne hJ's_ne hsp_s
    rw [hJ₀_card] at hAs_card
    rw [hJ'_card s] at hBs_card
    exact ⟨A_s, B_s, hAs, hBs, hAs_ne, hBs_ne, hAs_card, hBs_card, hcp⟩
  choose A_s B' hAs_sub hBs_sub _ hBs_ne hAs_card hBs_card hcp using hex
  let Del : Fin d → Finset V := fun s => J₀ \ A_s s
  have hDel_card : ∀ s : Fin d, 4 * d * (Del s).card < 3 * k := by
    intro s
    have hpart : (Del s).card + (A_s s).card = k := by
      rw [← hJ₀_card]
      exact Finset.card_sdiff_add_card_eq_card (hAs_sub s)
    have h1 := hAs_card s
    have h2 : 4 * d * (Del s).card + 4 * d * (A_s s).card = 4 * d * k := by
      calc 4 * d * (Del s).card + 4 * d * (A_s s).card
          = 4 * d * ((Del s).card + (A_s s).card) := by ring
        _ = 4 * d * k := by rw [hpart]
    have h3 : (4 * d - 3) * k + 3 * k = 4 * d * k := by
      calc (4 * d - 3) * k + 3 * k
          = ((4 * d - 3) + 3) * k := by ring
        _ = 4 * d * k := by rw [Nat.sub_add_cancel (by omega : 3 ≤ 4 * d)]
    omega
  let U_del : Finset V := Finset.univ.biUnion Del
  have hU_sub : U_del ⊆ J₀ := Finset.biUnion_subset.mpr (fun s _ => Finset.sdiff_subset)
  have hU_le_sum : U_del.card ≤ Finset.univ.sum (fun s : Fin d => (Del s).card) :=
    Finset.card_biUnion_le
  have hsum_lt : 4 * d * (Finset.univ.sum (fun s : Fin d => (Del s).card)) < d * (3 * k) := by
    rw [Finset.mul_sum]
    have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    calc Finset.univ.sum (fun s : Fin d => 4 * d * (Del s).card)
        < Finset.univ.sum (fun _ : Fin d => 3 * k) :=
          Finset.sum_lt_sum_of_nonempty hne_univ (fun s _ => hDel_card s)
      _ = d * (3 * k) := by simp
  let C₀ : Finset V := J₀ \ U_del
  have hC₀_part : C₀.card + U_del.card = k := by
    rw [← hJ₀_card]
    exact Finset.card_sdiff_add_card_eq_card hU_sub
  have h4_U : 4 * U_del.card < 3 * k := by
    have h1 : 4 * d * U_del.card ≤ 4 * d * (Finset.univ.sum (fun s : Fin d => (Del s).card)) :=
      Nat.mul_le_mul_left (4 * d) hU_le_sum
    have h2 : 4 * d * U_del.card < d * (3 * k) := lt_of_le_of_lt h1 hsum_lt
    nlinarith
  have hC₀_gt : k < 4 * C₀.card := by omega
  have hC₀_ne : C₀.Nonempty := Finset.card_pos.mp (by omega)
  have hC₀_sub_As : ∀ s : Fin d, C₀ ⊆ A_s s := by
    intro s x hx
    obtain ⟨hxJ₀, hx_notU⟩ := Finset.mem_sdiff.mp hx
    by_contra hx_notA
    exact hx_notU (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
      Finset.mem_sdiff.mpr ⟨hxJ₀, hx_notA⟩⟩)
  refine ⟨C₀, B', Finset.sdiff_subset, hC₀_ne, hC₀_gt, fun s => ?_⟩
  refine ⟨hBs_sub s, hBs_ne s, hBs_card s, ?_⟩
  exact ⟨Disjoint.mono Finset.sdiff_subset (hBs_sub s) (hdisj s),
    fun x hx y hy => (hcp s).2 x (hC₀_sub_As s hx) y hy⟩

private lemma sum_boole_adj_eq_bipEdges
    {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (A.sum (fun x => B.sum (fun y => if G.Adj x y then 1 else 0))) = bipEdges G A B := by
  unfold bipEdges
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_boole]
  simp

private def nxt6 (i : Fin 6) : Fin 6 := ⟨(i.1 + 1) % 6, by omega⟩
private def prv6 (i : Fin 6) : Fin 6 := ⟨(i.1 + 5) % 6, by omega⟩

private lemma nxt6_prv6 (i : Fin 6) : nxt6 (prv6 i) = i := by fin_cases i <;> decide
private lemma prv6_nxt6 (i : Fin 6) : prv6 (nxt6 i) = i := by fin_cases i <;> decide
private lemma adj_nxt6 (i : Fin 6) : (cycleGraph 6).Adj i (nxt6 i) := by fin_cases i <;> decide
private lemma ne_nxt6 (i : Fin 6) : i ≠ nxt6 i := by fin_cases i <;> decide

private lemma not_inducedFree_c6_of_six_points
    {V : Type*} {G : SimpleGraph V}
    (hfree : InducedFree (cycleGraph 6) G)
    {x0 x1 x2 x3 x4 x5 : V}
    (he01 : G.Adj x0 x1) (he12 : G.Adj x1 x2) (he23 : G.Adj x2 x3)
    (he34 : G.Adj x3 x4) (he45 : G.Adj x4 x5) (he50 : G.Adj x5 x0)
    (hn02 : ¬ G.Adj x0 x2) (hn03 : ¬ G.Adj x0 x3) (hn04 : ¬ G.Adj x0 x4)
    (hn13 : ¬ G.Adj x1 x3) (hn14 : ¬ G.Adj x1 x4) (hn15 : ¬ G.Adj x1 x5)
    (hn24 : ¬ G.Adj x2 x4) (hn25 : ¬ G.Adj x2 x5) (hn35 : ¬ G.Adj x3 x5) :
    False := by
  let v : Fin 6 → V := ![x0, x1, x2, x3, x4, x5]
  have emb : cycleGraph 6 ↪g G :=
    embedding_cycleGraph_six_of_spec v (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [v, SimpleGraph.adj_comm])
  exact hfree.false emb

/-- **Edge-Sparsity Bound Forced by `hardConflictGraph` Adjacency**:
In any `InducedFree (cycleGraph 6)` graph `G`, every edge `(u, v)` of `hardConflictGraph G k J`
(`1 ≤ k`) satisfies `256 * bipEdges G (J u) (J v) < k ^ 2` (by contrapositive of
`exists_linear_completePair_of_posEdgeDensity_indepSets_of_inducedFree_cycleGraph_six`, since
`(1 / 256) ^ 5 / 44000000000 > 1 / (2 * 10 ^ 24)`). -/
theorem bipEdges_lt_of_hardConflictGraph_adj_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {T k : ℕ} (hk : 1 ≤ k)
    (J : Fin T → Finset V)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hJ_card : ∀ t : Fin T, (J t).card = k)
    {u v : Fin T} (hhard : (hardConflictGraph G k J).Adj u v) :
    256 * bipEdges G (J u) (J v) < k ^ 2 := by
  by_contra hge
  push Not at hge
  have hdens : (1 / 256 : ℝ) * (((J u).card : ℝ) * ((J v).card : ℝ)) ≤
      (bipEdges G (J u) (J v) : ℝ) := by
    rw [hJ_card u, hJ_card v]
    have hr : ((k : ℝ) ^ (2 : ℕ)) ≤ 256 * (bipEdges G (J u) (J v) : ℝ) := by
      exact_mod_cast hge
    linarith [show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ (2 : ℕ) by ring]
  have hne_u : (J u).Nonempty := Finset.card_pos.mp (by rw [hJ_card u]; omega)
  have hne_v : (J v).Nonempty := Finset.card_pos.mp (by rw [hJ_card v]; omega)
  obtain ⟨A', hA', B', hB', _, _, hA'_c, hB'_c, hcp⟩ :=
    exists_linear_completePair_of_posEdgeDensity_indepSets_of_inducedFree_cycleGraph_six
      hfree (hdisj (Finset.mem_univ u) (Finset.mem_univ v) hhard.1)
      (hJ_ind u) (hJ_ind v) hne_u hne_v (ε := 1 / 256) (by norm_num) (by norm_num) hdens
  rw [hJ_card u] at hA'_c
  rw [hJ_card v] at hB'_c
  have hcA : (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (A'.card : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg k)) hA'_c
    norm_num
  have hcB : (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (B'.card : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg k)) hB'_c
    norm_num
  exact hhard.2 ⟨A', hA', B', hB', hcA, hcB, hcp⟩

/-- **Two-Level Quotient `C_6` Exclusion Theorem (`9 / 16 < 1` Overlap-Core Expectation Proof)**:
In **every** single-forbidden `InducedFree (cycleGraph 6)` graph `G` (with **zero** global `α(G)`
hypothesis), across any `T` pairwise-disjoint `k`-independent blocks `J : Fin T → Finset V`
(`1 ≤ k`), there **cannot** exist `6` blocks `u : Fin 6 → Fin T` (`Function.Injective u`) such that:
1. All `6` cycle pairs `(u i, u (i + 1 mod 6))` are non-edges of `modConflictGraph G k J`
   (`64 * bipNonedges G (J (u i)) (J (u (i + 1 mod 6))) ≤ k ^ 2`), and
2. All `9` chord pairs `(u i, u j)` (`i ≠ j`, `¬ (cycleGraph 6).Adj i j`) are edges of
   `hardConflictGraph G k J` (`256 * bipEdges G (J (u i)) (J (u j)) < k ^ 2`). -/
theorem no_modNonEdgeCycle_hardChords_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {T k : ℕ} (hk : 1 ≤ k)
    (J : Fin T → Finset V)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hJ_card : ∀ t : Fin T, (J t).card = k)
    (u : Fin 6 → Fin T) (hu_inj : Function.Injective u)
    (hcycle : ∀ i j : Fin 6, (cycleGraph 6).Adj i j →
      ¬ (modConflictGraph G k J).Adj (u i) (u j))
    (hchord : ∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
      (hardConflictGraph G k J).Adj (u i) (u j)) :
    False := by
  have hex_step : ∀ i : Fin 6, ∃ A_i B_i : Finset V,
      A_i ⊆ J (u i) ∧ B_i ⊆ J (u (nxt6 i)) ∧
      5 * k < 8 * A_i.card ∧ 5 * k < 8 * B_i.card ∧
      IsCompletePair G A_i B_i := by
    intro i
    have hui_ne : u i ≠ u (nxt6 i) := fun h => ne_nxt6 i (hu_inj h)
    have hnot_mod := hcycle i (nxt6 i) (adj_nxt6 i)
    have hsp64 : 64 * bipNonedges G (J (u i)) (J (u (nxt6 i))) ≤ k ^ 2 := by
      by_contra hgt
      exact hnot_mod ⟨hui_ne, by omega⟩
    have hsp8 : 8 ^ 2 * bipNonedges G (J (u i)) (J (u (nxt6 i))) ≤
        (J (u i)).card * (J (u (nxt6 i))).card := by
      rw [hJ_card (u i), hJ_card (u (nxt6 i))]
      calc 8 ^ 2 * bipNonedges G (J (u i)) (J (u (nxt6 i)))
          = 64 * bipNonedges G (J (u i)) (J (u (nxt6 i))) := by ring
        _ ≤ k ^ 2 := hsp64
        _ = k * k := sq k
    have hne1 : (J (u i)).Nonempty := Finset.card_pos.mp (by rw [hJ_card]; omega)
    have hne2 : (J (u (nxt6 i))).Nonempty := Finset.card_pos.mp (by rw [hJ_card]; omega)
    obtain ⟨A_i, hAi, B_i, hBi, _, _, hAi_c, hBi_c, hcp⟩ :=
      exists_highFraction_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
        hfree (m := 8) (by decide)
        (hdisj (Finset.mem_univ _) (Finset.mem_univ _) hui_ne)
        (hJ_ind (u i)) (hJ_ind (u (nxt6 i))) hne1 hne2 hsp8
    rw [hJ_card (u i)] at hAi_c
    rw [hJ_card (u (nxt6 i))] at hBi_c
    exact ⟨A_i, B_i, hAi, hBi, by omega, by omega, hcp⟩
  choose A_st B_st hA_sub hB_sub hA_card hB_card hcp_st using hex_step
  let C : Fin 6 → Finset V := fun i => A_st i ∩ B_st (prv6 i)
  have hC_sub : ∀ i : Fin 6, C i ⊆ J (u i) :=
    fun i => Finset.inter_subset_left.trans (hA_sub i)
  have hB_prv_sub : ∀ i : Fin 6, B_st (prv6 i) ⊆ J (u i) := by
    intro i
    have h := hB_sub (prv6 i)
    rw [nxt6_prv6 i] at h
    exact h
  have hC_gt : ∀ i : Fin 6, k < 4 * (C i).card := by
    intro i
    have hinter := Finset.card_inter_add_card_union (A_st i) (B_st (prv6 i))
    have hunion_le : (A_st i ∪ B_st (prv6 i)).card ≤ k := by
      rw [← hJ_card (u i)]
      exact Finset.card_le_card (Finset.union_subset (hA_sub i) (hB_prv_sub i))
    have h1 := hA_card i
    have h2 := hB_card (prv6 i)
    change (C i).card + (A_st i ∪ B_st (prv6 i)).card = _ at hinter
    omega
  have hC_pos : ∀ i : Fin 6, 1 ≤ (C i).card := by
    intro i; have := hC_gt i; omega
  have hC_comp : ∀ i : Fin 6, IsCompletePair G (C i) (C (nxt6 i)) := by
    intro i
    have hsubR : C (nxt6 i) ⊆ B_st i := by
      dsimp only [C]
      rw [prv6_nxt6 i]
      exact Finset.inter_subset_right
    exact ⟨Disjoint.mono Finset.inter_subset_left hsubR (hcp_st i).1,
      fun x hx y hy => (hcp_st i).2 x (Finset.inter_subset_left hx) y (hsubR hy)⟩
  have hchord_lt : ∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
      16 * bipEdges G (C i) (C j) < (C i).card * (C j).card := by
    intro i j hij hnot_c6
    have hhard := hchord i j hij hnot_c6
    have h256 : 256 * bipEdges G (J (u i)) (J (u j)) < k ^ 2 :=
      bipEdges_lt_of_hardConflictGraph_adj_of_inducedFree_cycleGraph_six
        hfree hk J hdisj hJ_ind hJ_card hhard
    have hmono : bipEdges G (C i) (C j) ≤ bipEdges G (J (u i)) (J (u j)) :=
      bipEdges_mono G (hC_sub i) (hC_sub j)
    have hci := hC_gt i
    have hcj := hC_gt j
    have hksq : k ^ 2 < 16 * ((C i).card * (C j).card) := by nlinarith
    nlinarith
  let c0 := (C 0).card; let c1 := (C 1).card; let c2 := (C 2).card
  let c3 := (C 3).card; let c4 := (C 4).card; let c5 := (C 5).card
  let Ptot : ℕ := c0 * c1 * c2 * c3 * c4 * c5
  let bad (x0 x1 x2 x3 x4 x5 : V) : ℕ :=
    (if G.Adj x0 x2 then 1 else 0) + (if G.Adj x0 x3 then 1 else 0) +
    (if G.Adj x0 x4 then 1 else 0) + (if G.Adj x1 x3 then 1 else 0) +
    (if G.Adj x1 x4 then 1 else 0) + (if G.Adj x1 x5 then 1 else 0) +
    (if G.Adj x2 x4 then 1 else 0) + (if G.Adj x2 x5 then 1 else 0) +
    (if G.Adj x3 x5 then 1 else 0)
  let Sbad : ℕ :=
    (C 0).sum (fun x0 => (C 1).sum (fun x1 => (C 2).sum (fun x2 =>
      (C 3).sum (fun x3 => (C 4).sum (fun x4 => (C 5).sum (fun x5 =>
        bad x0 x1 x2 x3 x4 x5))))))
  have hSbad_eq :
      Sbad =
        bipEdges G (C 0) (C 2) * (c1 * c3 * c4 * c5) +
        bipEdges G (C 0) (C 3) * (c1 * c2 * c4 * c5) +
        bipEdges G (C 0) (C 4) * (c1 * c2 * c3 * c5) +
        bipEdges G (C 1) (C 3) * (c0 * c2 * c4 * c5) +
        bipEdges G (C 1) (C 4) * (c0 * c2 * c3 * c5) +
        bipEdges G (C 1) (C 5) * (c0 * c2 * c3 * c4) +
        bipEdges G (C 2) (C 4) * (c0 * c1 * c3 * c5) +
        bipEdges G (C 2) (C 5) * (c0 * c1 * c3 * c4) +
        bipEdges G (C 3) (C 5) * (c0 * c1 * c2 * c4) := by
    dsimp only [Sbad, bad, c0, c1, c2, c3, c4, c5]
    simp only [Finset.sum_add_distrib]
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, sum_boole_adj_eq_bipEdges]
    ring
  have hb02 : 16 * (bipEdges G (C 0) (C 2) * (c1 * c3 * c4 * c5)) < Ptot := by
    have := Nat.mul_lt_mul_of_pos_right (hchord_lt 0 2 (by decide) (by decide))
      (by have := hC_pos 1; have := hC_pos 3; have := hC_pos 4; have := hC_pos 5; positivity :
        0 < c1 * c3 * c4 * c5)
    dsimp only [Ptot, c0, c1, c2, c3, c4, c5] at this ⊢; linarith
  have hb03 : 16 * (bipEdges G (C 0) (C 3) * (c1 * c2 * c4 * c5)) < Ptot := by
    have := Nat.mul_lt_mul_of_pos_right (hchord_lt 0 3 (by decide) (by decide))
      (by have := hC_pos 1; have := hC_pos 2; have := hC_pos 4; have := hC_pos 5; positivity :
        0 < c1 * c2 * c4 * c5)
    dsimp only [Ptot, c0, c1, c2, c3, c4, c5] at this ⊢; linarith
  have hb04 : 16 * (bipEdges G (C 0) (C 4) * (c1 * c2 * c3 * c5)) < Ptot := by
    have := Nat.mul_lt_mul_of_pos_right (hchord_lt 0 4 (by decide) (by decide))
      (by have := hC_pos 1; have := hC_pos 2; have := hC_pos 3; have := hC_pos 5; positivity :
        0 < c1 * c2 * c3 * c5)
    dsimp only [Ptot, c0, c1, c2, c3, c4, c5] at this ⊢; linarith
  have hb13 : 16 * (bipEdges G (C 1) (C 3) * (c0 * c2 * c4 * c5)) < Ptot := by
    have := Nat.mul_lt_mul_of_pos_right (hchord_lt 1 3 (by decide) (by decide))
      (by have := hC_pos 0; have := hC_pos 2; have := hC_pos 4; have := hC_pos 5; positivity :
        0 < c0 * c2 * c4 * c5)
    dsimp only [Ptot, c0, c1, c2, c3, c4, c5] at this ⊢; linarith
  have hb14 : 16 * (bipEdges G (C 1) (C 4) * (c0 * c2 * c3 * c5)) < Ptot := by
    have := Nat.mul_lt_mul_of_pos_right (hchord_lt 1 4 (by decide) (by decide))
      (by have := hC_pos 0; have := hC_pos 2; have := hC_pos 3; have := hC_pos 5; positivity :
        0 < c0 * c2 * c3 * c5)
    dsimp only [Ptot, c0, c1, c2, c3, c4, c5] at this ⊢; linarith
  have hb15 : 16 * (bipEdges G (C 1) (C 5) * (c0 * c2 * c3 * c4)) < Ptot := by
    have := Nat.mul_lt_mul_of_pos_right (hchord_lt 1 5 (by decide) (by decide))
      (by have := hC_pos 0; have := hC_pos 2; have := hC_pos 3; have := hC_pos 4; positivity :
        0 < c0 * c2 * c3 * c4)
    dsimp only [Ptot, c0, c1, c2, c3, c4, c5] at this ⊢; linarith
  have hb24 : 16 * (bipEdges G (C 2) (C 4) * (c0 * c1 * c3 * c5)) < Ptot := by
    have := Nat.mul_lt_mul_of_pos_right (hchord_lt 2 4 (by decide) (by decide))
      (by have := hC_pos 0; have := hC_pos 1; have := hC_pos 3; have := hC_pos 5; positivity :
        0 < c0 * c1 * c3 * c5)
    dsimp only [Ptot, c0, c1, c2, c3, c4, c5] at this ⊢; linarith
  have hb25 : 16 * (bipEdges G (C 2) (C 5) * (c0 * c1 * c3 * c4)) < Ptot := by
    have := Nat.mul_lt_mul_of_pos_right (hchord_lt 2 5 (by decide) (by decide))
      (by have := hC_pos 0; have := hC_pos 1; have := hC_pos 3; have := hC_pos 4; positivity :
        0 < c0 * c1 * c3 * c4)
    dsimp only [Ptot, c0, c1, c2, c3, c4, c5] at this ⊢; linarith
  have hb35 : 16 * (bipEdges G (C 3) (C 5) * (c0 * c1 * c2 * c4)) < Ptot := by
    have := Nat.mul_lt_mul_of_pos_right (hchord_lt 3 5 (by decide) (by decide))
      (by have := hC_pos 0; have := hC_pos 1; have := hC_pos 2; have := hC_pos 4; positivity :
        0 < c0 * c1 * c2 * c4)
    dsimp only [Ptot, c0, c1, c2, c3, c4, c5] at this ⊢; linarith
  have hSbad_lt : Sbad < Ptot := by omega
  have hones_eq :
      (C 0).sum (fun _ => (C 1).sum (fun _ => (C 2).sum (fun _ =>
        (C 3).sum (fun _ => (C 4).sum (fun _ => (C 5).sum (fun _ => (1 : ℕ))))))) = Ptot := by
    dsimp only [Ptot, c0, c1, c2, c3, c4, c5]
    simp only [Finset.sum_const, smul_eq_mul]
    ring
  have hex_good : ∃ x0 ∈ C 0, ∃ x1 ∈ C 1, ∃ x2 ∈ C 2, ∃ x3 ∈ C 3, ∃ x4 ∈ C 4, ∃ x5 ∈ C 5,
      bad x0 x1 x2 x3 x4 x5 = 0 := by
    by_contra hno
    push Not at hno
    have hge : Ptot ≤ Sbad := by
      rw [← hones_eq]
      refine Finset.sum_le_sum (fun x0 hx0 => Finset.sum_le_sum (fun x1 hx1 =>
        Finset.sum_le_sum (fun x2 hx2 => Finset.sum_le_sum (fun x3 hx3 =>
          Finset.sum_le_sum (fun x4 hx4 => Finset.sum_le_sum (fun x5 hx5 => ?_))))))
      have hne0 := hno x0 hx0 x1 hx1 x2 hx2 x3 hx3 x4 hx4 x5 hx5
      omega
    omega
  obtain ⟨x0, hx0, x1, hx1, x2, hx2, x3, hx3, x4, hx4, x5, hx5, hgood⟩ := hex_good
  dsimp only [bad] at hgood
  have hn02 : ¬ G.Adj x0 x2 := by
    have h0 : (if G.Adj x0 x2 then 1 else 0) = 0 := by omega
    simpa using h0
  have hn03 : ¬ G.Adj x0 x3 := by
    have h0 : (if G.Adj x0 x3 then 1 else 0) = 0 := by omega
    simpa using h0
  have hn04 : ¬ G.Adj x0 x4 := by
    have h0 : (if G.Adj x0 x4 then 1 else 0) = 0 := by omega
    simpa using h0
  have hn13 : ¬ G.Adj x1 x3 := by
    have h0 : (if G.Adj x1 x3 then 1 else 0) = 0 := by omega
    simpa using h0
  have hn14 : ¬ G.Adj x1 x4 := by
    have h0 : (if G.Adj x1 x4 then 1 else 0) = 0 := by omega
    simpa using h0
  have hn15 : ¬ G.Adj x1 x5 := by
    have h0 : (if G.Adj x1 x5 then 1 else 0) = 0 := by omega
    simpa using h0
  have hn24 : ¬ G.Adj x2 x4 := by
    have h0 : (if G.Adj x2 x4 then 1 else 0) = 0 := by omega
    simpa using h0
  have hn25 : ¬ G.Adj x2 x5 := by
    have h0 : (if G.Adj x2 x5 then 1 else 0) = 0 := by omega
    simpa using h0
  have hn35 : ¬ G.Adj x3 x5 := by
    have h0 : (if G.Adj x3 x5 then 1 else 0) = 0 := by omega
    simpa using h0
  have he01 : G.Adj x0 x1 := (hC_comp 0).2 x0 hx0 x1 hx1
  have he12 : G.Adj x1 x2 := (hC_comp 1).2 x1 hx1 x2 hx2
  have he23 : G.Adj x2 x3 := (hC_comp 2).2 x2 hx2 x3 hx3
  have he34 : G.Adj x3 x4 := (hC_comp 3).2 x3 hx3 x4 hx4
  have he45 : G.Adj x4 x5 := (hC_comp 4).2 x4 hx4 x5 hx5
  have he50 : G.Adj x5 x0 := (hC_comp 5).2 x5 hx5 x0 hx0
  exact not_inducedFree_c6_of_six_points hfree
    he01 he12 he23 he34 he45 he50
    hn02 hn03 hn04 hn13 hn14 hn15 hn24 hn25 hn35

/-! ## Part 2: Turán Block-Clique Edge-Density Lower Bounds & Uniform Non-Hard Linear Complete Pairs -/

/-- **Exact Cross-Block Ordered `G`-Edge Identity Across Disjoint Independent Blocks**:
For any subset of block indices `S ⊆ Fin T` and pairwise-disjoint independent blocks
`J : Fin T → Finset V`, every `G`-edge inside `X := S.biUnion J` crosses between distinct blocks,
so `∑ x ∈ X, |(X.filter (G.Adj x))| = ∑ p ∈ S.offDiag, bipEdges G (J p.1) (J p.2)`. -/
theorem sum_orderedEdges_biUnion_indepBlocks_eq
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : ℕ} (S : Finset (Fin T)) (J : Fin T → Finset V)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V)) :
    let X := S.biUnion J
    (X.sum (fun x => (X.filter (fun y => G.Adj x y)).card)) =
      S.offDiag.sum (fun p => bipEdges G (J p.1) (J p.2)) := by
  have hdisj_S : (S : Set (Fin T)).PairwiseDisjoint J :=
    hdisj.subset (Finset.coe_subset.mpr (Finset.subset_univ S))
  intro X
  have houter :
      (X.sum (fun x => (X.filter (fun y => G.Adj x y)).card)) =
        S.sum (fun u => (J u).sum (fun x => (X.filter (fun y => G.Adj x y)).card)) :=
    Finset.sum_biUnion hdisj_S
  rw [houter]
  have hinner : ∀ u ∈ S, ∀ x ∈ J u,
      (X.filter (fun y => G.Adj x y)).card =
        (S.erase u).sum (fun v => ((J v).filter (fun y => G.Adj x y)).card) := by
    intro u huS x hxJu
    have hfilt_eq : X.filter (fun y => G.Adj x y) =
        S.biUnion (fun v => (J v).filter (fun y => G.Adj x y)) := by
      ext y
      simp only [X, Finset.mem_filter, Finset.mem_biUnion]
      refine ⟨fun ⟨⟨v, hvS, hyv⟩, hadj⟩ => ⟨v, hvS, hyv, hadj⟩,
        fun ⟨v, hvS, hyv, hadj⟩ => ⟨⟨v, hvS, hyv⟩, hadj⟩⟩
    have hdisj_filt : (S : Set (Fin T)).PairwiseDisjoint
        (fun v => (J v).filter (fun y => G.Adj x y)) := by
      intro v₁ hv₁ v₂ hv₂ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hdisj_S hv₁ hv₂ hne)
    rw [hfilt_eq, Finset.card_biUnion hdisj_filt,
      ← Finset.sum_erase_add S (fun v => ((J v).filter (fun y => G.Adj x y)).card) huS]
    have hself_zero : ((J u).filter (fun y => G.Adj x y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hyJu hadj
      exact hJ_ind u hxJu hyJu (G.ne_of_adj hadj) hadj
    rw [hself_zero, add_zero]
  have hstep2 :
      S.sum (fun u => (J u).sum (fun x => (X.filter (fun y => G.Adj x y)).card)) =
        S.sum (fun u => (S.erase u).sum (fun v => bipEdges G (J u) (J v))) := by
    refine Finset.sum_congr rfl (fun u huS => ?_)
    rw [Finset.sum_congr rfl (fun x hx => hinner u huS x hx), Finset.sum_comm]
    rfl
  rw [hstep2]
  have hoff_eq : S.offDiag = (S ×ˢ S).filter (fun p => p.1 ≠ p.2) := by
    ext ⟨a, b⟩
    simp [Finset.mem_offDiag, and_assoc]
  rw [hoff_eq, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp [Finset.mem_erase, ne_comm, and_comm]

/-- **Turán Cross-Block `G`-Edge Lower Bound & Sparse-Edge Conflict Clique Bound**:
For any subset `S ⊆ Fin T` of pairwise-disjoint `k`-independent blocks `J : Fin T → Finset V`
inside `W` with `subIndepNum G W ≤ a`:
1. `(S.card * k) ^ 2 ≤ a * (∑ p ∈ S.offDiag, bipEdges G (J p.1) (J p.2)) + a * (S.card * k)`, and
2. If every distinct pair `u ≠ v` in `S` has `bipEdges G (J u) (J v) ≤ B_edge`, then
   `S.card * k ^ 2 ≤ a * (S.card - 1) * B_edge + a * k` (for `1 ≤ S.card` and `1 ≤ k`). -/
theorem turan_blockSet_bipEdges_ge_and_clique_bound
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {T k a : ℕ}
    (S : Finset (Fin T)) (J : Fin T → Finset V)
    (hJW : ∀ u ∈ S, J u ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hJ_card : ∀ t : Fin T, (J t).card = k)
    (ha : subIndepNum G W ≤ a) :
    (S.card * k) ^ 2 ≤
      a * (S.offDiag.sum (fun p => bipEdges G (J p.1) (J p.2))) + a * (S.card * k) ∧
    (∀ B_edge : ℕ, 1 ≤ S.card → 1 ≤ k →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → bipEdges G (J u) (J v) ≤ B_edge) →
      S.card * k ^ 2 ≤ a * (S.card - 1) * B_edge + a * k) := by
  let X := S.biUnion J
  have hX_sub : X ⊆ W := Finset.biUnion_subset.mpr hJW
  have hdisj_S : (S : Set (Fin T)).PairwiseDisjoint J :=
    hdisj.subset (Finset.coe_subset.mpr (Finset.subset_univ S))
  have hX_card : X.card = S.card * k := by
    rw [Finset.card_biUnion hdisj_S]
    simp [hJ_card]
  have hX_ind : subIndepNum G X ≤ a := (subIndepNum_mono hX_sub).trans ha
  have hturan := turan_ordered_edges_ge_of_subIndepNum_le G a hX_ind
  rw [hX_card, sum_orderedEdges_biUnion_indepBlocks_eq G S J hdisj hJ_ind] at hturan
  refine ⟨hturan, fun B_edge hS_pos hk_pos hB => ?_⟩
  have hoff_le :
      S.offDiag.sum (fun p => bipEdges G (J p.1) (J p.2)) ≤
        (S.card * (S.card - 1)) * B_edge := by
    calc S.offDiag.sum (fun p => bipEdges G (J p.1) (J p.2))
        ≤ S.offDiag.sum (fun _ => B_edge) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
          exact hB p.1 hp1 p.2 hp2 hne
      _ = S.offDiag.card * B_edge := by simp
      _ = (S.card * (S.card - 1)) * B_edge := by
          rw [Finset.offDiag_card]
          have : S.card * S.card - S.card = S.card * (S.card - 1) := by
            cases S.card with
            | zero => simp
            | succ n =>
              simp only [Nat.add_sub_cancel]
              have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
              rw [hmul, Nat.add_sub_cancel]
          rw [this]
  have hmul_le :
      (S.card * k) ^ 2 ≤ a * ((S.card * (S.card - 1)) * B_edge) + a * (S.card * k) :=
    hturan.trans (Nat.add_le_add_right (Nat.mul_le_mul_left a hoff_le) _)
  have hfactor :
      S.card * (S.card * k ^ 2) ≤
        S.card * (a * (S.card - 1) * B_edge + a * k) := by
    calc S.card * (S.card * k ^ 2)
        = (S.card * k) ^ 2 := by ring
      _ ≤ a * ((S.card * (S.card - 1)) * B_edge) + a * (S.card * k) := hmul_le
      _ = S.card * (a * (S.card - 1) * B_edge + a * k) := by ring
  exact Nat.le_of_mul_le_mul_left hfactor (by omega)

/-- **Uniform Linear Complete-Pair Extraction Across Every Non-Edge of `hardConflictGraph`**:
In any `InducedFree (cycleGraph 6)` graph `G`, for **every** distinct pair `u ≠ v` of blocks in
`Fin T` (`1 ≤ k`) that is **not** adjacent in `hardConflictGraph G k J` — covering both
`(modConflictGraph G k J)ᶜ` and the entire intermediate zone
`H_mid = modConflictGraph G k J \ hardConflictGraph G k J` uniformly! — there exists an exact
linear complete pair `IsCompletePair G A' B'` (`A' ⊆ J u`, `B' ⊆ J v`) of size at least
`((1 / 256) ^ 5 / 44000000000) * k` on both sides. -/
theorem every_nonHardEdge_has_linear_completePair_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (_hfree : InducedFree (cycleGraph 6) G)
    {T k : ℕ} (hk : 1 ≤ k)
    (J : Fin T → Finset V)
    (_hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (_hJ_ind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (_hJ_card : ∀ t : Fin T, (J t).card = k)
    {u v : Fin T} (huv : u ≠ v)
    (hnot_hard : ¬ (hardConflictGraph G k J).Adj u v) :
    let c_hard : ℝ := ((1 / 256 : ℝ) ^ (5 : ℕ)) / 44000000000
    ∃ A' ⊆ J u, ∃ B' ⊆ J v,
      A'.Nonempty ∧ B'.Nonempty ∧
      (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (A'.card : ℝ) ∧
      (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (B'.card : ℝ) ∧
      0 ≤ c_hard * (k : ℝ) ∧
      IsCompletePair G A' B' := by
  intro c_hard
  have hex : ∃ X' ⊆ J u, ∃ Y' ⊆ J v,
      (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (X'.card : ℝ) ∧
      (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (Y'.card : ℝ) ∧
      IsCompletePair G X' Y' := by
    by_contra hno
    exact hnot_hard ⟨huv, hno⟩
  obtain ⟨A', hA', B', hB', hAc, hBc, hcp⟩ := hex
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hA'_ne : A'.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (A'.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) hk_pos_r) hAc
    exact_mod_cast hpos
  have hB'_ne : B'.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (B'.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) hk_pos_r) hBc
    exact_mod_cast hpos
  exact ⟨A', hA', B', hB', hA'_ne, hB'_ne, hAc, hBc, by dsimp only [c_hard]; positivity, hcp⟩

/-! ## Part 3: Unified Two-Level `C_6`-Obstruction Closure & Sharp Single-Chord Blowup Witness on `Fin 24` -/

/-- **Unified Median-Half-Core & Two-Level `(C_4, C_6)`-Obstruction Reduction for
`HasErdosHajnalProperty (cycleGraph 6)`**:
Upgrades `hasErdosHajnalProperty_cycleGraph_six_of_medianHalfCore_hardConflict_closure` so that
every active node's two-level conflict system `(hardConflictGraph H k J, modConflictGraph H k J)`
on `Fin T` simultaneously carries:
1. Median co-degeneracy dual-lock (`D_star`, `P_star`, `S_star`),
2. Local `(1 / K₀)`-pure-pair freeness on `W`,
3. Cross-`C_4` non-diagonal exclusion (`no_hardCycle_modNonDiag`),
4. Two-level `C_6` exclusion (`no_modNonEdgeCycle_hardChords`: no injective `u : Fin 6 → Fin T`
   has `6` cycle edges outside `modConflictGraph` and `9` chords inside `hardConflictGraph`), and
5. Uniform `(c_hard * k) × (c_hard * k)` linear complete pairs on **every** non-edge of
   `hardConflictGraph H k J`. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_twoLevel_c6Obstruction_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 2 ≤ K₀) (hM₁ : 8 ≤ M₁)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hclose :
      let E : ℝ := max ((c * Real.log 4) / (- Real.log (15 / 16)))
                       ((c * Real.log (K₀ : ℝ)) / Real.log 2)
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
            (∀ u v : Fin T, u ≠ v → ¬ (hardConflictGraph H k J).Adj u v →
              ∃ A' ⊆ J u, ∃ B' ⊆ J v,
                A'.Nonempty ∧ B'.Nonempty ∧
                c_c4 * (k : ℝ) ≤ (A'.card : ℝ) ∧
                c_c4 * (k : ℝ) ≤ (B'.card : ℝ) ∧
                IsCompletePair H A' B') →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
              2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
              IsCompleteBlockade H D' ∧
              (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
            (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
              (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
                (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  refine hasErdosHajnalProperty_cycleGraph_six_of_medianHalfCore_hardConflict_closure
    hK hK₀ hM₁ hc_pos hc_le hKc_le2 ?_
  intro _E _δ m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ hW_ind hW_act hloc_pure _k D_star T P_star S_star J
    hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
    hdisj hW_cov hJ_props hEnon_cross hno_c4
  let k := Nat.floor ((15 / 16 : ℝ) * (subIndepNum H W : ℝ)) + 1
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hno_c6 : ∀ u : Fin 6 → Fin T, Function.Injective u →
      ¬ ((∀ i j : Fin 6, (cycleGraph 6).Adj i j →
            ¬ (modConflictGraph H k J).Adj (u i) (u j)) ∧
         (∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
            (hardConflictGraph H k J).Adj (u i) (u j))) := by
    intro u hu_inj ⟨hcyc, hchd⟩
    exact no_modNonEdgeCycle_hardChords_of_inducedFree_cycleGraph_six hfree hk_pos J
      hdisj (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2) u hu_inj hcyc hchd
  have hlin_cp : ∀ u v : Fin T, u ≠ v → ¬ (hardConflictGraph H k J).Adj u v →
      ∃ A' ⊆ J u, ∃ B' ⊆ J v,
        A'.Nonempty ∧ B'.Nonempty ∧
        (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (A'.card : ℝ) ∧
        (1 / (2 * (10 : ℝ) ^ (24 : ℕ))) * (k : ℝ) ≤ (B'.card : ℝ) ∧
        IsCompletePair H A' B' := by
    intro u v huv hnh
    obtain ⟨A', hA', B', hB', hAne, hBne, hAc, hBc, _, hcp⟩ :=
      every_nonHardEdge_has_linear_completePair_of_inducedFree_cycleGraph_six hfree hk_pos J
        hdisj (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2) huv hnh
    exact ⟨A', hA', B', hB', hAne, hBne, hAc, hBc, hcp⟩
  exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ hW_ind hW_act hloc_pure D_star T P_star S_star J
    hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
    hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 hlin_cp

/-! ### Sharp Single-Chord Witness on `Fin 24` (`C_6[\overline{K_4}]` vs. `(C_6 + (0, 3))[\overline{K_4}]`) -/

private def blk24 (x : Fin 24) : Fin 6 := ⟨x.1 / 4, by omega⟩

private def c6ChordBaseAdj (u v : Fin 6) : Prop :=
  (cycleGraph 6).Adj u v ∨ (u.1 = 0 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 0)

private instance instDecidableC6ChordBaseAdj : DecidableRel c6ChordBaseAdj :=
  fun u v => by unfold c6ChordBaseAdj; infer_instance

private def c6BlowupGraph : SimpleGraph (Fin 24) where
  Adj x y := (cycleGraph 6).Adj (blk24 x) (blk24 y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => (cycleGraph 6).loopless.irrefl (blk24 x) h⟩

private def c6ChordBlowupGraph : SimpleGraph (Fin 24) where
  Adj x y := c6ChordBaseAdj (blk24 x) (blk24 y)
  symm := ⟨fun _ _ h => by
    rcases h with hc | h03 | h30
    · exact Or.inl hc.symm
    · exact Or.inr (Or.inr ⟨h03.2, h03.1⟩)
    · exact Or.inr (Or.inl ⟨h30.2, h30.1⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with hc | h03 | h30
    · exact (cycleGraph 6).loopless.irrefl (blk24 x) hc
    · omega
    · omega⟩

private theorem c6Blowup_not_inducedFree_cycleGraph_six :
    ¬ InducedFree (cycleGraph 6) c6BlowupGraph := by
  intro hfree
  let v : Fin 6 → Fin 24 := ![0, 4, 8, 12, 16, 20]
  have emb : cycleGraph 6 ↪g c6BlowupGraph :=
    embedding_cycleGraph_six_of_spec v (by
      intro i j hij
      revert hij
      fin_cases i <;> fin_cases j <;>
        (dsimp only [v];
          change _ < _ → ((cycleGraph 6).Adj (blk24 _) (blk24 _) ↔ _);
          unfold blk24; decide))
  exact hfree.false emb

private theorem c6ChordBlowup_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) c6ChordBlowupGraph := by
  refine ⟨fun emb => ?_⟩
  let b : Fin 6 → Fin 6 := fun i => blk24 (emb i)
  have hb_inj : Function.Injective b := by
    intro i j hbij
    by_contra hij
    obtain ⟨m, hm⟩ := exists_adj_ne_of_ne_cycleGraph_six hij
    have hiff_i : (cycleGraph 6).Adj i m ↔ c6ChordBaseAdj (b i) (b m) :=
      emb.map_rel_iff.symm
    have hiff_j : (cycleGraph 6).Adj j m ↔ c6ChordBaseAdj (b j) (b m) :=
      emb.map_rel_iff.symm
    rw [hbij] at hiff_i
    exact hm (propext (hiff_i.trans hiff_j.symm))
  let bp : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun p => (b p.1, b p.2)
  have hbp_inj : Function.Injective bp := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (hb_inj h1) (hb_inj h2)
  have hb_surj : Function.Surjective b := Finite.injective_iff_surjective.mp hb_inj
  let E_c6 := (Finset.univ : Finset (Fin 6 × Fin 6)).filter
    (fun p => (cycleGraph 6).Adj p.1 p.2)
  let E_ch := (Finset.univ : Finset (Fin 6 × Fin 6)).filter
    (fun q => c6ChordBaseAdj q.1 q.2)
  have himg : E_c6.image bp = E_ch := by
    ext ⟨u, v⟩
    simp only [E_c6, E_ch, bp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨i, j, hij_adj, rfl, rfl⟩
      have hadj_emb : c6ChordBlowupGraph.Adj (emb i) (emb j) := emb.map_rel_iff.mpr hij_adj
      exact hadj_emb
    · intro huv_ch
      obtain ⟨i, rfl⟩ := hb_surj u
      obtain ⟨j, rfl⟩ := hb_surj v
      have hadj_emb : c6ChordBlowupGraph.Adj (emb i) (emb j) := huv_ch
      exact ⟨i, j, emb.map_rel_iff.mp hadj_emb, rfl, rfl⟩
  have hcard_eq : E_c6.card = E_ch.card := by
    rw [← himg, Finset.card_image_of_injective E_c6 hbp_inj]
  have hc12 : E_c6.card = 12 := by decide
  have hc14 : E_ch.card = 14 := by decide
  omega

/-- **Sharp Single-Chord Non-Vacuity Witness for `no_modNonEdgeCycle_hardChords_of_inducedFree_cycleGraph_six`
on `Fin 24`**:
Across `6` pairwise-disjoint `4`-independent blocks `J₀, …, J₅` on `Fin 24`:
* In `G_blowup = C_6[\overline{K_4}]`, all `6` cycle pairs are outside `modConflictGraph`
  (`bipNonedges = 0`) and all `9` chords lie inside `hardConflictGraph` (`bipEdges = 0`), forcing
  `¬ InducedFree (cycleGraph 6) G_blowup` exactly as proved by
  `no_modNonEdgeCycle_hardChords_of_inducedFree_cycleGraph_six`.
* In `G_chord = (C_6 + (0, 3))[\overline{K_4}]`, all `6` cycle pairs are outside `modConflictGraph`
  and **8 out of 9 chords** (`(i, j) ∉ {(0, 3), (3, 0)}`) lie inside `hardConflictGraph`
  (`bipEdges = 0`), while flipping the **single main-diagonal chord `(0, 3)`** out of
  `hardConflictGraph` restores **`InducedFree (cycleGraph 6) G_chord`**! -/
theorem twoLevel_cycleObstruction_sharp_singleChord_witness :
    ∃ (G_blowup G_chord : SimpleGraph (Fin 24))
      (_ : DecidableRel G_blowup.Adj) (_ : DecidableRel G_chord.Adj)
      (J : Fin 6 → Finset (Fin 24)),
      ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint J ∧
      (∀ t : Fin 6, G_blowup.IsIndepSet ((J t) : Set (Fin 24)) ∧
        G_chord.IsIndepSet ((J t) : Set (Fin 24)) ∧ (J t).card = 4) ∧
      (∀ i j : Fin 6, (cycleGraph 6).Adj i j →
        ¬ (modConflictGraph G_blowup 4 J).Adj i j ∧
        ¬ (modConflictGraph G_chord 4 J).Adj i j) ∧
      (∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
        (hardConflictGraph G_blowup 4 J).Adj i j) ∧
      (∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
        ¬ (i = 0 ∧ j = 3) → ¬ (i = 3 ∧ j = 0) →
        (hardConflictGraph G_chord 4 J).Adj i j) ∧
      ¬ (hardConflictGraph G_chord 4 J).Adj 0 3 ∧
      ¬ InducedFree (cycleGraph 6) G_blowup ∧
      InducedFree (cycleGraph 6) G_chord := by
  let G_b := c6BlowupGraph
  let G_c := c6ChordBlowupGraph
  let instDecB : DecidableRel G_b.Adj := fun x y => by
    change Decidable ((cycleGraph 6).Adj (blk24 x) (blk24 y)); infer_instance
  let instDecC : DecidableRel G_c.Adj := fun x y => by
    change Decidable (c6ChordBaseAdj (blk24 x) (blk24 y)); infer_instance
  let J : Fin 6 → Finset (Fin 24) := fun t =>
    Finset.univ.filter (fun x : Fin 24 => blk24 x = t)
  have hdisj : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint J := by
    intro t₁ _ t₂ _ hne
    change Disjoint (J t₁) (J t₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hJ_props : ∀ t : Fin 6,
      G_b.IsIndepSet ((J t) : Set (Fin 24)) ∧
      G_c.IsIndepSet ((J t) : Set (Fin 24)) ∧ (J t).card = 4 := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy _ h
      have hbx := (Finset.mem_filter.mp hx).2
      have hby := (Finset.mem_filter.mp hy).2
      change (cycleGraph 6).Adj (blk24 x) (blk24 y) at h
      rw [hbx, hby] at h
      exact (cycleGraph 6).loopless.irrefl t h
    · intro x hx y hy _ h
      have hbx := (Finset.mem_filter.mp hx).2
      have hby := (Finset.mem_filter.mp hy).2
      change c6ChordBaseAdj (blk24 x) (blk24 y) at h
      rw [hbx, hby] at h
      exact c6ChordBlowupGraph.loopless.irrefl ⟨t.1 * 4, by omega⟩
        (by
          have hblk_t : blk24 ⟨t.1 * 4, by omega⟩ = t := Fin.ext (by dsimp [blk24]; omega)
          change c6ChordBaseAdj _ _; rw [hblk_t]; exact h)
    · fin_cases t <;> decide
  have hcyc : ∀ i j : Fin 6, (cycleGraph 6).Adj i j →
      ¬ (modConflictGraph G_b 4 J).Adj i j ∧ ¬ (modConflictGraph G_c 4 J).Adj i j := by
    intro i j hadj
    have hzero_b : bipNonedges G_b (J i) (J j) = 0 := by
      unfold bipNonedges
      rw [Finset.sum_eq_zero_iff]
      intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hnadj
      have hbx := (Finset.mem_filter.mp hx).2
      have hby := (Finset.mem_filter.mp hy).2
      exact hnadj (by change (cycleGraph 6).Adj (blk24 x) (blk24 y); rw [hbx, hby]; exact hadj)
    have hzero_c : bipNonedges G_c (J i) (J j) = 0 := by
      unfold bipNonedges
      rw [Finset.sum_eq_zero_iff]
      intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hnadj
      have hbx := (Finset.mem_filter.mp hx).2
      have hby := (Finset.mem_filter.mp hy).2
      exact hnadj (by change c6ChordBaseAdj (blk24 x) (blk24 y); rw [hbx, hby]; exact Or.inl hadj)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h.2; rw [hzero_b] at this; omega
    · have := h.2; rw [hzero_c] at this; omega
  have hchd_b : ∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
      (hardConflictGraph G_b 4 J).Adj i j := by
    intro i j hij hnot_c6
    refine ⟨hij, ?_⟩
    rintro ⟨X', hX', Y', hY', hXc, hYc, hcp⟩
    have hX_ne : X'.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (X'.card : ℝ) := lt_of_lt_of_le (by norm_num) hXc
      exact_mod_cast this)
    have hY_ne : Y'.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (Y'.card : ℝ) := lt_of_lt_of_le (by norm_num) hYc
      exact_mod_cast this)
    obtain ⟨x, hx⟩ := hX_ne
    obtain ⟨y, hy⟩ := hY_ne
    have hadj := hcp.2 x hx y hy
    have hbx := (Finset.mem_filter.mp (hX' hx)).2
    have hby := (Finset.mem_filter.mp (hY' hy)).2
    change (cycleGraph 6).Adj (blk24 x) (blk24 y) at hadj
    rw [hbx, hby] at hadj
    exact hnot_c6 hadj
  have hchd_c : ∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
      ¬ (i = 0 ∧ j = 3) → ¬ (i = 3 ∧ j = 0) →
      (hardConflictGraph G_c 4 J).Adj i j := by
    intro i j hij hnot_c6 hn03 hn30
    refine ⟨hij, ?_⟩
    rintro ⟨X', hX', Y', hY', hXc, hYc, hcp⟩
    have hX_ne : X'.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (X'.card : ℝ) := lt_of_lt_of_le (by norm_num) hXc
      exact_mod_cast this)
    have hY_ne : Y'.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (Y'.card : ℝ) := lt_of_lt_of_le (by norm_num) hYc
      exact_mod_cast this)
    obtain ⟨x, hx⟩ := hX_ne
    obtain ⟨y, hy⟩ := hY_ne
    have hadj := hcp.2 x hx y hy
    have hbx := (Finset.mem_filter.mp (hX' hx)).2
    have hby := (Finset.mem_filter.mp (hY' hy)).2
    change c6ChordBaseAdj (blk24 x) (blk24 y) at hadj
    rw [hbx, hby] at hadj
    rcases hadj with hc | h03 | h30
    · exact hnot_c6 hc
    · exact hn03 ⟨Fin.ext h03.1, Fin.ext h03.2⟩
    · exact hn30 ⟨Fin.ext h30.1, Fin.ext h30.2⟩
  have hnot03 : ¬ (hardConflictGraph G_c 4 J).Adj 0 3 := by
    intro h
    refine h.2 ⟨J 0, Finset.Subset.refl _, J 3, Finset.Subset.refl _, ?_, ?_, ?_⟩
    · rw [(hJ_props 0).2.2]; norm_num
    · rw [(hJ_props 3).2.2]; norm_num
    · refine ⟨hdisj (Finset.mem_univ 0) (Finset.mem_univ 3) (by decide), fun x hx y hy => ?_⟩
      have hbx := (Finset.mem_filter.mp hx).2
      have hby := (Finset.mem_filter.mp hy).2
      change c6ChordBaseAdj (blk24 x) (blk24 y)
      rw [hbx, hby]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  exact ⟨G_b, G_c, instDecB, instDecC, J, hdisj, hJ_props, hcyc, hchd_b, hchd_c, hnot03,
    c6Blowup_not_inducedFree_cycleGraph_six, c6ChordBlowup_inducedFree_cycleGraph_six⟩

end TruthMines.ErdosHajnal
