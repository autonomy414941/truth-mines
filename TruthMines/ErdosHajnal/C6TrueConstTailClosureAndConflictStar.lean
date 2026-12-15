/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6TransitionCascadeAndCoGoodHub

/-!
# Ultra-Dense `threeEighthsConflictGraph` Two-Way Heavy Non-Degree Star Pinning and True `512`-Constant-Co-Density Tail Merger for Single-Forbidden `C_6`

This module advances both the ultra-dense `threeEighthsConflictGraph` branch of
`C6ThreeEighthsConflictAndHubPinning.lean` and the true `512`-constant-co-density transition tail
`U_tail = B_ext (Fin.last s')` (`U_tail.card < 512 * D_tail`) produced by
`C6TransitionCascadeAndCoGoodHub.lean`:

1. **Conflict-Star Two-Way Heavy Non-Degree Pinning on Ultra-Dense `threeEighthsConflictGraph`**
   (`ultraDense_threeEighthsConflict_heavyNondegStar_of_inducedFree_cycleGraph_six`):
   * For **every** `a : ℕ` (with zero `subIndepNum` bound), whenever `8 ≤ T'` and
     `8 * nonConflictPairs.card ≤ T' ^ 2` on a pairwise-disjoint `((7 * a) / 8 + 1)`-independent
     packing `J' : Fin T' → Finset V` inside `W` in an `InducedFree (cycleGraph 6)` graph `G`:
     - Pins a conflict-hub block `u_star : Fin T'` and conflict-neighbor index set
       `S_cf ⊆ Finset.univ.erase u_star` satisfying **`3 * T' ≤ 4 * S_cf.card`** and
       **`3 * (Finset.univ.biUnion J').card ≤ 4 * U_cf.card`** (`U_cf := S_cf.biUnion J'`,
       `Disjoint (J' u_star) U_cf`).
     - Extracts via `> k_{78} ^ 2 / 36` cross-block non-edge summation and two-way Markov pruning:
       1. A **heavy independent probe `H_probe ⊆ J' u_star`** of size
          **`(7 * a) / 8 + 1 < 72 * H_probe.card`** where **every** `x ∈ H_probe` satisfies
          **`U_cf.card < 72 * (U_cf.filter (fun y => ¬ G.Adj x y)).card`** and
          `subIndepNum G (U_cf.filter (fun y => ¬ G.Adj x y)) + 1 ≤ subIndepNum G W`, and
       2. A **heavy target core `U_heavy ⊆ U_cf`** of size **`U_cf.card < 72 * U_heavy.card`**
          (`(Finset.univ.biUnion J').card < 96 * U_heavy.card`) where **every** `y ∈ U_heavy` has
          `(7 * a) / 8 + 1 < 72 * ((J' u_star).filter (fun x => ¬ G.Adj x y)).card`.
2. **Automatic Active-Node Tail Thresholds & True `512`-Constant-Co-Density Tail Merger**
   (`activeNode_trueConstTail_auto_thresholds`,
   `trueConstTail_multiSlice_or_operadicBlockade_of_inducedFree_cycleGraph_six`):
   * Proves `a ^ 5 < W.card` and `4096 * a ^ 2 < D_tail` **automatically** on every active node
     (`32 ≤ K₀`, `(4 * 2 ^ 256) ^ 4 ≤ M₁`, `M₁ ≤ W.card`, `(5 / 8) * |W| ^ (1 / 2) < D_tail`),
     certifying `(4 * 2 ^ 256) ^ 2 ≤ U_tail.card`, `8 * α(U_tail) ≤ 3 * D_tail`, and
     `64 * α(U_tail) ^ 2 * S_tail.card ≤ 9 * D_tail ^ 2`.
   * Merges any `512`-constant-co-density transition tail `U_tail = B_ext (Fin.last s')`
     (`U_tail.card < 512 * D_tail`, `(W.card : ℝ) ^ (1 / 2) ≤ (U_tail.card : ℝ)`, `0 < c ≤ 1 / 1024`)
     into the **exact Regime-II `1 / 8192` structure**: either global polynomial clique closure
     `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)` (automatically closing `subIndepNum G U_tail < 256`),
     an operadic `(s' + r)`-block complete-blockade extension `B_full : Fin (s' + r) → Finset V`
     (`2 ≤ r`) inside `W`, a `U_tail.card < 8192 * U''.card` `(7 / 8)`-drop subcore `U'' ⊆ S_tail`,
     or a `U_tail.card < 8192 * |biUnion J_t|` near-maximum `((7 * α(U_tail)) / 8 + 1)`-independent
     packing `J_t` inside `S_tail`.
3. **Concrete `Fin 24` (`8 · K_3` Cluster-Matching) Conflict-Star Heavy-Probe Witness**
   (`conflictStar24_heavyProbe_witness`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Two-Way Heavy Non-Degree Star Pinning on Ultra-Dense `threeEighthsConflictGraph` -/

section ClassicalTrueConstTailAndStarSection

open Classical

/-- **Two-Way Heavy Non-Degree Star Pinning on Ultra-Dense `threeEighthsConflictGraph`**:
For **every** `a : ℕ` (with zero `subIndepNum` hypothesis), whenever `G` is
`InducedFree (cycleGraph 6)`, `8 ≤ T'`, and `8 * nonConflictPairs.card ≤ T' ^ 2` on a
pairwise-disjoint family `J' : Fin T' → Finset V` of `((7 * a) / 8 + 1)`-independent sets inside `W`,
there exist a conflict-hub block `u_star : Fin T'`, a conflict-neighbor index set
`S_cf ⊆ Finset.univ.erase u_star`, a heavy independent probe `H_probe ⊆ J' u_star`, and a heavy
target core `U_heavy ⊆ S_cf.biUnion J'` such that:
1. `3 * T' ≤ 4 * S_cf.card` and `3 * (Finset.univ.biUnion J').card ≤ 4 * (S_cf.biUnion J').card`,
2. `Disjoint (J' u_star) (S_cf.biUnion J')` and `∀ v ∈ S_cf, (threeEighthsConflictGraph G a J').Adj u_star v`,
3. **`(7 * a) / 8 + 1 < 72 * H_probe.card`** and for **every** `x ∈ H_probe`:
   `(S_cf.biUnion J').card < 72 * ((S_cf.biUnion J').filter (fun y => ¬ G.Adj x y)).card`,
   `(Finset.univ.biUnion J').card < 96 * ((S_cf.biUnion J').filter (fun y => ¬ G.Adj x y)).card`, and
   `subIndepNum G ((S_cf.biUnion J').filter (fun y => ¬ G.Adj x y)) + 1 ≤ subIndepNum G W`,
4. **`(S_cf.biUnion J').card < 72 * U_heavy.card`** (`(Finset.univ.biUnion J').card < 96 * U_heavy.card`)
   and for **every** `y ∈ U_heavy`:
   `(7 * a) / 8 + 1 < 72 * ((J' u_star).filter (fun x => ¬ G.Adj x y)).card`. -/
theorem ultraDense_threeEighthsConflict_heavyNondegStar_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W : Finset V} {a T' : ℕ} {J' : Fin T' → Finset V}
    (hT_ge8 : 8 ≤ T')
    (hJ'_W : ∀ t : Fin T', J' t ⊆ W)
    (hJ'_disj : ((Finset.univ : Finset (Fin T')) : Set (Fin T')).PairwiseDisjoint J')
    (hJ'_ind : ∀ t : Fin T', G.IsIndepSet ((J' t) : Set V))
    (hJ'_card : ∀ t : Fin T', (J' t).card = (7 * a) / 8 + 1)
    (hultra :
      8 * ((Finset.univ : Finset (Fin T')).offDiag.filter
        (fun p => ¬ (threeEighthsConflictGraph G a J').Adj p.1 p.2)).card ≤ T' ^ 2) :
    ∃ (u_star : Fin T') (S_cf : Finset (Fin T')) (H_probe U_heavy : Finset V),
      S_cf ⊆ Finset.univ.erase u_star ∧
      3 * T' ≤ 4 * S_cf.card ∧
      (∀ v ∈ S_cf, (threeEighthsConflictGraph G a J').Adj u_star v) ∧
      let U_cf := S_cf.biUnion J'
      Disjoint (J' u_star) U_cf ∧
      3 * (Finset.univ.biUnion J').card ≤ 4 * U_cf.card ∧
      H_probe ⊆ J' u_star ∧
      (7 * a) / 8 + 1 < 72 * H_probe.card ∧
      (∀ x ∈ H_probe,
        U_cf.card < 72 * (U_cf.filter (fun y => ¬ G.Adj x y)).card ∧
        (Finset.univ.biUnion J').card < 96 * (U_cf.filter (fun y => ¬ G.Adj x y)).card ∧
        subIndepNum G (U_cf.filter (fun y => ¬ G.Adj x y)) + 1 ≤ subIndepNum G W) ∧
      U_heavy ⊆ U_cf ∧
      U_cf.card < 72 * U_heavy.card ∧
      (Finset.univ.biUnion J').card < 96 * U_heavy.card ∧
      (∀ y ∈ U_heavy,
        (7 * a) / 8 + 1 < 72 * ((J' u_star).filter (fun x => ¬ G.Adj x y)).card) := by
  let k_78 := (7 * a) / 8 + 1
  have hk_pos : 1 ≤ k_78 := by dsimp only [k_78]; omega
  let H_cf := threeEighthsConflictGraph G a J'
  let off := (Finset.univ : Finset (Fin T')).offDiag
  let cfPairs := off.filter (fun p => H_cf.Adj p.1 p.2)
  let nonCfPairs := off.filter (fun p => ¬ H_cf.Adj p.1 p.2)
  have hoff_card : off.card = T' ^ 2 - T' := by
    dsimp only [off]; rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
  have hpart_off : cfPairs.card + nonCfPairs.card = T' ^ 2 - T' := by
    rw [← hoff_card]; exact Finset.card_filter_add_card_filter_not _
  have hcf_ge : 3 * T' ^ 2 ≤ 4 * cfPairs.card := by
    have h8T : 8 * T' ≤ T' ^ 2 := by nlinarith
    have hsub : (T' ^ 2 - T') + T' = T' ^ 2 := Nat.sub_add_cancel (by nlinarith)
    have hult' : 8 * nonCfPairs.card ≤ T' ^ 2 := hultra
    omega
  let N_cf : Fin T' → Finset (Fin T') := fun u =>
    (Finset.univ.erase u).filter (fun v => H_cf.Adj u v)
  have hcf_eq : cfPairs.card = ∑ u : Fin T', (N_cf u).card := by
    have hbij :
        cfPairs = (Finset.univ : Finset (Fin T')).biUnion
          (fun u => (N_cf u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩
      simp only [cfPairs, off, N_cf, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        true_and, and_true, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, hadj⟩; exact ⟨u, v, ⟨hne.symm, hadj⟩, rfl, rfl⟩
      · rintro ⟨u', v', ⟨hne, hadj⟩, rfl, rfl⟩; exact ⟨hne.symm, hadj⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr (fun p hp1 hp2 => ?_)
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Step 1: Pin `u_star` with `3 * T' ≤ 4 * (N_cf u_star).card`.
  have hex_ustar : ∃ u_star : Fin T', 3 * T' ≤ 4 * (N_cf u_star).card := by
    by_contra hno
    push Not at hno
    have hne_univ : (Finset.univ : Finset (Fin T')).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    have hsum_lt : 4 * (∑ u : Fin T', (N_cf u).card) < 3 * T' ^ 2 := by
      calc 4 * (∑ u : Fin T', (N_cf u).card)
          = ∑ u : Fin T', 4 * (N_cf u).card := Finset.mul_sum _ _ _
        _ < ∑ _u : Fin T', 3 * T' := Finset.sum_lt_sum_of_nonempty hne_univ (fun u _ => hno u)
        _ = 3 * T' ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    rw [← hcf_eq] at hsum_lt
    omega
  obtain ⟨u_star, hustar_ge⟩ := hex_ustar
  let S_cf := N_cf u_star
  have hScf_sub : S_cf ⊆ Finset.univ.erase u_star := Finset.filter_subset _ _
  have hScf_pos : 1 ≤ S_cf.card := by dsimp only [S_cf]; omega
  have hScf_adj : ∀ v ∈ S_cf, H_cf.Adj u_star v :=
    fun v hv => (Finset.mem_filter.mp hv).2
  let U_cf := S_cf.biUnion J'
  have hdisj_Scf : (S_cf : Set (Fin T')).PairwiseDisjoint J' :=
    fun v₁ _ v₂ _ hne => hJ'_disj (Finset.mem_univ v₁) (Finset.mem_univ v₂) hne
  have hUcf_card : U_cf.card = S_cf.card * k_78 := by
    dsimp only [U_cf]
    rw [Finset.card_biUnion hdisj_Scf]
    calc ∑ v ∈ S_cf, (J' v).card
        = ∑ _v ∈ S_cf, k_78 := Finset.sum_congr rfl (fun v _ => hJ'_card v)
      _ = S_cf.card * k_78 := by rw [Finset.sum_const, smul_eq_mul]
  have hUJ_card : (Finset.univ.biUnion J').card = T' * k_78 := by
    rw [Finset.card_biUnion hJ'_disj]
    calc ∑ t : Fin T', (J' t).card
        = ∑ _t : Fin T', k_78 := Finset.sum_congr rfl (fun t _ => hJ'_card t)
      _ = T' * k_78 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h3_4_Ucf : 3 * (Finset.univ.biUnion J').card ≤ 4 * U_cf.card := by
    rw [hUJ_card, hUcf_card]
    calc 3 * (T' * k_78) = (3 * T') * k_78 := by ring
      _ ≤ (4 * S_cf.card) * k_78 := Nat.mul_le_mul_right _ hustar_ge
      _ = 4 * (S_cf.card * k_78) := by ring
  have hdisj_ustar : Disjoint (J' u_star) U_cf := by
    refine Finset.disjoint_left.mpr (fun x hx hy => ?_)
    obtain ⟨v, hv, hy_v⟩ := Finset.mem_biUnion.mp hy
    have hne : u_star ≠ v := (Finset.mem_erase.mp (hScf_sub hv)).1.symm
    exact Finset.disjoint_left.mp (hJ'_disj (Finset.mem_univ u_star) (Finset.mem_univ v) hne) hx hy_v
  -- Step 2: Sum `k_78 ^ 2 < 36 * bipNonedges G (J' u_star) (J' v)` across `v ∈ S_cf`.
  let E_star := ∑ v ∈ S_cf, bipNonedges G (J' u_star) (J' v)
  have h2kU_lt_72E : 2 * k_78 * U_cf.card < 72 * E_star := by
    have hne_Scf : S_cf.Nonempty := Finset.card_pos.mp hScf_pos
    have hsum_lt : S_cf.card * k_78 ^ 2 < 36 * E_star := by
      calc S_cf.card * k_78 ^ 2
          = ∑ _v ∈ S_cf, k_78 ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ < ∑ v ∈ S_cf, 36 * bipNonedges G (J' u_star) (J' v) := by
            refine Finset.sum_lt_sum_of_nonempty hne_Scf (fun v hv => ?_)
            have hne : u_star ≠ v := (Finset.mem_erase.mp (hScf_sub hv)).1.symm
            exact threeEighthsConflict_adj_quadraticNonedges_of_inducedFree_cycleGraph_six
              hfree (hJ'_disj (Finset.mem_univ u_star) (Finset.mem_univ v) hne)
              (hJ'_ind u_star) (hJ'_ind v) (hJ'_card u_star) (hJ'_card v) (hScf_adj v hv)
        _ = 36 * E_star := (Finset.mul_sum _ _ _).symm
    rw [hUcf_card]
    calc 2 * k_78 * (S_cf.card * k_78) = 2 * (S_cf.card * k_78 ^ 2) := by ring
      _ < 2 * (36 * E_star) := Nat.mul_lt_mul_of_pos_left hsum_lt (by decide : 0 < 2)
      _ = 72 * E_star := by ring
  -- Step 3: Left-to-right Markov pruning on `J' u_star` (`H_probe`).
  let deg_cf : V → ℕ := fun x => (U_cf.filter (fun y => ¬ G.Adj x y)).card
  have hE_left : E_star = ∑ x ∈ J' u_star, deg_cf x := by
    dsimp only [E_star, bipNonedges, deg_cf, U_cf]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.filter_biUnion]
    have hdisj_f : (S_cf : Set (Fin T')).PairwiseDisjoint
        (fun v => (J' v).filter (fun y => ¬ G.Adj x y)) :=
      fun v₁ hv₁ v₂ hv₂ hne =>
        (hdisj_Scf hv₁ hv₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact (Finset.card_biUnion hdisj_f).symm
  let H_probe := (J' u_star).filter (fun x => U_cf.card < 72 * deg_cf x)
  let H_light := (J' u_star).filter (fun x => ¬ (U_cf.card < 72 * deg_cf x))
  have hpart_H : H_probe.card + H_light.card = k_78 := by
    dsimp only [k_78]; rw [← hJ'_card u_star]; exact Finset.card_filter_add_card_filter_not _
  have h72E_le_H : 72 * E_star ≤ 72 * H_probe.card * U_cf.card + k_78 * U_cf.card := by
    rw [hE_left, ← Finset.sum_filter_add_sum_filter_not (J' u_star)
      (fun x => U_cf.card < 72 * deg_cf x)]
    have h1 : 72 * (∑ x ∈ H_probe, deg_cf x) ≤ 72 * H_probe.card * U_cf.card := by
      have hle : ∑ x ∈ H_probe, deg_cf x ≤ H_probe.card * U_cf.card := by
        calc ∑ x ∈ H_probe, deg_cf x
            ≤ ∑ _x ∈ H_probe, U_cf.card :=
              Finset.sum_le_sum (fun x _ => Finset.card_le_card (Finset.filter_subset _ U_cf))
          _ = H_probe.card * U_cf.card := by rw [Finset.sum_const, smul_eq_mul]
      calc 72 * (∑ x ∈ H_probe, deg_cf x)
          ≤ 72 * (H_probe.card * U_cf.card) := Nat.mul_le_mul_left 72 hle
        _ = 72 * H_probe.card * U_cf.card := by ring
    have h2 : 72 * (∑ x ∈ H_light, deg_cf x) ≤ k_78 * U_cf.card := by
      calc 72 * (∑ x ∈ H_light, deg_cf x)
          = ∑ x ∈ H_light, 72 * deg_cf x := Finset.mul_sum _ _ _
        _ ≤ ∑ _x ∈ H_light, U_cf.card :=
            Finset.sum_le_sum (fun x hx => Nat.le_of_not_lt (Finset.mem_filter.mp hx).2)
        _ = H_light.card * U_cf.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ k_78 * U_cf.card := Nat.mul_le_mul_right _ (by omega)
    calc 72 * ((∑ x ∈ H_probe, deg_cf x) + (∑ x ∈ H_light, deg_cf x))
        = 72 * (∑ x ∈ H_probe, deg_cf x) + 72 * (∑ x ∈ H_light, deg_cf x) := Nat.mul_add _ _ _
      _ ≤ 72 * H_probe.card * U_cf.card + k_78 * U_cf.card := Nat.add_le_add h1 h2
  have hUcf_pos : 0 < U_cf.card := by rw [hUcf_card]; positivity
  have hk_lt_72H : k_78 < 72 * H_probe.card := by
    have hmul : U_cf.card * k_78 < U_cf.card * (72 * H_probe.card) := by
      nlinarith [h2kU_lt_72E, h72E_le_H]
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Step 4: Right-to-left Markov pruning on `U_cf` (`U_heavy`).
  let deg_hub : V → ℕ := fun y => ((J' u_star).filter (fun x => ¬ G.Adj x y)).card
  have hE_right : E_star = ∑ y ∈ U_cf, deg_hub y := by
    rw [hE_left]
    calc ∑ x ∈ J' u_star, (U_cf.filter (fun y => ¬ G.Adj x y)).card
        = ∑ x ∈ J' u_star, ∑ y ∈ U_cf, (if ¬ G.Adj x y then 1 else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ y ∈ U_cf, ∑ x ∈ J' u_star, (if ¬ G.Adj x y then 1 else 0) := Finset.sum_comm
      _ = ∑ y ∈ U_cf, deg_hub y :=
            Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
  let U_heavy := U_cf.filter (fun y => k_78 < 72 * deg_hub y)
  let U_light := U_cf.filter (fun y => ¬ (k_78 < 72 * deg_hub y))
  have hpart_U : U_heavy.card + U_light.card = U_cf.card :=
    Finset.card_filter_add_card_filter_not _
  have h72E_le_U : 72 * E_star ≤ 72 * U_heavy.card * k_78 + U_cf.card * k_78 := by
    rw [hE_right, ← Finset.sum_filter_add_sum_filter_not U_cf (fun y => k_78 < 72 * deg_hub y)]
    have h1 : 72 * (∑ y ∈ U_heavy, deg_hub y) ≤ 72 * U_heavy.card * k_78 := by
      have hle : ∑ y ∈ U_heavy, deg_hub y ≤ U_heavy.card * k_78 := by
        calc ∑ y ∈ U_heavy, deg_hub y
            ≤ ∑ _y ∈ U_heavy, k_78 := by
              refine Finset.sum_le_sum (fun y _ => ?_)
              dsimp only [k_78]
              rw [← hJ'_card u_star]
              exact Finset.card_le_card (Finset.filter_subset _ _)
          _ = U_heavy.card * k_78 := by rw [Finset.sum_const, smul_eq_mul]
      calc 72 * (∑ y ∈ U_heavy, deg_hub y)
          ≤ 72 * (U_heavy.card * k_78) := Nat.mul_le_mul_left 72 hle
        _ = 72 * U_heavy.card * k_78 := by ring
    have h2 : 72 * (∑ y ∈ U_light, deg_hub y) ≤ U_cf.card * k_78 := by
      calc 72 * (∑ y ∈ U_light, deg_hub y)
          = ∑ y ∈ U_light, 72 * deg_hub y := Finset.mul_sum _ _ _
        _ ≤ ∑ _y ∈ U_light, k_78 :=
            Finset.sum_le_sum (fun y hy => Nat.le_of_not_lt (Finset.mem_filter.mp hy).2)
        _ = U_light.card * k_78 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ U_cf.card * k_78 := Nat.mul_le_mul_right _ (by omega)
    calc 72 * ((∑ y ∈ U_heavy, deg_hub y) + (∑ y ∈ U_light, deg_hub y))
        = 72 * (∑ y ∈ U_heavy, deg_hub y) + 72 * (∑ y ∈ U_light, deg_hub y) := Nat.mul_add _ _ _
      _ ≤ 72 * U_heavy.card * k_78 + U_cf.card * k_78 := Nat.add_le_add h1 h2
  have hUcf_lt_72Uh : U_cf.card < 72 * U_heavy.card := by
    have hmul : k_78 * U_cf.card < k_78 * (72 * U_heavy.card) := by
      nlinarith [h2kU_lt_72E, h72E_le_U]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hUcf_W : U_cf ⊆ W := Finset.biUnion_subset.mpr (fun v _ => hJ'_W v)
  refine ⟨u_star, S_cf, H_probe, U_heavy, hScf_sub, hustar_ge, hScf_adj, hdisj_ustar,
    h3_4_Ucf, Finset.filter_subset _ _, hk_lt_72H, ?_,
    Finset.filter_subset _ _, hUcf_lt_72Uh, by omega,
    fun y hy => (Finset.mem_filter.mp hy).2⟩
  intro x hx
  obtain ⟨hx_J, hx_gt⟩ := Finset.mem_filter.mp hx
  dsimp only [deg_cf] at hx_gt
  have hx_not_Ucf : x ∉ U_cf := Finset.disjoint_left.mp hdisj_ustar hx_J
  let M_x := U_cf.filter (fun y => ¬ G.Adj x y)
  have hanti_x : IsAnticompletePair G {x} M_x := by
    refine ⟨Finset.disjoint_singleton_left.mpr (fun h => hx_not_Ucf (Finset.mem_filter.mp h).1),
      fun u hu y hy => ?_⟩
    rw [Finset.mem_singleton.mp hu]
    exact (Finset.mem_filter.mp hy).2
  have hind_Mx : subIndepNum G (U_cf.filter (fun y => ¬ G.Adj x y)) + 1 ≤ subIndepNum G W := by
    have h1 : subIndepNum G ({x} : Finset V) +
        subIndepNum G (U_cf.filter (fun y => ¬ G.Adj x y)) ≤ subIndepNum G W :=
      subIndepNum_add_le_of_isAnticompletePair G
        (Finset.singleton_subset_iff.mpr (hJ'_W u_star hx_J))
        ((Finset.filter_subset _ U_cf).trans hUcf_W) hanti_x
    have hsing : 1 ≤ subIndepNum G ({x} : Finset V) :=
      one_le_subIndepNum (Finset.singleton_nonempty x)
    omega
  have h96_x : (Finset.univ.biUnion J').card <
      96 * ((S_cf.biUnion J').filter (fun y => ¬ G.Adj x y)).card := by
    have hx_gt' : (S_cf.biUnion J').card <
        72 * ((S_cf.biUnion J').filter (fun y => ¬ G.Adj x y)).card := hx_gt
    have h34' : 3 * (Finset.univ.biUnion J').card ≤ 4 * (S_cf.biUnion J').card := h3_4_Ucf
    omega
  exact ⟨hx_gt, h96_x, hind_Mx⟩

/-! ## Part 2: Automatic Active-Node Tail Thresholds & True `512`-Constant-Co-Density Tail Merger -/

/-- **Automatic Active-Node Thresholds on Any `512`-Constant-Co-Density Tail (`U_tail.card < 512 * D_tail`)**:
On any active node `W` (`32 ≤ K₀`, `(4 * 2 ^ 256) ^ 4 ≤ M₁`, `M₁ ≤ W.card`, `0 < c`,
`(c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E`, `(M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c`,
`subIndepNum G W ≤ a`) and any tail `U_tail ⊆ W` (`S_tail ⊆ U_tail`, `U_tail.card < 512 * D_tail`,
`(5 / 8 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) < (D_tail : ℝ)`):
1. `a ^ 5 < W.card` and `4096 * a ^ 2 < D_tail`,
2. `8 * subIndepNum G U_tail ≤ 3 * D_tail` and
   `64 * (subIndepNum G U_tail) ^ 2 * S_tail.card ≤ 9 * D_tail ^ 2`, and
3. Whenever `(W.card : ℝ) ^ (1 / 2 : ℝ) ≤ (U_tail.card : ℝ)`, `(4 * 2 ^ 256) ^ 2 ≤ U_tail.card`. -/
theorem activeNode_trueConstTail_auto_thresholds
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {W U_tail S_tail : Finset V} {K₀ M₁ a D_tail : ℕ} {c E : ℝ}
    (hK₀ : 32 ≤ K₀)
    (hM₁ : (4 * 2 ^ 256) ^ 4 ≤ M₁)
    (hW_M₁ : M₁ ≤ W.card)
    (hc_pos : 0 < c)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hW_act : (M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c)
    (hW_ind : subIndepNum G W ≤ a)
    (hUt_W : U_tail ⊆ W)
    (hSt_Ut : S_tail ⊆ U_tail)
    (hUt_512 : U_tail.card < 512 * D_tail)
    (h58_Dt : (5 / 8 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) < (D_tail : ℝ)) :
    a ^ 5 < W.card ∧
    4096 * a ^ 2 < D_tail ∧
    8 * subIndepNum G U_tail ≤ 3 * D_tail ∧
    64 * (subIndepNum G U_tail) ^ 2 * S_tail.card ≤ 9 * D_tail ^ 2 ∧
    ((W.card : ℝ) ^ (1 / 2 : ℝ) ≤ (U_tail.card : ℝ) → (4 * 2 ^ 256) ^ 2 ≤ U_tail.card) := by
  have hW_big4 : (4 * 2 ^ 256) ^ 4 ≤ W.card := hM₁.trans hW_M₁
  have h2_256_pos : 1 ≤ 2 ^ 256 := Nat.one_le_pow 256 2 (by decide)
  have hM₁_pos : 1 ≤ M₁ := le_trans (Nat.one_le_pow 4 (4 * 2 ^ 256) (by omega)) hM₁
  have hW_pos : 1 ≤ W.card := hM₁_pos.trans hW_M₁
  -- Step 1: `5 * c ≤ E` and `a ^ 5 < W.card`.
  have h5c_le_E : 5 * c ≤ E := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog32 : 5 * Real.log 2 ≤ Real.log (K₀ : ℝ) := by
      have h32_le : (32 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
      have heq : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have h1 := Real.log_le_log (by norm_num) h32_le
      rw [heq, Real.log_pow] at h1
      norm_num at h1
      exact h1
    have hdiv : 5 * c ≤ (c * Real.log (K₀ : ℝ)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      nlinarith
    exact hdiv.trans hE_pure
  have ha5_lt_W : a ^ 5 < W.card := by
    by_cases ha0 : a = 0
    · rw [ha0]; exact Nat.lt_of_lt_of_le (by decide : 0 ^ 5 < 1) hW_pos
    · have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero ha0
      by_contra hge
      have hW_le : (W.card : ℝ) ≤ ((a ^ 5 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_of_not_lt hge)
      have hWc_le : (W.card : ℝ) ^ c ≤ (a : ℝ) ^ E := by
        calc (W.card : ℝ) ^ c
            ≤ (((a ^ 5 : ℕ) : ℝ)) ^ c := Real.rpow_le_rpow (by positivity) hW_le hc_pos.le
          _ = ((a : ℝ) ^ (5 : ℝ)) ^ c := by push_cast; norm_num
          _ = (a : ℝ) ^ (5 * c) := by rw [← Real.rpow_mul (by positivity)]
          _ ≤ (a : ℝ) ^ E :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha_pos) h5c_le_E
      have hMc_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) ^ c :=
        Real.one_le_rpow (by exact_mod_cast hM₁_pos) hc_pos.le
      have haE_pos : 0 < (a : ℝ) ^ E := Real.rpow_pos_of_pos (by exact_mod_cast ha_pos) E
      have hle_prod : (a : ℝ) ^ E ≤ (M₁ : ℝ) ^ c * (a : ℝ) ^ E := by nlinarith
      linarith [hWc_le.trans hle_prod]
  -- Step 2: `25 * W.card < 64 * D_tail ^ 2` by squaring `(5 / 8) * |W|^(1/2) < D_tail`.
  have h25W_lt_64D2 : 25 * W.card < 64 * D_tail ^ 2 := by
    have hlhs_nn : 0 ≤ (5 / 8 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hsq_r : (((5 / 8 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ))) ^ (2 : ℕ) < ((D_tail : ℝ)) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ h58_Dt hlhs_nn (by decide : 2 ≠ 0)
    have hWhalf_sq : ((W.card : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (W.card : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hmul_r : (25 : ℝ) * (W.card : ℝ) < 64 * ((D_tail ^ 2 : ℕ) : ℝ) := by
      have h1 : (((5 / 8 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ))) ^ (2 : ℕ) =
          (25 / 64 : ℝ) * (((W.card : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ)) := by ring
      rw [h1, hWhalf_sq] at hsq_r
      push_cast
      linarith
    exact_mod_cast hmul_r
  -- Step 3: `4096 * a ^ 2 < D_tail` via natural-number split `a ≤ 2 ^ 30` vs `2 ^ 30 < a`.
  have h4096a2_lt_D : 4096 * a ^ 2 < D_tail := by
    have hsq_lt : (4096 * a ^ 2) ^ 2 < D_tail ^ 2 := by
      by_cases ha_small : a ≤ 2 ^ 30
      · have h1 : 4096 * a ^ 2 ≤ 2 ^ 72 := by
          have ha2 : a ^ 2 ≤ (2 ^ 30) ^ 2 := Nat.pow_le_pow_left ha_small 2
          calc 4096 * a ^ 2 ≤ 4096 * (2 ^ 30) ^ 2 := Nat.mul_le_mul_left 4096 ha2
            _ = 2 ^ 72 := by decide
        have h2 : 64 * (2 ^ 72) ^ 2 ≤ 25 * (4 * 2 ^ 256) ^ 4 := by
          have hpow : 2 ^ 150 ≤ 2 ^ 256 :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 150 ≤ 256)
          have hpow1 : 2 ^ 150 ≤ (4 * 2 ^ 256) ^ 4 :=
            hpow.trans (le_trans (by omega : 2 ^ 256 ≤ 4 * 2 ^ 256)
              (Nat.le_self_pow (by decide : 4 ≠ 0) _))
          calc 64 * (2 ^ 72) ^ 2 = 2 ^ 150 := by decide
            _ ≤ (4 * 2 ^ 256) ^ 4 := hpow1
            _ ≤ 25 * (4 * 2 ^ 256) ^ 4 := by omega
        have h3 : 64 * (4096 * a ^ 2) ^ 2 < 64 * D_tail ^ 2 := by
          calc 64 * (4096 * a ^ 2) ^ 2
              ≤ 64 * (2 ^ 72) ^ 2 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h1 2)
            _ ≤ 25 * (4 * 2 ^ 256) ^ 4 := h2
            _ ≤ 25 * W.card := Nat.mul_le_mul_left 25 hW_big4
            _ < 64 * D_tail ^ 2 := h25W_lt_64D2
        exact Nat.lt_of_mul_lt_mul_left h3
      · have ha_gt : 2 ^ 30 < a := Nat.lt_of_not_le ha_small
        have ha4_pos : 0 < a ^ 4 := Nat.pos_of_ne_zero (by positivity)
        have h3 : 64 * (4096 * a ^ 2) ^ 2 < 64 * D_tail ^ 2 := by
          calc 64 * (4096 * a ^ 2) ^ 2
              = 2 ^ 30 * a ^ 4 := by ring
            _ < a * a ^ 4 := Nat.mul_lt_mul_of_pos_right ha_gt ha4_pos
            _ = a ^ 5 := by ring
            _ < W.card := ha5_lt_W
            _ ≤ 25 * W.card := by omega
            _ < 64 * D_tail ^ 2 := h25W_lt_64D2
        exact Nat.lt_of_mul_lt_mul_left h3
    by_contra hge
    have hle_sq : D_tail ^ 2 ≤ (4096 * a ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
    omega
  have ha_tail_le : subIndepNum G U_tail ≤ a := (subIndepNum_mono hUt_W).trans hW_ind
  have h8a_3D : 8 * subIndepNum G U_tail ≤ 3 * D_tail := by
    have h1 : 8 * a ≤ 3 * D_tail := by nlinarith [h4096a2_lt_D]
    exact (Nat.mul_le_mul_left 8 ha_tail_le).trans h1
  have h64_9D2 : 64 * (subIndepNum G U_tail) ^ 2 * S_tail.card ≤ 9 * D_tail ^ 2 := by
    have hSt_lt : S_tail.card < 512 * D_tail :=
      lt_of_le_of_lt (Finset.card_le_card hSt_Ut) hUt_512
    have h1 : 32768 * (subIndepNum G U_tail) ^ 2 ≤ 9 * D_tail := by
      have hsq_le : (subIndepNum G U_tail) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left ha_tail_le 2
      calc 32768 * (subIndepNum G U_tail) ^ 2
          ≤ 32768 * a ^ 2 := Nat.mul_le_mul_left 32768 hsq_le
        _ ≤ 9 * (4096 * a ^ 2) := by omega
        _ ≤ 9 * D_tail := Nat.mul_le_mul_left 9 h4096a2_lt_D.le
    calc 64 * (subIndepNum G U_tail) ^ 2 * S_tail.card
        ≤ 64 * (subIndepNum G U_tail) ^ 2 * (512 * D_tail) :=
          Nat.mul_le_mul_left _ hSt_lt.le
      _ = (32768 * (subIndepNum G U_tail) ^ 2) * D_tail := by ring
      _ ≤ (9 * D_tail) * D_tail := Nat.mul_le_mul_right _ h1
      _ = 9 * D_tail ^ 2 := by ring
  refine ⟨ha5_lt_W, h4096a2_lt_D, h8a_3D, h64_9D2, fun hWhalf_Ut => ?_⟩
  have hsq_r : (((W.card : ℝ) ^ (1 / 2 : ℝ))) ^ (2 : ℕ) ≤ ((U_tail.card : ℝ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hWhalf_Ut 2
  have hWhalf_sq : ((W.card : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (W.card : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hWhalf_sq] at hsq_r
  have hW_le_Ut2 : W.card ≤ U_tail.card ^ 2 := by exact_mod_cast hsq_r
  have h4_le : ((4 * 2 ^ 256) ^ 2) ^ 2 ≤ U_tail.card ^ 2 := by
    calc ((4 * 2 ^ 256) ^ 2) ^ 2 = (4 * 2 ^ 256) ^ 4 := by ring
      _ ≤ W.card := hW_big4
      _ ≤ U_tail.card ^ 2 := hW_le_Ut2
  by_contra hlt
  have hgt_sq : U_tail.card ^ 2 < ((4 * 2 ^ 256) ^ 2) ^ 2 :=
    Nat.pow_lt_pow_left (Nat.lt_of_not_le hlt) (by decide : 2 ≠ 0)
  omega

/-- **True `512`-Constant-Co-Density Tail Merger into Regime-II `1 / 8192` Multi-Slice `(7 / 8)`-Drop /
`((7 * α) / 8 + 1)`-Rebuilding & Operadic Flattening**:
Suppose `B_ext : Fin (s' + 1) → Finset V` is a complete blockade inside an active node `W`
(`32 ≤ K₀`, `(4 * 2 ^ 256) ^ 4 ≤ M₁`, `M₁ ≤ W.card`, `0 < c ≤ 1 / 1024`,
`(c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E`, `(M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c`,
`subIndepNum G W ≤ a`) in an `InducedFree (cycleGraph 6)` graph `G`, and its tail
`U_tail = B_ext (Fin.last s')` reaches `U_tail.card < 512 * D_tail` with
`(W.card : ℝ) ^ (1 / 2 : ℝ) ≤ (U_tail.card : ℝ)`, `(5 / 8 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) < (D_tail : ℝ)`,
and half-core `S_tail ⊆ U_tail` (`U_tail.card < 2 * S_tail.card`,
`∀ u ∈ S_tail, D_tail ≤ nondeg_{S_tail}(u)`). Then **either**:
1. **Global Polynomial Clique Closure**: `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)` (automatically
   closing whenever `subIndepNum G U_tail < 256`!),
2. **Operadic `(s' + r)`-Block Complete-Blockade Extension**:
   `∃ (r : ℕ) (X : Fin r → Finset V) (B_full : Fin (s' + r) → Finset V)` (`2 ≤ r`) with
   `IsCompleteBlockade G B_full`, `(∀ i, B_full i ⊆ W ∧ (B_full i).Nonempty)`,
   `s' + (∑ t, subCliqueNum G (X t)) ≤ subCliqueNum G W`, and
   `(W.card : ℝ) ^ c ≤ ∑ t : Fin r, ((X t).card : ℝ) ^ (2 * c)`,
3. **Linear `> |U_tail| / 8192` `(7 / 8)`-Drop Subcore Inside `S_tail`**:
   `∃ U'' ⊆ S_tail, U''.Nonempty ∧ U_tail.card < 8192 * U''.card ∧ 8 * subIndepNum G U'' ≤ 7 * subIndepNum G U_tail`, **or**
4. **Linear `> |U_tail| / 8192` Near-Maximum `((7 * α(U_tail)) / 8 + 1)`-Packing Inside `S_tail`**:
   `256 ≤ subIndepNum G U_tail` and `∃ (T_t : ℕ) (J_t : Fin T_t → Finset V)` (`1 ≤ T_t`)
   pairwise-disjoint `((7 * subIndepNum G U_tail) / 8 + 1)`-independent sets inside `S_tail`
   covering `U_tail.card < 8192 * (Finset.univ.biUnion J_t).card`. -/
theorem trueConstTail_multiSlice_or_operadicBlockade_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W S_tail : Finset V} {K₀ M₁ a s' D_tail : ℕ} {c E : ℝ}
    {B_ext : Fin (s' + 1) → Finset V}
    (hK₀ : 32 ≤ K₀)
    (hM₁ : (4 * 2 ^ 256) ^ 4 ≤ M₁)
    (hW_M₁ : M₁ ≤ W.card)
    (hc_pos : 0 < c)
    (hc_le : c ≤ 1 / 1024)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hW_act : (M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c)
    (hW_ind : subIndepNum G W ≤ a)
    (hB_props : ∀ i : Fin (s' + 1), B_ext i ⊆ W ∧ (B_ext i).Nonempty)
    (hB_blk : IsCompleteBlockade G B_ext)
    (hUt_512 : (B_ext (Fin.last s')).card < 512 * D_tail)
    (hWhalf_Ut : (W.card : ℝ) ^ (1 / 2 : ℝ) ≤ ((B_ext (Fin.last s')).card : ℝ))
    (h58_Dt : (5 / 8 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) < (D_tail : ℝ))
    (hSt_Ut : S_tail ⊆ B_ext (Fin.last s'))
    (hUt_2St : (B_ext (Fin.last s')).card < 2 * S_tail.card)
    (hSt_min : ∀ u ∈ S_tail, D_tail ≤ (S_tail.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) :
    let U_tail := B_ext (Fin.last s')
    let a_tail := subIndepNum G U_tail
    (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
    (∃ (r : ℕ) (X : Fin r → Finset V) (B_full : Fin (s' + r) → Finset V),
      2 ≤ r ∧
      (∀ t : Fin r, X t ⊆ U_tail ∧ (X t).Nonempty) ∧
      (∀ i : Fin (s' + r), B_full i ⊆ W ∧ (B_full i).Nonempty) ∧
      IsCompleteBlockade G B_full ∧
      s' + (∑ t : Fin r, subCliqueNum G (X t)) ≤ subCliqueNum G W ∧
      (W.card : ℝ) ^ c ≤ ∑ t : Fin r, ((X t).card : ℝ) ^ (2 * c)) ∨
    (∃ U'' ⊆ S_tail, U''.Nonempty ∧ U_tail.card < 8192 * U''.card ∧
      8 * subIndepNum G U'' ≤ 7 * a_tail) ∨
    (256 ≤ a_tail ∧
     ∃ (T_t : ℕ) (J_t : Fin T_t → Finset V),
       1 ≤ T_t ∧
       ((Finset.univ : Finset (Fin T_t)) : Set (Fin T_t)).PairwiseDisjoint J_t ∧
       U_tail.card < 8192 * (Finset.univ.biUnion J_t).card ∧
       (∀ t : Fin T_t,
         J_t t ⊆ S_tail ∧ G.IsIndepSet ((J_t t) : Set V) ∧
         (J_t t).card = (7 * a_tail) / 8 + 1)) := by
  let U_tail := B_ext (Fin.last s')
  let a_tail := subIndepNum G U_tail
  have hUt_W : U_tail ⊆ W := (hB_props (Fin.last s')).1
  have hUt_ne : U_tail.Nonempty := (hB_props (Fin.last s')).2
  have ha_tail_pos : 1 ≤ a_tail := one_le_subIndepNum hUt_ne
  obtain ⟨_, _, h8a_3D, h64_9D2, hUt_big_fn⟩ :=
    activeNode_trueConstTail_auto_thresholds G hK₀ hM₁ hW_M₁ hc_pos hE_pure hW_act hW_ind
      hUt_W hSt_Ut hUt_512 h58_Dt
  have hUt_big : (4 * 2 ^ 256) ^ 2 ≤ U_tail.card := hUt_big_fn hWhalf_Ut
  have hWc_le_Ut2c : (W.card : ℝ) ^ c ≤ (U_tail.card : ℝ) ^ (2 * c) := by
    have heq : (W.card : ℝ) ^ c = ((W.card : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * c) := by
      rw [← Real.rpow_mul (by positivity)]; ring_nf
    rw [heq]
    exact Real.rpow_le_rpow (by positivity) hWhalf_Ut (by linarith)
  rcases constDensity_multiSlice_packing_or_scaleFree_closure_of_inducedFree_cycleGraph_six
      hfree ha_tail_pos (rfl : subIndepNum G U_tail = a_tail)
      (by linarith : 0 < 2 * c) (by linarith : 2 * c ≤ 1 / 512)
      hUt_big hSt_Ut hUt_2St hSt_min h8a_3D h64_9D2 hUt_512 with
    hclq_Ut |
    ⟨r, X, hr_ge2, hX_props, hX_blk, hsum_rpow⟩ |
    ⟨ha_tail_256, M, Z, p, q, _, hZ_disj, hZ_props, _, hUt_2048⟩
  · left
    exact (hWc_le_Ut2c.trans hclq_Ut).trans
      (by exact_mod_cast subCliqueNum_mono hUt_W)
  · right; left
    obtain ⟨B_full, hBf_props, _, _, hBf_blk, _, hs'_add⟩ :=
      completeBlockade_extend_last G hB_props hB_blk hX_props hX_blk
    exact ⟨r, X, B_full, hr_ge2, hX_props, hBf_props, hBf_blk, hs'_add,
      hWc_le_Ut2c.trans hsum_rpow⟩
  · have hUt_8192 : 8192 ≤ U_tail.card := by
      have h2_pos : 2 ^ 13 ≤ 2 ^ 256 :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 13 ≤ 256)
      have h1 : 8192 ≤ (4 * 2 ^ 256) ^ 2 := by
        calc 8192 = 2 ^ 13 := by decide
          _ ≤ 2 ^ 256 := h2_pos
          _ ≤ 4 * 2 ^ 256 := by omega
          _ ≤ (4 * 2 ^ 256) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      exact h1.trans hUt_big
    rcases multiSlice_sevenEighthsDrop_or_nearMax_rebuilding G hUt_8192
        (by omega : 8 ≤ a_tail) (rfl : subIndepNum G U_tail = a_tail)
        hSt_Ut hZ_disj hZ_props hUt_2048 with
      ⟨U'', hU''_St, hU''_ne, _, hUt_8192_U'', h8_7⟩ |
      (⟨_, Z_h, _, _, T_h, J_h, _, hTh_pos, _, _, hZh_props, hJh_disj, hUt_8192_Jh, hJh_props⟩ |
       ⟨_, Z_c, _, _, T_c, J_c, _, hTc_pos, _, _, hZc_props, hJc_disj, hUt_8192_Jc, hJc_props⟩)
    · right; right; left
      exact ⟨U'', hU''_St, hU''_ne, hUt_8192_U'', h8_7⟩
    · right; right; right
      have hbiZh_St : Finset.univ.biUnion Z_h ⊆ S_tail :=
        Finset.biUnion_subset.mpr (fun j _ => (hZh_props j).1)
      exact ⟨ha_tail_256, T_h, J_h, hTh_pos, hJh_disj, hUt_8192_Jh,
        fun t => ⟨((hJh_props t).1).trans hbiZh_St, (hJh_props t).2.1, (hJh_props t).2.2.1⟩⟩
    · right; right; right
      have hbiZc_St : Finset.univ.biUnion Z_c ⊆ S_tail :=
        Finset.biUnion_subset.mpr (fun j _ => (hZc_props j).1)
      exact ⟨ha_tail_256, T_c, J_c, hTc_pos, hJc_disj, hUt_8192_Jc,
        fun t => ⟨((hJc_props t).1).trans hbiZc_St, (hJc_props t).2.1, (hJc_props t).2.2⟩⟩

end ClassicalTrueConstTailAndStarSection

/-! ## Part 3: Concrete `Fin 24` (`3 · K_8` Cluster Graph) Conflict-Star Heavy-Probe Witness -/

private def threeCliques24Graph : SimpleGraph (Fin 24) where
  Adj u v := u ≠ v ∧ u.1 % 3 = v.1 % 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance instDecidableThreeCliques24Adj : DecidableRel threeCliques24Graph.Adj :=
  fun u v => by
    change Decidable (u ≠ v ∧ u.1 % 3 = v.1 % 3)
    infer_instance

/-- **Concrete `Fin 24` (`3 · K_8` Cluster Graph) Ultra-Dense Conflict-Star Witness**:
Certifies an `InducedFree (cycleGraph 6)` cluster graph `3 · K_8` on `Fin 24` (`a = 3`, `T' = 8`
disjoint `3`-independent blocks `J' t = {3 t, 3 t + 1, 3 t + 2}`, `(7 * 3) / 8 + 1 = 3`) whose
`threeEighthsConflictGraph` is the complete graph `K_8` (every distinct pair conflicts, since max
cross-block complete pairs are `1 × 1` while `(3 * 3) / 8 + 1 = 2`), directly exercising
`ultraDense_threeEighthsConflict_heavyNondegStar_of_inducedFree_cycleGraph_six` at `T' = 8` to pin
a conflict-hub star with `6 ≤ S_cf.card`, heavy independent probe `H_probe ⊆ J' u_star`, and heavy
target core `U_heavy ⊆ S_cf.biUnion J'`. -/
theorem conflictStar24_heavyProbe_witness :
    ∃ (G : SimpleGraph (Fin 24)) (_ : DecidableRel G.Adj)
      (J' : Fin 8 → Finset (Fin 24))
      (u_star : Fin 8) (S_cf : Finset (Fin 8)) (H_probe U_heavy : Finset (Fin 24)),
      InducedFree (cycleGraph 6) G ∧
      subIndepNum G Finset.univ = 3 ∧
      ((Finset.univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint J' ∧
      (∀ t : Fin 8, G.IsIndepSet ((J' t) : Set (Fin 24)) ∧ (J' t).card = (7 * 3) / 8 + 1) ∧
      (∀ u v : Fin 8, u ≠ v → (threeEighthsConflictGraph G 3 J').Adj u v) ∧
      6 ≤ S_cf.card ∧
      H_probe ⊆ J' u_star ∧ H_probe.Nonempty ∧
      U_heavy ⊆ S_cf.biUnion J' ∧ U_heavy.Nonempty := by
  let J' : Fin 8 → Finset (Fin 24) :=
    fun t => Finset.univ.filter (fun u : Fin 24 => u.1 / 3 = t.1)
  have hfree : InducedFree (cycleGraph 6) threeCliques24Graph := by
    refine ⟨fun emb => ?_⟩
    have h01 : threeCliques24Graph.Adj (emb 0) (emb 1) :=
      emb.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 0 1)
    have h12 : threeCliques24Graph.Adj (emb 1) (emb 2) :=
      emb.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 1 2)
    have hne02 : emb 0 ≠ emb 2 := emb.injective.ne (by decide : (0 : Fin 6) ≠ 2)
    have h02 : threeCliques24Graph.Adj (emb 0) (emb 2) := ⟨hne02, h01.2.trans h12.2⟩
    exact (by decide : ¬ (cycleGraph 6).Adj 0 2) (emb.map_rel_iff.mp h02)
  have hdisj : ((Finset.univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint J' := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr (fun u hu1 hu2 => ?_)
    have h1 : u.1 / 3 = t₁.1 := (Finset.mem_filter.mp hu1).2
    have h2 : u.1 / 3 = t₂.1 := (Finset.mem_filter.mp hu2).2
    exact hne (Fin.ext (h1.symm.trans h2))
  have hJ'_props :
      ∀ t : Fin 8,
        threeCliques24Graph.IsIndepSet ((J' t) : Set (Fin 24)) ∧
        (J' t).card = (7 * 3) / 8 + 1 := by
    intro t
    refine ⟨?_, by revert t; decide⟩
    intro x hx y hy hne hadj
    have hx_div : x.1 / 3 = t.1 := (Finset.mem_filter.mp hx).2
    have hy_div : y.1 / 3 = t.1 := (Finset.mem_filter.mp hy).2
    have hmod : x.1 % 3 = y.1 % 3 := hadj.2
    exact hne (Fin.ext (by omega))
  have hind_eq : subIndepNum threeCliques24Graph Finset.univ = 3 := by
    apply le_antisymm
    · obtain ⟨I, _, hI_ind, hI_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum threeCliques24Graph Finset.univ
      rw [← hI_card]
      let mod3 : Fin 24 → Fin 3 := fun u => ⟨u.1 % 3, Nat.mod_lt _ (by decide)⟩
      have hinj : Set.InjOn mod3 (I : Set (Fin 24)) := by
        intro x hx y hy hmod
        have hrem : x.1 % 3 = y.1 % 3 := congrArg Fin.val hmod
        by_contra hne
        exact hI_ind hx hy hne ⟨hne, hrem⟩
      calc I.card = (I.image mod3).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 3 := by simp
    · have h0 := card_le_subIndepNum_of_subset (Finset.subset_univ (J' 0)) (hJ'_props 0).1
      rw [(hJ'_props 0).2] at h0
      exact h0
  have hall_cf : ∀ u v : Fin 8, u ≠ v →
      (threeEighthsConflictGraph threeCliques24Graph 3 J').Adj u v := by
    intro u v hne
    refine ⟨hne, ?_⟩
    rintro ⟨A', hA', B', _, hAc, hBc, _, hadj_cp⟩
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
    obtain ⟨a₁, ha₁, a₂, ha₂, hne_a⟩ := Finset.one_lt_card.mp (by omega : 1 < A'.card)
    have h1 : a₁.1 % 3 = b.1 % 3 := (hadj_cp a₁ ha₁ b hb).2
    have h2 : a₂.1 % 3 = b.1 % 3 := (hadj_cp a₂ ha₂ b hb).2
    have hd1 : a₁.1 / 3 = u.1 := (Finset.mem_filter.mp (hA' ha₁)).2
    have hd2 : a₂.1 / 3 = u.1 := (Finset.mem_filter.mp (hA' ha₂)).2
    exact hne_a (Fin.ext (by omega))
  open Classical in
  have hultra :
      8 * ((Finset.univ : Finset (Fin 8)).offDiag.filter
        (fun p => ¬ (threeEighthsConflictGraph threeCliques24Graph 3 J').Adj p.1 p.2)).card ≤
          8 ^ 2 := by
    have hzero :
        ((Finset.univ : Finset (Fin 8)).offDiag.filter
          (fun p => ¬ (threeEighthsConflictGraph threeCliques24Graph 3 J').Adj p.1 p.2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨u, v⟩ hp hnadj
      exact hnadj (hall_cf u v (Finset.mem_offDiag.mp hp).2.2)
    rw [hzero]; decide
  open Classical in
  obtain ⟨u_star, S_cf, H_probe, U_heavy, _, h3_4, _, _, _, hH_sub, hH_gt, _, hU_sub, hU_gt, _, _⟩ :=
    ultraDense_threeEighthsConflict_heavyNondegStar_of_inducedFree_cycleGraph_six
      hfree (le_refl 8) (fun t => Finset.subset_univ (J' t)) hdisj
      (fun t => (hJ'_props t).1) (fun t => (hJ'_props t).2) hultra
  exact ⟨threeCliques24Graph, instDecidableThreeCliques24Adj, J', u_star, S_cf, H_probe, U_heavy,
    hfree, hind_eq, hdisj, hJ'_props, hall_cf, by omega,
    hH_sub, Finset.card_pos.mp (by omega), hU_sub, Finset.card_pos.mp (by omega)⟩

end TruthMines.ErdosHajnal
