/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.PrefixFreeTwoWingAndTripledTourReduction

/-!
# Constructive Maximal-Root Antichain Two-Wing Partition and Scheduled Descent Trajectory

In `PrefixFreeTwoWingAndTripledTourReduction.lean` (Module 25),
`scheduled_prefixFree_twoWing_abandon_or_absorb` removed both the `W_pre` prefix closeness barrier
and the `25 ≤ K_L + K_R` group-size threshold, but still quantified universally over the internal
Steiner-branch cut data `(w_br, P_br_pre, E_br_suf, D, P_in)` at the base-frozen state `σ_fr`.

This module constructs that partition **unconditionally** for every strictly positive-cost
multicast game and assembles the complete finite scheduled two-wing descent trajectory from any
`E_opt`-supported start `σ₀` to a pure Nash equilibrium `σ_star`:

1. **Non-Frozen Rooted Arborescence Coincidence at `IsBaseFrozenLocalMin`
   (`isBaseFrozenLocalMin_posCost_dropUntil_eq`, `exists_isEoptLocalMin_confined`)**:
   Proves that at every `IsBaseFrozenLocalMin E_base i_freeze σ` state of a strictly positive-cost
   multicast game, any two non-frozen players `a, b ≠ i_freeze` sharing a vertex `u` traverse the
   **exact same walk** `((σ a).1).dropUntil u = castDstWalk _ (((σ b).1).dropUntil u)` to the sink,
   so the union of non-frozen paths forms a strict rooted arborescence.
2. **Constructive Maximal-Arborescence-Root Antichain Partition
   (`exists_baseFrozen_maximalRoot_twoWing_partition`,
   `scheduled_concrete_twoWing_abandon_or_absorb`)**:
   Forms the global candidate pool `Pool = ⋃_{s < K} S_cand(s)` of all vertices on any wing anchor
   `q s` (`s < K = K_L + K_R`) with prefix shared payment `≤ (1 / 32) * C₀`, and selects for each
   anchor `t < K` the furthest-downstream element `w_br t ∈ Pool ∩ (σ_fr (q t)).1.support`
   (minimizing remaining `dropUntil` length). Proves:
   - `w_br t ≠ r` for every `t < K` (since `playerCost σ_fr (q t) ≥ (247 / 256) * C₀ > C₀ / 32`);
   - the **antichain property**: no non-frozen player `p ≠ i` can visit two distinct roots
     `w_br t₁ ≠ w_br t₂`;
   - the **cross-wing prefix shared-payment bound** `≤ (1 / 8) * C₀` for every `t < K`
     (`1 / 32 + 3 / 32 = 1 / 8`);
   - a **pairwise-disjoint non-frozen visitor partition** `D : ℕ → Finset Player` with `q t ∈ D t`
     (`1 ≤ (D t).card`) covering all non-frozen visitors of `{w_br t | t < K}`;
   - **downstream-of-`E_ext` exclusion**: no root `w_br t` can lie on a suffix of `σ_fr i`
     disjoint from `E_ext` inside `E_base` (`7 / 8 > 9 / 256`); and
   - **unconditional outgoing root-edge deletion**: the first outgoing arborescence edge
     `e_root t` of `w_br t` satisfies `G.edgeLoad τ_abs (e_root t) = 0` whenever
     `e_root t ∉ (⋃_{s < m} Q_step s) ∪ pathEdgeFinset (σ_act i)`.
3. **Complete Finite Unconditional Scheduled Two-Wing Descent Trajectory
   (`exists_scheduled_twoWing_trajectory_equilibrium`)**:
   Couples `exists_activeSuffix_single_zeroLoad_ear_of_isEoptLocalMin_not_nash`,
   `tripledTour_twoSided_wrapAround_playerCost_le`, `wrapAround_wing_truncation`,
   `fullGame_wrapAround_trajectory_cost_le`, and `scheduled_concrete_twoWing_abandon_or_absorb`
   into a finite potential-decreasing trajectory `σ 0, σ 1, …, σ T` reaching a pure Nash
   equilibrium `σ T` with `IsEoptLocalMin E_opt (σ t)` at every step, zero boundary-hitting
   scale-`≥ 2` activations (`0 < leftHarmonicStart` and `rightHarmonicEnd < 3 * n`), and
   cumulative full-game wrap-around external ear cost `≤ (128 / 11) * G.socialCost (σ 0)`.
-/

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section NonFrozenArborescenceAtBaseFrozenMin

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private lemma castDstWalk_isPath_mra {x y z : V} (hyz : y = z) {w : G.graph.Walk x y}
    (hw : w.IsPath) : (G.castDstWalk hyz w).IsPath := by
  subst hyz; exact hw

private lemma castDstWalk_length_mra {x y z : V} (hyz : y = z) (w : G.graph.Walk x y) :
    (G.castDstWalk hyz w).length = w.length := by
  subst hyz; rfl

private lemma castDstWalk_trans_mra {x y z w₀ : V} (hyz : y = z) (hzw : z = w₀)
    (p : G.graph.Walk x y) :
    G.castDstWalk hzw (G.castDstWalk hyz p) = G.castDstWalk (hyz.trans hzw) p := by
  subst hyz; subst hzw; rfl

private lemma castDstWalk_inj_mra {x y z : V} (hyz : y = z)
    {w₁ w₂ : G.graph.Walk x y}
    (h : G.castDstWalk hyz w₁ = G.castDstWalk hyz w₂) : w₁ = w₂ := by
  subst hyz; exact h
private lemma castDstWalk_cons_mra {x w y z : V} (hyz : y = z)
    (hadj : G.graph.Adj x w) (rest : G.graph.Walk w y) :
    G.castDstWalk hyz (Walk.cons hadj rest) = Walk.cons hadj (G.castDstWalk hyz rest) := by
  subst hyz; rfl

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_append_dropUntil_eq_mra {H : SimpleGraph V}
    {x v z : V} (w₁ : H.Walk x v) (w₂ : H.Walk v z)
    (hp : (w₁.append w₂).IsPath)
    (hv : v ∈ (w₁.append w₂).support) :
    (w₁.append w₂).dropUntil v hv = w₂ := by
  induction w₁ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons hadj rest => simp
  | @cons a b v hadj w₁' ih =>
    have hp' : (Walk.cons hadj (w₁'.append w₂)).IsPath := by
      simpa only [Walk.cons_append] using hp
    have hnot_a : a ∉ (w₁'.append w₂).support := (Walk.cons_isPath_iff hadj _).mp hp' |>.2
    have hv_mem : v ∈ (w₁'.append w₂).support := by
      rw [Walk.support_append, List.mem_append]
      exact Or.inl (Walk.end_mem_support w₁')
    have hva : a ≠ v := fun h ↦ hnot_a (h ▸ hv_mem)
    change (Walk.cons hadj (w₁'.append w₂)).dropUntil v _ = w₂
    simp only [Walk.dropUntil, hva, ↓reduceDIte]
    exact ih w₂ ((Walk.cons_isPath_iff hadj _).mp hp').1 hv_mem

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_dropUntil_eq_of_append_mra {H : SimpleGraph V}
    {x v z : V} (w₁ : H.Walk x v) (w₂ : H.Walk v z)
    {p : H.Walk x z} (hp : p.IsPath) (heq : p = w₁.append w₂)
    (hv : v ∈ p.support) :
    p.dropUntil v hv = w₂ := by
  subst heq
  exact isPath_append_dropUntil_eq_mra w₁ w₂ hp hv

/-- **Exact Suffix Coincidence at Shared Non-Frozen Vertices of `IsBaseFrozenLocalMin` States**:
In any strictly positive-cost multicast game (`∀ e ∈ G.graph.edgeSet, 0 < G.cost e`,
`∀ i, G.dst i = r`), at *every* `IsBaseFrozenLocalMin E_base i_freeze σ` state, any two
non-frozen players `a, b ≠ i_freeze` visiting a common vertex `u` follow the **exact same walk**
`((σ a).1).dropUntil u hua = G.castDstWalk _ (((σ b).1).dropUntil u hub)` from `u` to `r`. -/
theorem isBaseFrozenLocalMin_posCost_dropUntil_eq
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_base : Set (Sym2 V)} {i_freeze : Player} {σ : G.Profile}
    (hmin : G.IsBaseFrozenLocalMin E_base i_freeze σ)
    {a b : Player} (ha_ne : a ≠ i_freeze) (hb_ne : b ≠ i_freeze)
    {u : V} (hua : u ∈ (σ a).1.support) (hub : u ∈ (σ b).1.support) :
    (σ a).1.dropUntil u hua =
      G.castDstWalk ((hmulticast b).trans (hmulticast a).symm) ((σ b).1.dropUntil u hub) := by
  have hdst_ab : G.dst a = G.dst b := (hmulticast a).trans (hmulticast b).symm
  have hnil_of_end :
      ∀ {p : Player} (hp : r ∈ (σ p).1.support),
        G.castDstWalk (hmulticast p) ((σ p).1.dropUntil r hp) = Walk.nil := by
    intro p hp
    have hpath : (G.castDstWalk (hmulticast p) ((σ p).1.dropUntil r hp)).IsPath :=
      G.castDstWalk_isPath_mra (hmulticast p) ((σ p).2.dropUntil hp)
    cases hw : G.castDstWalk (hmulticast p) ((σ p).1.dropUntil r hp) with
    | nil => rfl
    | cons hadj rest =>
      rw [hw, Walk.cons_isPath_iff] at hpath
      exact False.elim (hpath.2 (Walk.end_mem_support rest))
  suffices haux :
      ∀ (k : ℕ) {u₀ : V} (ha₀ : u₀ ∈ (σ a).1.support) (hb₀ : u₀ ∈ (σ b).1.support),
        ((σ a).1.dropUntil u₀ ha₀).length ≤ k →
        (σ a).1.dropUntil u₀ ha₀ =
          G.castDstWalk hdst_ab.symm ((σ b).1.dropUntil u₀ hb₀) from
    haux _ hua hub le_rfl
  intro k
  induction k with
  | zero =>
    intro u₀ ha₀ hb₀ hlen0
    have hur : r = u₀ := by
      cases hw : (σ a).1.dropUntil u₀ ha₀ with
      | nil => exact (hmulticast a).symm
      | cons hadj rest =>
        rw [hw, Walk.length_cons] at hlen0
        omega
    subst hur
    apply G.castDstWalk_inj_mra (hmulticast a)
    rw [hnil_of_end ha₀,
        G.castDstWalk_trans_mra hdst_ab.symm (hmulticast a),
        show hdst_ab.symm.trans (hmulticast a) = hmulticast b from Subsingleton.elim _ _,
        hnil_of_end hb₀]
  | succ m ih =>
    intro u₀ ha₀ hb₀ hlen
    cases hSa : (σ a).1.dropUntil u₀ ha₀ with
    | nil =>
      rw [← hSa]
      exact ih ha₀ hb₀ (by rw [hSa]; exact Nat.zero_le m)
    | @cons _ v _ hadj_a rest_a =>
      have hlen_rest : rest_a.length ≤ m := by
        rw [hSa, Walk.length_cons] at hlen; omega
      have ha_split :
          (σ a).1 =
            (((σ a).1.takeUntil u₀ ha₀).append (Walk.cons hadj_a Walk.nil)).append rest_a := by
        calc (σ a).1
            = ((σ a).1.takeUntil u₀ ha₀).append ((σ a).1.dropUntil u₀ ha₀) :=
              (Walk.take_spec (σ a).1 ha₀).symm
          _ = ((σ a).1.takeUntil u₀ ha₀).append (Walk.cons hadj_a rest_a) := by rw [hSa]
          _ = (((σ a).1.takeUntil u₀ ha₀).append (Walk.cons hadj_a Walk.nil)).append rest_a := by
              rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      have hva : v ∈ (σ a).1.support := by
        rw [ha_split, Walk.support_append, List.mem_append]
        exact Or.inl (Walk.end_mem_support _)
      have hdrop_va : (σ a).1.dropUntil v hva = rest_a :=
        isPath_dropUntil_eq_of_append_mra _ rest_a (σ a).2 ha_split hva
      have he0_Sa : s(u₀, v) ∈ ((σ a).1.dropUntil u₀ ha₀).edges := by
        rw [hSa, Walk.edges_cons]; exact List.mem_cons_self
      have hc_pos : 0 < G.cost s(u₀, v) := hpos s(u₀, v) (G.graph.mem_edgeSet.mpr hadj_a)
      have he0_b : s(u₀, v) ∈ G.pathEdgeFinset (σ b) :=
        (G.isBaseFrozenLocalMin_shared_vertex_suffix_eq hmin hb_ne ha_ne hdst_ab.symm hb₀ ha₀).2
          s(u₀, v) he0_Sa hc_pos
      have he0_b_edges : s(u₀, v) ∈ (σ b).1.edges := (G.mem_pathEdgeFinset (σ b) _).mp he0_b
      rw [← Walk.take_spec (σ b).1 hb₀, Walk.edges_append, List.mem_append] at he0_b_edges
      rcases he0_b_edges with he_take | he_drop
      · have hvb_take : v ∈ ((σ b).1.takeUntil u₀ hb₀).support :=
          Walk.snd_mem_support_of_mem_edges _ he_take
        let take_b := (σ b).1.takeUntil u₀ hb₀
        let drop_b := (σ b).1.dropUntil u₀ hb₀
        have hb_full :
            (σ b).1 = (take_b.takeUntil v hvb_take).append
              ((take_b.dropUntil v hvb_take).append drop_b) := by
          calc (σ b).1
              = take_b.append drop_b := (Walk.take_spec (σ b).1 hb₀).symm
            _ = ((take_b.takeUntil v hvb_take).append (take_b.dropUntil v hvb_take)).append drop_b := by
                rw [Walk.take_spec take_b hvb_take]
            _ = (take_b.takeUntil v hvb_take).append
                ((take_b.dropUntil v hvb_take).append drop_b) := by
                rw [Walk.append_assoc]
        have hvb' : v ∈ (σ b).1.support := by
          rw [← Walk.take_spec (σ b).1 hb₀, Walk.support_append, List.mem_append]
          exact Or.inl hvb_take
        have hdrop_vb :
            (σ b).1.dropUntil v hvb' = (take_b.dropUntil v hvb_take).append drop_b :=
          isPath_dropUntil_eq_of_append_mra _ _ (σ b).2 hb_full hvb'
        have hpay_vb_gt :
            G.walkSharedPay σ drop_b < G.walkSharedPay σ ((σ b).1.dropUntil v hvb') := by
          have hpath_vb : ((σ b).1.dropUntil v hvb').IsPath := (σ b).2.dropUntil hvb'
          rw [hdrop_vb] at hpath_vb ⊢
          rw [G.walkSharedPay_append_of_isPath σ _ drop_b hpath_vb]
          cases hmid : take_b.dropUntil v hvb_take with
          | nil =>
            exact False.elim (hadj_a.ne rfl)
          | @cons _ w₁ _ hadj_m rest_m =>
            have hm_path : (Walk.cons hadj_m rest_m).IsPath := by
              rw [← hmid]; exact hpath_vb.of_append_left
            rw [G.walkSharedPay_cons_of_isPath σ hadj_m rest_m hm_path]
            have hcm : 0 < G.cost s(v, w₁) := hpos s(v, w₁) (G.graph.mem_edgeSet.mpr hadj_m)
            have hem_mem : s(v, w₁) ∈ G.pathEdgeFinset (σ b) := by
              rw [G.mem_pathEdgeFinset, hb_full, hmid, Walk.edges_append, Walk.edges_append,
                  Walk.edges_cons]
              exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
            have hlm : (0 : ℝ) < (G.edgeLoad σ s(v, w₁) : ℝ) :=
              Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem hem_mem)
            have hdiv_m : 0 < G.cost s(v, w₁) / (G.edgeLoad σ s(v, w₁) : ℝ) :=
              div_pos hcm hlm
            linarith [G.walkSharedPay_nonneg σ rest_m]
        have hpay_ua_gt :
            G.walkSharedPay σ ((σ a).1.dropUntil v hva) <
              G.walkSharedPay σ ((σ a).1.dropUntil u₀ ha₀) := by
          have hpath_ua : ((σ a).1.dropUntil u₀ ha₀).IsPath := (σ a).2.dropUntil ha₀
          rw [hSa] at hpath_ua ⊢
          rw [hdrop_va, G.walkSharedPay_cons_of_isPath σ hadj_a rest_a hpath_ua]
          have hea_mem : s(u₀, v) ∈ G.pathEdgeFinset (σ a) := by
            rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ a).1 ha₀, Walk.edges_append]
            exact List.mem_append_right _ he0_Sa
          have hla : (0 : ℝ) < (G.edgeLoad σ s(u₀, v) : ℝ) :=
            Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem hea_mem)
          have hdiv_a : 0 < G.cost s(u₀, v) / (G.edgeLoad σ s(u₀, v) : ℝ) :=
            div_pos hc_pos hla
          linarith
        have heq_u :=
          (G.isBaseFrozenLocalMin_shared_vertex_suffix_eq hmin ha_ne hb_ne hdst_ab ha₀ hb₀).1
        have heq_v :=
          (G.isBaseFrozenLocalMin_shared_vertex_suffix_eq hmin ha_ne hb_ne hdst_ab hva hvb').1
        dsimp only [drop_b] at hpay_vb_gt
        linarith
      · have hSb_path : ((σ b).1.dropUntil u₀ hb₀).IsPath := (σ b).2.dropUntil hb₀
        cases hSb : (σ b).1.dropUntil u₀ hb₀ with
        | nil =>
          rw [hSb] at he_drop; simp at he_drop
        | @cons _ v' _ hadj_b rest_b =>
          rw [hSb] at hSb_path he_drop
          have hu0_not_rest : u₀ ∉ rest_b.support :=
            (Walk.cons_isPath_iff hadj_b rest_b).mp hSb_path |>.2
          rw [Walk.edges_cons, List.mem_cons] at he_drop
          have hvv' : v' = v := by
            rcases he_drop with hsym | hmem_rest
            · rcases Sym2.eq_iff.mp hsym with ⟨_, h1⟩ | ⟨h1, _⟩
              · exact h1.symm
              · exact False.elim (hadj_b.ne h1)
            · exact False.elim (hu0_not_rest (Walk.fst_mem_support_of_mem_edges rest_b hmem_rest))
          subst v'
          have hb_split :
              (σ b).1 =
                (((σ b).1.takeUntil u₀ hb₀).append (Walk.cons hadj_b Walk.nil)).append rest_b := by
            calc (σ b).1
                = ((σ b).1.takeUntil u₀ hb₀).append ((σ b).1.dropUntil u₀ hb₀) :=
                  (Walk.take_spec (σ b).1 hb₀).symm
              _ = ((σ b).1.takeUntil u₀ hb₀).append (Walk.cons hadj_b rest_b) := by rw [hSb]
              _ = (((σ b).1.takeUntil u₀ hb₀).append (Walk.cons hadj_b Walk.nil)).append rest_b := by
                  rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
          have hvb : v ∈ (σ b).1.support := by
            rw [hb_split, Walk.support_append, List.mem_append]
            exact Or.inl (Walk.end_mem_support _)
          have hdrop_vb : (σ b).1.dropUntil v hvb = rest_b :=
            isPath_dropUntil_eq_of_append_mra _ rest_b (σ b).2 hb_split hvb
          have hih := ih hva hvb (by rw [hdrop_va]; exact hlen_rest)
          rw [hdrop_va, hdrop_vb] at hih
          rw [G.castDstWalk_cons_mra hdst_ab.symm hadj_b rest_b, hih]

/-- **`E_opt`-Confined Potential Relaxation (`exists_isEoptLocalMin_confined`)**:
From any starting profile `σ₀`, minimizing `rosenthalPotential` over all profiles `τ` satisfying
`EoptConfined E_opt σ₀ τ` yields an `IsEoptLocalMin E_opt σ` profile `σ` confined to
`supp(σ₀) ∪ E_opt` with `rosenthalPotential σ ≤ rosenthalPotential σ₀`. -/
theorem exists_isEoptLocalMin_confined
    (E_opt : Set (Sym2 V)) (σ₀ : G.Profile) :
    ∃ σ : G.Profile,
      G.EoptConfined E_opt σ₀ σ ∧
      G.IsEoptLocalMin E_opt σ ∧
      G.rosenthalPotential σ ≤ G.rosenthalPotential σ₀ := by
  let S_adm : Finset G.Profile :=
    univ.filter fun τ : G.Profile ↦ G.EoptConfined E_opt σ₀ τ
  have hself : G.EoptConfined E_opt σ₀ σ₀ := fun p _ he ↦ Or.inl ⟨p, he⟩
  have hne : S_adm.Nonempty := ⟨σ₀, mem_filter.mpr ⟨mem_univ σ₀, hself⟩⟩
  obtain ⟨σ, hσ_mem, hσ_min⟩ := exists_min_image S_adm G.rosenthalPotential hne
  have hconf₀ : G.EoptConfined E_opt σ₀ σ := (mem_filter.mp hσ_mem).2
  refine ⟨σ, hconf₀, ?_, hσ_min σ₀ (mem_filter.mpr ⟨mem_univ σ₀, hself⟩)⟩
  intro τ hconf_σ
  refine hσ_min τ (mem_filter.mpr ⟨mem_univ τ, fun p e he ↦ ?_⟩)
  rcases hconf_σ p e he with ⟨q, heq⟩ | hopt
  · exact hconf₀ q e heq
  · exact Or.inr hopt

end NonFrozenArborescenceAtBaseFrozenMin

section MaximalRootAntichainTwoWingPartition

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] G in
private lemma mem_support_of_mem_sym2_of_mem_edges_mra {H : SimpleGraph V}
    {x y v : V} {e : Sym2 V} (w : H.Walk x y) (he : e ∈ w.edges) (hv : v ∈ e) :
    v ∈ w.support := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Walk.fst_mem_support_of_mem_edges w he
    · exact Walk.snd_mem_support_of_mem_edges w he

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] G in
private lemma walk_non_nil_first_edge_mra {H : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) (w : H.Walk x y) :
    ∃ (e : Sym2 V) (rest : List (Sym2 V)), w.edges = e :: rest ∧ x ∈ e := by
  cases w with
  | nil => exact False.elim (hxy rfl)
  | @cons _ nxt _ hadj tail =>
    exact ⟨s(x, nxt), tail.edges, rfl, Sym2.mem_mk_left x nxt⟩

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma dropUntil_edges_congr_vertex_mra {H : SimpleGraph V}
    {x z u₁ u₂ : V} (p : H.Walk x z) (heq : u₁ = u₂)
    (h₁ : u₁ ∈ p.support) (h₂ : u₂ ∈ p.support) :
    (p.dropUntil u₁ h₁).edges = (p.dropUntil u₂ h₂).edges := by
  subst heq; rfl

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma takeUntil_start_eq_nil_mra {H : SimpleGraph V}
    {x y : V} (w : H.Walk x y) (hx : x ∈ w.support) :
    w.takeUntil x hx = Walk.nil := by
  cases w with
  | nil => rfl
  | cons hadj rest => simp [Walk.takeUntil]

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_takeUntil_disjoint_dropUntil_mra {H : SimpleGraph V}
    {x y u : V} {w : H.Walk x y} (hw : w.IsPath) (hu : u ∈ w.support) :
    Disjoint (w.takeUntil u hu).edges.toFinset (w.dropUntil u hu).edges.toFinset := by
  have hnodup : w.edges.Nodup := hw.edges_nodup
  rw [← Walk.take_spec w hu, Walk.edges_append, List.nodup_append] at hnodup
  rw [Finset.disjoint_left]
  intro e he1 he2
  exact hnodup.2.2 e (List.mem_toFinset.mp he1) e (List.mem_toFinset.mp he2) rfl

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_dropUntil_length_le_and_eq_mra {H : SimpleGraph V}
    {s d x y : V} {p : H.Walk s d} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy_sub : y ∈ (p.dropUntil x hx).support)
    (hy : y ∈ p.support) :
    (p.dropUntil y hy).length ≤ (p.dropUntil x hx).length ∧
      ((p.dropUntil y hy).length = (p.dropUntil x hx).length → y = x) := by
  let sub := p.dropUntil x hx
  have hp_eq :
      p = ((p.takeUntil x hx).append (sub.takeUntil y hy_sub)).append (sub.dropUntil y hy_sub) := by
    calc p
        = (p.takeUntil x hx).append sub := (Walk.take_spec p hx).symm
      _ = (p.takeUntil x hx).append ((sub.takeUntil y hy_sub).append (sub.dropUntil y hy_sub)) := by
          rw [Walk.take_spec sub hy_sub]
      _ = ((p.takeUntil x hx).append (sub.takeUntil y hy_sub)).append (sub.dropUntil y hy_sub) := by
          rw [← Walk.append_assoc]
  have hdrop_y : p.dropUntil y hy = sub.dropUntil y hy_sub :=
    isPath_dropUntil_eq_of_append_mra _ _ hp hp_eq hy
  have hlen_sub :
      (p.dropUntil x hx).length = (sub.takeUntil y hy_sub).length + (p.dropUntil y hy).length := by
    change sub.length = (sub.takeUntil y hy_sub).length + (p.dropUntil y hy).length
    rw [hdrop_y]
    have hsp := congrArg Walk.length (Walk.take_spec sub hy_sub).symm
    rwa [Walk.length_append] at hsp
  refine ⟨by omega, fun heq_len ↦ ?_⟩
  have htk0 : (sub.takeUntil y hy_sub).length = 0 := by omega
  cases htk : sub.takeUntil y hy_sub with
  | nil => rfl
  | cons hadj rest =>
    rw [htk, Walk.length_cons] at htk0
    omega

omit [Fintype V] [Fintype Player] [DecidableEq Player] G in
private lemma isPath_dichotomy_dropUntil_mra {H : SimpleGraph V}
    {s d x y : V} {p : H.Walk s d} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    y ∈ (p.dropUntil x hx).support ∨ x ∈ (p.dropUntil y hy).support := by
  have hmem : y ∈ ((p.takeUntil x hx).append (p.dropUntil x hx)).support := by
    rwa [Walk.take_spec p hx]
  rw [Walk.support_append, List.mem_append] at hmem
  rcases hmem with hy_tk | hy_dr
  · let tk := p.takeUntil x hx
    have hp_eq :
        p = (tk.takeUntil y hy_tk).append ((tk.dropUntil y hy_tk).append (p.dropUntil x hx)) := by
      calc p
          = tk.append (p.dropUntil x hx) := (Walk.take_spec p hx).symm
        _ = ((tk.takeUntil y hy_tk).append (tk.dropUntil y hy_tk)).append (p.dropUntil x hx) := by
            rw [Walk.take_spec tk hy_tk]
        _ = (tk.takeUntil y hy_tk).append ((tk.dropUntil y hy_tk).append (p.dropUntil x hx)) := by
            rw [Walk.append_assoc]
    have hdrop_y :
        p.dropUntil y hy = (tk.dropUntil y hy_tk).append (p.dropUntil x hx) :=
      isPath_dropUntil_eq_of_append_mra _ _ hp hp_eq hy
    refine Or.inr ?_
    rw [hdrop_y, Walk.support_append, List.mem_append]
    exact Or.inl (Walk.end_mem_support _)
  · exact Or.inl (List.mem_of_mem_tail hy_dr)

/-- **Constructive Maximal-Arborescence-Root Antichain Partition Theorem**:
At any `IsBaseFrozenLocalMin E_base i σ_fr` state of a strictly positive-cost multicast game where
the frozen activator `i` carries a load-`1` external edge set `E_ext ⊆ pathEdgeFinset (σ_fr i)` of
cost `C₀ = ∑ e ∈ E_ext, G.cost e ≥ 256^α` (`α ≥ 2`) and `K` pairwise-distinct non-frozen anchors
`q 0, …, q (K - 1) ≠ i` satisfy:
- `G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤ (9 / 256) * 256^α`, and
- `|G.playerCost σ_fr (q t₁) - G.playerCost σ_fr (q t₂)| ≤ (3 / 32) * 256^α`,

selecting for each `t < K` the furthest-downstream vertex `w_br t` on `(σ_fr (q t)).1` from the
global `≤ (1 / 32) * C₀` prefix-payment candidate pool constructs `(w_br, P_br_pre, E_br_suf, D, P_in)`
and outgoing root edges `e_root : ℕ → Sym2 V` satisfying **every** hypothesis of
`scheduled_prefixFree_twoWing_abandon_or_absorb` together with `1 ≤ (D t).card`, outgoing root-edge
exclusivity, and downstream-of-`E_ext` exclusion. -/
theorem exists_baseFrozen_maximalRoot_twoWing_partition
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_base : Set (Sym2 V)} {i : Player} {σ_fr : G.Profile}
    (hmin_fr : G.IsBaseFrozenLocalMin E_base i σ_fr)
    (E_ext : Finset (Sym2 V))
    (hExt_sub_fr : E_ext ⊆ G.pathEdgeFinset (σ_fr i))
    (hExt_not_base : ∀ e ∈ E_ext, e ∉ E_base)
    (hExt_load1 : ∀ e ∈ E_ext, G.edgeLoad σ_fr e = 1)
    {α : ℕ}
    (hExt_cls : (256 : ℝ) ^ α ≤ ∑ e ∈ E_ext, G.cost e)
    (K : ℕ) (q : ℕ → Player)
    (hq_ne_i : ∀ t < K, q t ≠ i)
    (hq_inj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → q t₁ = q t₂ → t₁ = t₂)
    (hhom_i : ∀ t < K,
      G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α)
    (hanchor_gap : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K →
      |G.playerCost σ_fr (q t₁) - G.playerCost σ_fr (q t₂)| ≤ (3 / 32 : ℝ) * (256 : ℝ) ^ α) :
    let C₀ : ℝ := ∑ e ∈ E_ext, G.cost e
    ∃ (w_br : ℕ → V)
      (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t))
      (E_br_suf : ℕ → Finset (Sym2 V))
      (D : ℕ → Finset Player)
      (P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
      (e_root : ℕ → Sym2 V),
      (∀ t < K, 1 ≤ (D t).card ∧ q t ∈ D t) ∧
      (∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂)) ∧
      (∀ t < K, i ∉ D t) ∧
      (∀ t < K, w_br t ∈ (σ_fr (q t)).1.support ∧ w_br t ≠ r) ∧
      (∀ t < K, ∀ y ∈ (σ_fr (q t)).1.support,
        (∀ hy : y ∈ (σ_fr (q t)).1.support,
          G.walkSharedPay σ_fr (((σ_fr (q t)).1).takeUntil y hy) ≤ (1 / 32 : ℝ) * C₀) →
        ∀ hy : y ∈ (σ_fr (q t)).1.support,
          w_br t ∈ (((σ_fr (q t)).1).dropUntil y hy).support) ∧
      (∀ t < K, (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr (q t))) ∧
      (∀ t < K, G.pathEdgeFinset (σ_fr (q t)) ⊆ (P_br_pre t).edges.toFinset ∪ E_br_suf t) ∧
      (∀ t < K,
        (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) ≤
          (1 / 8 : ℝ) * C₀) ∧
      (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr p)) ∧
      (∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
        E_br_suf t ⊆ G.pathEdgeFinset (σ_fr p)) ∧
      (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) ∧
      (∀ t < K, e_root t ∈ E_br_suf t ∧ w_br t ∈ e_root t) ∧
      (∀ t < K, ∀ p : Player, p ≠ i → e_root t ∈ G.pathEdgeFinset (σ_fr p) →
        ∃ s < K, p ∈ D s) ∧
      (∀ t < K, ∀ (s : ℕ) (hs : s < K) (p : Player) (hp : p ∈ D s),
        e_root t ∉ (P_in s hs p hp).edges.toFinset) ∧
      (∀ t < K, ∀ s < K, e_root t ∉ (P_br_pre s).edges.toFinset) ∧
      (∀ t < K, ∀ hi_wb : w_br t ∈ (σ_fr i).1.support,
        ¬ (∀ e ∈ (((σ_fr i).1).dropUntil (w_br t) hi_wb).edges, e ∈ E_base)) := by
  intro C₀
  have hpow_pos : (0 : ℝ) < (256 : ℝ) ^ α := by positivity
  have hC0_pos : 0 < C₀ := lt_of_lt_of_le hpow_pos hExt_cls
  have hci_ge_C0 : C₀ ≤ G.playerCost σ_fr i := by
    unfold ShapleyNetworkGame.playerCost
    have hnn : ∀ e ∈ G.pathEdgeFinset (σ_fr i), 0 ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
      fun e _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
    calc C₀
        = ∑ e ∈ E_ext, G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
          refine sum_congr rfl fun e he ↦ ?_
          rw [hExt_load1 e he, Nat.cast_one, div_one]
      _ ≤ ∑ e ∈ G.pathEdgeFinset (σ_fr i), G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hExt_sub_fr (fun e he _ ↦ hnn e he)
  let S_cand : ℕ → Finset V := fun s ↦
    ((σ_fr (q s)).1.support.toFinset).filter fun x ↦
      ∀ hx : x ∈ (σ_fr (q s)).1.support,
        G.walkSharedPay σ_fr (((σ_fr (q s)).1).takeUntil x hx) ≤ (1 / 32 : ℝ) * C₀
  let Pool : Finset V := (range K).biUnion S_cand
  let dropLen : Player → V → ℕ := fun p x ↦
    if hx : x ∈ (σ_fr p).1.support then ((σ_fr p).1.dropUntil x hx).length else 0
  have hsrc_mem_Scand : ∀ t : ℕ, G.src (q t) ∈ S_cand t := by
    intro t
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.start_mem_support _), fun hx ↦ ?_⟩
    rw [takeUntil_start_eq_nil_mra _ hx]
    unfold walkSharedPay
    simp [le_of_lt hC0_pos]
  have hr_not_Pool : r ∉ Pool := by
    intro hr_mem
    rcases mem_biUnion.mp hr_mem with ⟨s, hs_r, hrs⟩
    have hs : s < K := mem_range.mp hs_r
    rcases mem_filter.mp hrs with ⟨hr_sup_fin, hr_pay⟩
    have hr_sup : r ∈ (σ_fr (q s)).1.support := List.mem_toFinset.mp hr_sup_fin
    have hdrop_nil :
        G.castDstWalk (hmulticast (q s)) (((σ_fr (q s)).1).dropUntil r hr_sup) = Walk.nil := by
      have hpath :
          (G.castDstWalk (hmulticast (q s)) (((σ_fr (q s)).1).dropUntil r hr_sup)).IsPath :=
        G.castDstWalk_isPath_mra (hmulticast (q s)) ((σ_fr (q s)).2.dropUntil hr_sup)
      cases hw : G.castDstWalk (hmulticast (q s)) (((σ_fr (q s)).1).dropUntil r hr_sup) with
      | nil => rfl
      | cons hadj rest =>
        rw [hw, Walk.cons_isPath_iff] at hpath
        exact False.elim (hpath.2 (Walk.end_mem_support rest))
    have hdrop_pay0 : G.walkSharedPay σ_fr (((σ_fr (q s)).1).dropUntil r hr_sup) = 0 := by
      rw [← G.walkSharedPay_castDstWalk σ_fr (hmulticast (q s)), hdrop_nil]
      unfold walkSharedPay; simp
    have hq_pay_le : G.playerCost σ_fr (q s) ≤ (1 / 32 : ℝ) * C₀ := by
      rw [G.playerCost_eq_takeUntil_add_dropUntil σ_fr (q s) hr_sup, hdrop_pay0, add_zero]
      exact hr_pay hr_sup
    have hgap_s := hhom_i s hs
    linarith
  let Cand : ℕ → Finset V := fun t ↦ Pool ∩ (σ_fr (q t)).1.support.toFinset
  have hCand_ne : ∀ t < K, (Cand t).Nonempty := by
    intro t ht
    refine ⟨G.src (q t), mem_inter.mpr ⟨?_, List.mem_toFinset.mpr (Walk.start_mem_support _)⟩⟩
    exact mem_biUnion.mpr ⟨t, mem_range.mpr ht, hsrc_mem_Scand t⟩
  let w_br : ℕ → V := fun t ↦
    if ht : t < K then (exists_min_image (Cand t) (dropLen (q t)) (hCand_ne t ht)).choose
    else G.src (q t)
  have hw_br_spec :
      ∀ (t : ℕ) (ht : t < K),
        w_br t ∈ Cand t ∧ ∀ x ∈ Cand t, dropLen (q t) (w_br t) ≤ dropLen (q t) x := by
    intro t ht
    have hspec := (exists_min_image (Cand t) (dropLen (q t)) (hCand_ne t ht)).choose_spec
    dsimp only [w_br]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact hspec
  have hw_br_Pool : ∀ t < K, w_br t ∈ Pool :=
    fun t ht ↦ (mem_inter.mp (hw_br_spec t ht).1).1
  have hw_br_sup : ∀ t < K, w_br t ∈ (σ_fr (q t)).1.support :=
    fun t ht ↦ List.mem_toFinset.mp (mem_inter.mp (hw_br_spec t ht).1).2
  have hw_br_ne_r : ∀ t < K, w_br t ≠ r :=
    fun t ht h ↦ hr_not_Pool (h ▸ hw_br_Pool t ht)
  have hmem_of_drop :
      ∀ {x y z₀ : V} (w : G.graph.Walk x z₀) (hy : y ∈ w.support)
        {u : V}, u ∈ (w.dropUntil y hy).support → u ∈ w.support := by
    intro x y z₀ w hy u hu
    rw [← Walk.take_spec w hy, Walk.support_append, List.mem_append]
    cases hdr : w.dropUntil y hy with
    | nil =>
      rw [hdr, Walk.support_nil, List.mem_singleton] at hu
      subst hu
      exact Or.inl (Walk.end_mem_support _)
    | cons hadj rest =>
      rw [hdr, Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hrest
      · exact Or.inl (Walk.end_mem_support _)
      · simp only [Walk.support_cons, List.tail_cons]
        exact Or.inr hrest
  have hantichain_dir :
      ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ < K) (ht₂ : t₂ < K) {p : Player} (hp_ne : p ≠ i)
        (hp₁ : w_br t₁ ∈ (σ_fr p).1.support),
        w_br t₂ ∈ (((σ_fr p).1).dropUntil (w_br t₁) hp₁).support →
        w_br t₂ = w_br t₁ := by
    intro t₁ t₂ ht₁ ht₂ p hp_ne hp₁ hsub_p
    have hdrop_eq :=
      G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr hp_ne (hq_ne_i t₁ ht₁)
        hp₁ (hw_br_sup t₁ ht₁)
    have hsub_q1 :
        w_br t₂ ∈ (((σ_fr (q t₁)).1).dropUntil (w_br t₁) (hw_br_sup t₁ ht₁)).support := by
      have h1 :
          w_br t₂ ∈
            (G.castDstWalk ((hmulticast (q t₁)).trans (hmulticast p).symm)
              (((σ_fr (q t₁)).1).dropUntil (w_br t₁) (hw_br_sup t₁ ht₁))).support := by
        rwa [← hdrop_eq]
      rwa [G.castDstWalk_support] at h1
    have hwb2_sup_q1 : w_br t₂ ∈ (σ_fr (q t₁)).1.support :=
      hmem_of_drop (σ_fr (q t₁)).1 (hw_br_sup t₁ ht₁) hsub_q1
    have hwb2_Cand1 : w_br t₂ ∈ Cand t₁ :=
      mem_inter.mpr ⟨hw_br_Pool t₂ ht₂, List.mem_toFinset.mpr hwb2_sup_q1⟩
    have hmin_len := (hw_br_spec t₁ ht₁).2 (w_br t₂) hwb2_Cand1
    dsimp only [dropLen] at hmin_len
    rw [dite_eq_left_of_eq_true (eq_true (hw_br_sup t₁ ht₁)), dite_eq_left_of_eq_true (eq_true hwb2_sup_q1)] at hmin_len
    have ⟨hlen_le, heq_fn⟩ :=
      isPath_dropUntil_length_le_and_eq_mra (σ_fr (q t₁)).2
        (hw_br_sup t₁ ht₁) hsub_q1 hwb2_sup_q1
    exact heq_fn (Nat.le_antisymm hlen_le hmin_len)
  have hantichain :
      ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ < K) (ht₂ : t₂ < K) {p : Player} (hp_ne : p ≠ i),
        w_br t₁ ∈ (σ_fr p).1.support → w_br t₂ ∈ (σ_fr p).1.support →
        w_br t₁ = w_br t₂ := by
    intro t₁ t₂ ht₁ ht₂ p hp_ne hp₁ hp₂
    rcases isPath_dichotomy_dropUntil_mra (σ_fr p).2 hp₁ hp₂ with h12 | h21
    · exact (hantichain_dir ht₁ ht₂ hp_ne hp₁ h12).symm
    · exact hantichain_dir ht₂ ht₁ hp_ne hp₂ h21
  have hdom_Scand :
      ∀ t < K, ∀ y ∈ (σ_fr (q t)).1.support,
        (∀ hy : y ∈ (σ_fr (q t)).1.support,
          G.walkSharedPay σ_fr (((σ_fr (q t)).1).takeUntil y hy) ≤ (1 / 32 : ℝ) * C₀) →
        ∀ hy : y ∈ (σ_fr (q t)).1.support,
          w_br t ∈ (((σ_fr (q t)).1).dropUntil y hy).support := by
    intro t ht y _ hy_pay hy
    have hy_Cand : y ∈ Cand t :=
      mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨t, mem_range.mpr ht,
          mem_filter.mpr ⟨List.mem_toFinset.mpr hy, hy_pay⟩⟩,
          List.mem_toFinset.mpr hy⟩
    rcases isPath_dichotomy_dropUntil_mra (σ_fr (q t)).2 hy (hw_br_sup t ht) with hok | hrev
    · exact hok
    · have hmin_len := (hw_br_spec t ht).2 y hy_Cand
      dsimp only [dropLen] at hmin_len
      rw [dite_eq_left_of_eq_true (eq_true (hw_br_sup t ht)), dite_eq_left_of_eq_true (eq_true hy)] at hmin_len
      have ⟨hlen_le, heq_fn⟩ :=
        isPath_dropUntil_length_le_and_eq_mra (σ_fr (q t)).2 (hw_br_sup t ht) hrev hy
      have hy_eq : y = w_br t := heq_fn (Nat.le_antisymm hlen_le hmin_len)
      subst hy_eq
      exact Walk.start_mem_support _
  let P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t) := fun t ↦
    if ht : t < K then ((σ_fr (q t)).1).takeUntil (w_br t) (hw_br_sup t ht)
    else by
      have heq : w_br t = G.src (q t) := dite_eq_right_of_eq_false (eq_false ht)
      exact heq ▸ Walk.nil
  let E_br_suf : ℕ → Finset (Sym2 V) := fun t ↦
    if ht : t < K then (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)).edges.toFinset
    else ∅
  have hPbr_sub :
      ∀ t < K, (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr (q t)) := by
    intro t ht e he
    dsimp only [P_br_pre] at he
    rw [dite_eq_left_of_eq_true (eq_true ht)] at he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr (q t)).1 (hw_br_sup t ht), Walk.edges_append]
    exact List.mem_append_left _ (List.mem_toFinset.mp he)
  have hqt_decomp :
      ∀ t < K, G.pathEdgeFinset (σ_fr (q t)) ⊆ (P_br_pre t).edges.toFinset ∪ E_br_suf t := by
    intro t ht e he
    dsimp only [P_br_pre, E_br_suf]
    rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht)]
    have hedg := (G.mem_pathEdgeFinset (σ_fr (q t)) e).mp he
    rw [← Walk.take_spec (σ_fr (q t)).1 (hw_br_sup t ht), Walk.edges_append, List.mem_append] at hedg
    rcases hedg with h1 | h2
    · exact mem_union_left _ (List.mem_toFinset.mpr h1)
    · exact mem_union_right _ (List.mem_toFinset.mpr h2)
  have hPbr_pay :
      ∀ t < K,
        (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) ≤
          (1 / 8 : ℝ) * C₀ := by
    intro t ht
    change G.walkSharedPay σ_fr (P_br_pre t) ≤ (1 / 8 : ℝ) * C₀
    dsimp only [P_br_pre]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    rcases mem_biUnion.mp (hw_br_Pool t ht) with ⟨s, hs_r, hwb_Scand_s⟩
    have hs : s < K := mem_range.mp hs_r
    rcases mem_filter.mp hwb_Scand_s with ⟨hwb_sup_s_fin, hwb_pay_s⟩
    have hwb_sup_s : w_br t ∈ (σ_fr (q s)).1.support := List.mem_toFinset.mp hwb_sup_s_fin
    have hps_le : G.walkSharedPay σ_fr (((σ_fr (q s)).1).takeUntil (w_br t) hwb_sup_s) ≤
        (1 / 32 : ℝ) * C₀ :=
      hwb_pay_s hwb_sup_s
    have hdrop_pay_eq :
        G.walkSharedPay σ_fr (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)) =
          G.walkSharedPay σ_fr (((σ_fr (q s)).1).dropUntil (w_br t) hwb_sup_s) :=
      (G.isBaseFrozenLocalMin_shared_vertex_suffix_eq hmin_fr
        (hq_ne_i t ht) (hq_ne_i s hs)
        ((hmulticast (q t)).trans (hmulticast (q s)).symm)
        (hw_br_sup t ht) hwb_sup_s).1
    have hpt_split := G.playerCost_eq_takeUntil_add_dropUntil σ_fr (q t) (hw_br_sup t ht)
    have hps_split := G.playerCost_eq_takeUntil_add_dropUntil σ_fr (q s) hwb_sup_s
    have hgap_ts := (abs_le.mp (hanchor_gap ht hs)).2
    linarith
  let D : ℕ → Finset Player := fun t ↦
    if ht : t < K then
      {q t} ∪ univ.filter fun p : Player ↦
        p ≠ i ∧ (∀ s < K, q s ≠ p) ∧
        w_br t ∈ (σ_fr p).1.support ∧ (∀ s < t, w_br s ≠ w_br t)
    else ∅
  have hqt_mem_D : ∀ t < K, q t ∈ D t := by
    intro t ht
    dsimp only [D]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact mem_union_left _ (mem_singleton_self _)
  have hD_card_ge1 : ∀ t < K, 1 ≤ (D t).card ∧ q t ∈ D t :=
    fun t ht ↦ ⟨card_pos.mpr ⟨q t, hqt_mem_D t ht⟩, hqt_mem_D t ht⟩
  have hi_not_D : ∀ t < K, i ∉ D t := by
    intro t ht hmem
    dsimp only [D] at hmem; rw [dite_eq_left_of_eq_true (eq_true ht)] at hmem
    rcases mem_union.mp hmem with hsing | hfilt
    · exact hq_ne_i t ht (mem_singleton.mp hsing).symm
    · exact (mem_filter.mp hfilt).2.1 rfl
  have hD_ne_i : ∀ t < K, ∀ p ∈ D t, p ≠ i :=
    fun t ht p hp hpi ↦ hi_not_D t ht (hpi ▸ hp)
  have hD_vis_wb : ∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
      w_br t ∈ (σ_fr p).1.support := by
    intro t ht p hp
    dsimp only [D] at hp; rw [dite_eq_left_of_eq_true (eq_true ht)] at hp
    rcases mem_union.mp hp with hsing | hfilt
    · rw [mem_singleton.mp hsing]; exact hw_br_sup t ht
    · exact (mem_filter.mp hfilt).2.2.2.1
  have hD_disj :
      ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂) := by
    intro t₁ t₂ ht₁ ht₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 : p ∈ {q t₁} ∪ univ.filter (fun p' : Player ↦
        p' ≠ i ∧ (∀ s < K, q s ≠ p') ∧
        w_br t₁ ∈ (σ_fr p').1.support ∧ (∀ s < t₁, w_br s ≠ w_br t₁)) := by
      dsimp only [D] at hp₁; rwa [dite_eq_left_of_eq_true (eq_true ht₁)] at hp₁
    have h2 : p ∈ {q t₂} ∪ univ.filter (fun p' : Player ↦
        p' ≠ i ∧ (∀ s < K, q s ≠ p') ∧
        w_br t₂ ∈ (σ_fr p').1.support ∧ (∀ s < t₂, w_br s ≠ w_br t₂)) := by
      dsimp only [D] at hp₂; rwa [dite_eq_left_of_eq_true (eq_true ht₂)] at hp₂
    rcases mem_union.mp h1 with hs₁ | hf₁
    · have hp_eq1 : p = q t₁ := mem_singleton.mp hs₁
      rcases mem_union.mp h2 with hs₂ | hf₂
      · exact hne (hq_inj ht₁ ht₂ (hp_eq1.symm.trans (mem_singleton.mp hs₂)))
      · exact (mem_filter.mp hf₂).2.2.1 t₁ ht₁ hp_eq1.symm
    · rcases mem_union.mp h2 with hs₂ | hf₂
      · exact (mem_filter.mp hf₁).2.2.1 t₂ ht₂ (mem_singleton.mp hs₂).symm
      · rcases (mem_filter.mp hf₁).2 with ⟨hp_ne, _, hvis₁, hmin₁⟩
        rcases (mem_filter.mp hf₂).2 with ⟨_, _, hvis₂, hmin₂⟩
        have hwb_eq : w_br t₁ = w_br t₂ := hantichain ht₁ ht₂ hp_ne hvis₁ hvis₂
        rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
        · exact hmin₂ t₁ hlt hwb_eq
        · exact hne heq
        · exact hmin₁ t₂ hgt hwb_eq.symm
  have hD_cover :
      ∀ t < K, ∀ p : Player, p ≠ i → w_br t ∈ (σ_fr p).1.support →
        ∃ s < K, p ∈ D s := by
    intro t ht p hp_ne hp_vis
    by_cases hanc : ∃ s < K, q s = p
    · rcases hanc with ⟨s, hs, rfl⟩
      exact ⟨s, hs, hqt_mem_D s hs⟩
    · push Not at hanc
      let S_eq : Finset ℕ := (range K).filter fun s ↦ w_br s = w_br t
      have hSeq_ne : S_eq.Nonempty := ⟨t, mem_filter.mpr ⟨mem_range.mpr ht, rfl⟩⟩
      let s₀ := S_eq.min' hSeq_ne
      have hs0_mem : s₀ ∈ S_eq := min'_mem S_eq hSeq_ne
      have hs0_lt : s₀ < K := mem_range.mp (mem_filter.mp hs0_mem).1
      have hwb_s0 : w_br s₀ = w_br t := (mem_filter.mp hs0_mem).2
      refine ⟨s₀, hs0_lt, ?_⟩
      dsimp only [D]; rw [dite_eq_left_of_eq_true (eq_true hs0_lt)]
      refine mem_union_right _ (mem_filter.mpr ⟨mem_univ p, hp_ne, hanc, hwb_s0 ▸ hp_vis, ?_⟩)
      intro s hs_lt hwb_eq
      have hs_mem : s ∈ S_eq :=
        mem_filter.mpr ⟨mem_range.mpr (lt_trans hs_lt hs0_lt), hwb_eq.trans hwb_s0⟩
      exact not_lt_of_ge (min'_le S_eq s hs_mem) hs_lt
  let P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t) :=
    fun t ht p hp ↦ ((σ_fr p).1).takeUntil (w_br t) (hD_vis_wb t ht p hp)
  have hPin_sub :
      ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr p) := by
    intro t ht p hp e he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr p).1 (hD_vis_wb t ht p hp), Walk.edges_append]
    exact List.mem_append_left _ (List.mem_toFinset.mp he)
  have hD_drop_eq :
      ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        (((σ_fr p).1).dropUntil (w_br t) (hD_vis_wb t ht p hp)).edges.toFinset = E_br_suf t := by
    intro t ht p hp
    dsimp only [E_br_suf]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hdrop :=
      G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
        (hD_ne_i t ht p hp) (hq_ne_i t ht) (hD_vis_wb t ht p hp) (hw_br_sup t ht)
    rw [hdrop, G.castDstWalk_edges]
  have hsuf_sub_D :
      ∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
        E_br_suf t ⊆ G.pathEdgeFinset (σ_fr p) := by
    intro t ht p hp e he
    rw [← hD_drop_eq t ht p hp] at he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr p).1 (hD_vis_wb t ht p hp), Walk.edges_append]
    exact List.mem_append_right _ (List.mem_toFinset.mp he)
  have hPin_disj :
      ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
        Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t) := by
    intro t ht p hp
    rw [← hD_drop_eq t ht p hp]
    exact isPath_takeUntil_disjoint_dropUntil_mra (σ_fr p).2 (hD_vis_wb t ht p hp)
  let e_root : ℕ → Sym2 V := fun t ↦
    if ht : t < K then
      match (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)).edges with
      | [] => s(w_br t, r)
      | e :: _ => e
    else s(r, r)
  have heroot_spec : ∀ t < K, e_root t ∈ E_br_suf t ∧ w_br t ∈ e_root t := by
    intro t ht
    dsimp only [e_root, E_br_suf]
    rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht)]
    have hne_dst : w_br t ≠ G.dst (q t) := by
      rw [hmulticast (q t)]; exact hw_br_ne_r t ht
    obtain ⟨e₀, rest₀, hedg_eq, hwb_e0⟩ :=
      walk_non_nil_first_edge_mra hne_dst (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht))
    rw [hedg_eq]
    exact ⟨List.mem_toFinset.mpr List.mem_cons_self, hwb_e0⟩
  have heroot_users :
      ∀ t < K, ∀ p : Player, p ≠ i → e_root t ∈ G.pathEdgeFinset (σ_fr p) →
        ∃ s < K, p ∈ D s := by
    intro t ht p hp_ne hep
    have hedg : e_root t ∈ (σ_fr p).1.edges := (G.mem_pathEdgeFinset (σ_fr p) _).mp hep
    have hvis : w_br t ∈ (σ_fr p).1.support :=
      mem_support_of_mem_sym2_of_mem_edges_mra (σ_fr p).1 hedg (heroot_spec t ht).2
    exact hD_cover t ht p hp_ne hvis
  have heroot_not_Pin :
      ∀ t < K, ∀ (s : ℕ) (hs : s < K) (p : Player) (hp : p ∈ D s),
        e_root t ∉ (P_in s hs p hp).edges.toFinset := by
    intro t ht s hs p hp hmem_in
    have hedg_in : e_root t ∈ (((σ_fr p).1).takeUntil (w_br s) (hD_vis_wb s hs p hp)).edges :=
      List.mem_toFinset.mp hmem_in
    have hvis_t_tk :
        w_br t ∈ (((σ_fr p).1).takeUntil (w_br s) (hD_vis_wb s hs p hp)).support :=
      mem_support_of_mem_sym2_of_mem_edges_mra _ hedg_in (heroot_spec t ht).2
    have hvis_t : w_br t ∈ (σ_fr p).1.support := by
      rw [← Walk.take_spec (σ_fr p).1 (hD_vis_wb s hs p hp), Walk.support_append, List.mem_append]
      exact Or.inl hvis_t_tk
    have hwb_eq : w_br t = w_br s :=
      hantichain ht hs (hD_ne_i s hs p hp) hvis_t (hD_vis_wb s hs p hp)
    have heroot_in_suf_s : e_root t ∈ E_br_suf s := by
      have hwb_t_in_qs : w_br t ∈ (σ_fr (q s)).1.support := hwb_eq.symm ▸ hw_br_sup s hs
      have hdrop_ts :=
        G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
          (hq_ne_i s hs) (hq_ne_i t ht) hwb_t_in_qs (hw_br_sup t ht)
      dsimp only [E_br_suf]; rw [dite_eq_left_of_eq_true (eq_true hs)]
      have hmem_t :
          e_root t ∈ (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)).edges.toFinset := by
        have hm := (heroot_spec t ht).1
        dsimp only [E_br_suf] at hm
        rwa [dite_eq_left_of_eq_true (eq_true ht)] at hm
      have hcast_eq :
          (((σ_fr (q s)).1).dropUntil (w_br s) (hw_br_sup s hs)).edges =
            (((σ_fr (q t)).1).dropUntil (w_br t) (hw_br_sup t ht)).edges := by
        rw [dropUntil_edges_congr_vertex_mra (σ_fr (q s)).1 hwb_eq.symm (hw_br_sup s hs) hwb_t_in_qs,
            hdrop_ts, G.castDstWalk_edges]
      rwa [hcast_eq]
    exact Finset.disjoint_left.mp (hPin_disj s hs p hp) hmem_in heroot_in_suf_s
  have heroot_not_Pbr :
      ∀ t < K, ∀ s < K, e_root t ∉ (P_br_pre s).edges.toFinset := by
    intro t ht s hs
    have hP_eq : (P_br_pre s).edges.toFinset = (P_in s hs (q s) (hqt_mem_D s hs)).edges.toFinset := by
      dsimp only [P_br_pre, P_in]; rw [dite_eq_left_of_eq_true (eq_true hs)]
    rw [hP_eq]
    exact heroot_not_Pin t ht s hs (q s) (hqt_mem_D s hs)
  have hno_downstream_base :
      ∀ t < K, ∀ hi_wb : w_br t ∈ (σ_fr i).1.support,
        ¬ (∀ e ∈ (((σ_fr i).1).dropUntil (w_br t) hi_wb).edges, e ∈ E_base) := by
    intro t ht hi_wb hsub_base
    let tk_i := ((σ_fr i).1).takeUntil (w_br t) hi_wb
    let dr_i := ((σ_fr i).1).dropUntil (w_br t) hi_wb
    have hExt_sub_tk : E_ext ⊆ tk_i.edges.toFinset := by
      intro e he_ext
      have hedg := (G.mem_pathEdgeFinset (σ_fr i) e).mp (hExt_sub_fr he_ext)
      rw [← Walk.take_spec (σ_fr i).1 hi_wb, Walk.edges_append, List.mem_append] at hedg
      rcases hedg with h1 | h2
      · exact List.mem_toFinset.mpr h1
      · exact False.elim (hExt_not_base e he_ext (hsub_base e h2))
    have hC0_le_tk : C₀ ≤ G.walkSharedPay σ_fr tk_i := by
      unfold walkSharedPay
      have hnn : ∀ e ∈ tk_i.edges.toFinset, 0 ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
        fun e _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
      calc C₀
          = ∑ e ∈ E_ext, G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
            refine sum_congr rfl fun e he ↦ ?_
            rw [hExt_load1 e he, Nat.cast_one, div_one]
        _ ≤ ∑ e ∈ tk_i.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hExt_sub_tk (fun e he _ ↦ hnn e he)
    have hdr_i_pay : G.walkSharedPay σ_fr dr_i ≤ G.playerCost σ_fr i - C₀ := by
      have hsp := G.playerCost_eq_takeUntil_add_dropUntil σ_fr i hi_wb
      dsimp only [tk_i, dr_i] at hC0_le_tk ⊢
      linarith
    let tk_q := ((σ_fr (q t)).1).takeUntil (w_br t) (hw_br_sup t ht)
    let hdst_iq : G.dst i = G.dst (q t) := (hmulticast i).trans (hmulticast (q t)).symm
    let p_dev : G.graph.Path (G.src (q t)) (G.dst (q t)) :=
      (tk_q.append (G.castDstWalk hdst_iq dr_i)).toPath
    have hp_dev_sub :
        G.pathEdgeFinset p_dev ⊆ tk_q.edges.toFinset ∪ dr_i.edges.toFinset := by
      intro e he
      have h1 := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_dev e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at h1
      rcases h1 with htk | hdr
      · exact mem_union_left _ (List.mem_toFinset.mpr htk)
      · exact mem_union_right _ (List.mem_toFinset.mpr hdr)
    have hbc_dev : G.BaseConfinedExcept E_base i σ_fr (Function.update σ_fr (q t) p_dev) := by
      refine ⟨Function.update_of_ne (Ne.symm (hq_ne_i t ht)) _ _, fun p hp_ne e hep ↦ ?_⟩
      by_cases hpq : p = q t
      · subst hpq
        rw [Function.update_self] at hep
        rcases mem_union.mp (hp_dev_sub hep) with htk | hdr
        · have he_q : e ∈ G.pathEdgeFinset (σ_fr (q t)) := by
            rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr (q t)).1 (hw_br_sup t ht),
                Walk.edges_append]
            exact List.mem_append_left _ (List.mem_toFinset.mp htk)
          exact hmin_fr.1 (q t) (hq_ne_i t ht) e he_q
        · exact hsub_base e (List.mem_toFinset.mp hdr)
      · rw [Function.update_of_ne hpq] at hep
        exact hmin_fr.1 p hp_ne e hep
    have hpot_ge := hmin_fr.2 _ hbc_dev
    have hpc_ge : G.playerCost σ_fr (q t) ≤
        G.playerCost (Function.update σ_fr (q t) p_dev) (q t) := by
      have hex := G.rosenthalPotential_update_sub σ_fr (q t) p_dev
      linarith
    have hmp_le :
        ∀ e ∈ G.pathEdgeFinset p_dev,
          G.marginalPrice σ_fr (q t) e ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
      intro e he
      rcases mem_union.mp (hp_dev_sub he) with htk | hdr
      · have he_q : e ∈ G.pathEdgeFinset (σ_fr (q t)) := by
          rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr (q t)).1 (hw_br_sup t ht),
              Walk.edges_append]
          exact List.mem_append_left _ (List.mem_toFinset.mp htk)
        unfold marginalPrice; simp [he_q]
      · have he_i : e ∈ G.pathEdgeFinset (σ_fr i) := by
          rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr i).1 hi_wb, Walk.edges_append]
          exact List.mem_append_right _ (List.mem_toFinset.mp hdr)
        have h1 := G.marginalPrice_le_of_mem (q t) he_i
        have h2 : G.marginalPrice σ_fr i e = G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
          unfold marginalPrice; simp [he_i]
        linarith
    have hdev_pay_le :
        G.playerCost (Function.update σ_fr (q t) p_dev) (q t) ≤
          G.walkSharedPay σ_fr tk_q + G.walkSharedPay σ_fr dr_i := by
      rw [G.playerCost_update_eq_sum_marginalPrice σ_fr (q t) p_dev]
      have h1 :
          (∑ e ∈ G.pathEdgeFinset p_dev, G.marginalPrice σ_fr (q t) e) ≤
            ∑ e ∈ G.pathEdgeFinset p_dev, G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
        sum_le_sum hmp_le
      have hnn : ∀ e : Sym2 V, 0 ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
        fun e ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
      have h2 :
          (∑ e ∈ G.pathEdgeFinset p_dev, G.cost e / (G.edgeLoad σ_fr e : ℝ)) ≤
            ∑ e ∈ tk_q.edges.toFinset ∪ dr_i.edges.toFinset,
              G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hp_dev_sub (fun e _ _ ↦ hnn e)
      have h3 :
          (∑ e ∈ tk_q.edges.toFinset ∪ dr_i.edges.toFinset,
              G.cost e / (G.edgeLoad σ_fr e : ℝ)) ≤
            G.walkSharedPay σ_fr tk_q + G.walkSharedPay σ_fr dr_i := by
        unfold walkSharedPay
        rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
        have hsd := sum_le_sum_of_subset_of_nonneg
          (sdiff_subset (s := dr_i.edges.toFinset) (t := tk_q.edges.toFinset))
          (fun e _ _ ↦ hnn e)
        linarith
      linarith
    have htk_q_pay : G.walkSharedPay σ_fr tk_q ≤ (1 / 8 : ℝ) * C₀ := by
      have hpbr := hPbr_pay t ht
      change G.walkSharedPay σ_fr (P_br_pre t) ≤ (1 / 8 : ℝ) * C₀ at hpbr
      dsimp only [P_br_pre] at hpbr
      rwa [dite_eq_left_of_eq_true (eq_true ht)] at hpbr
    have hhom_t := hhom_i t ht
    linarith
  exact ⟨w_br, P_br_pre, E_br_suf, D, P_in, e_root,
    hD_card_ge1, hD_disj, hi_not_D,
    fun t ht ↦ ⟨hw_br_sup t ht, hw_br_ne_r t ht⟩,
    hdom_Scand, hPbr_sub, hqt_decomp, hPbr_pay,
    hPin_sub, hsuf_sub_D, hPin_disj, heroot_spec,
    heroot_users, heroot_not_Pin, heroot_not_Pbr, hno_downstream_base⟩

/-- **Concrete Unconditional Two-Wing Abandon-or-Absorb Step (`scheduled_concrete_twoWing_abandon_or_absorb`)**:
Eliminates all universal quantifiers over internal Steiner-branch cut data from
`scheduled_prefixFree_twoWing_abandon_or_absorb` by coupling it directly with
`exists_baseFrozen_maximalRoot_twoWing_partition`. For **every** strictly positive-cost multicast
game, **every** `1 ≤ K_L + K_R < Fintype.card Player`, and **every** `α ≥ 2` with
`256^α ≤ ∑ e ∈ E_ext, G.cost e`, freezing `i = a (j₀ % n)` guarantees **unconditionally** either:
1. solo abandonment `τ_ab` confined to `E_base` emptying `E_ext` to load `0` with
   `Φ(τ_ab) < Φ(σ_act)`, **or**
2. simultaneous two-wing maximal-root absorption `(σ_fr, τ_abs, w_br, e_root, M)` confined to
   `E_base ∪ pathEdgeFinset (σ_act i)` with `K_L + K_R ≤ M`,
   `Φ(τ_abs) - Φ(σ_act) < -(11 / 64) * M * (∑ e ∈ E_ext, G.cost e)`, and unconditional deletion
   `G.edgeLoad τ_abs (e_root t) = 0` of every maximal root's outgoing edge `e_root t` outside
   `(⋃_{s < m} Q_step s) ∪ pathEdgeFinset (σ_act i)`. -/
theorem scheduled_concrete_twoWing_abandon_or_absorb
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V)) (m : ℕ) (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < m, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < m, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₀ K_L K_R : ℕ} (hα : 2 ≤ α)
    (hKL_le : K_L ≤ j₀) (hjKR_le : j₀ + K_R ≤ m)
    (hK1 : 1 ≤ K_L + K_R) (hK_lt : K_L + K_R < Fintype.card Player)
    (hval_L : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α (j₀ - K_L) j₀)
    (hval_R : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₀ (j₀ + K_R))
    (σ_act : G.Profile)
    (hact_other_base : ∀ p : Player, p ≠ a (j₀ % Fintype.card Player) →
      ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base)
    (E_ext : Finset (Sym2 V))
    (hExt_sub : E_ext ⊆ G.pathEdgeFinset (σ_act (a (j₀ % Fintype.card Player))))
    (hExt_not_base : ∀ e ∈ E_ext, e ∉ E_base)
    (hExt_cls : (256 : ℝ) ^ α ≤ ∑ e ∈ E_ext, G.cost e) :
    let n := Fintype.card Player
    let i := a (j₀ % n)
    let K := K_L + K_R
    let q_L : ℕ → Player := fun t ↦ a (((j₀ - 1) - t) % n)
    let q_R : ℕ → Player := fun u ↦ a (((j₀ + u) + 1) % n)
    let q : ℕ → Player := twoWingAnchor q_L q_R K_L
    let C₀ : ℝ := ∑ e ∈ E_ext, G.cost e
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
    (∃ (σ_fr τ_abs : G.Profile) (w_br : ℕ → V) (e_root : ℕ → Sym2 V) (M : ℕ),
      G.BaseConfinedExcept E_base i σ_act σ_fr ∧
      G.IsBaseFrozenLocalMin E_base i σ_fr ∧
      G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act ∧
      K ≤ M ∧
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
        e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i)) ∧
      (∀ t < K, w_br t ∈ (σ_fr (q t)).1.support ∧ w_br t ≠ r ∧ w_br t ∈ e_root t) ∧
      (∀ t < K, ∀ y ∈ (σ_fr (q t)).1.support,
        (∀ hy : y ∈ (σ_fr (q t)).1.support,
          G.walkSharedPay σ_fr (((σ_fr (q t)).1).takeUntil y hy) ≤ (1 / 32 : ℝ) * C₀) →
        ∀ hy : y ∈ (σ_fr (q t)).1.support,
          w_br t ∈ (((σ_fr (q t)).1).dropUntil y hy).support) ∧
      (∀ t < K,
        (∀ s < m, e_root t ∉ (Q_step s).edges.toFinset) →
        e_root t ∉ G.pathEdgeFinset (σ_act i) →
        G.edgeLoad τ_abs (e_root t) = 0) ∧
      G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
        -(11 / 64 : ℝ) * (M : ℝ) * C₀) := by
  intro n i K q_L q_R q C₀
  have hcard : 0 < Fintype.card Player := by omega
  rcases G.scheduled_prefixFree_twoWing_abandon_or_absorb hmulticast E_base m a hinj
      Q_step hQ_base c_step hc_nn hc_one hQ_cost hα hKL_le hjKR_le hK1 hK_lt
      hval_L hval_R σ_act hact_other_base E_ext hExt_sub hExt_not_base hExt_cls with
    hab | ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, habsorb_fn⟩
  · exact Or.inl hab
  · have hfr_i : σ_fr i = σ_act i := hbc_fr.1
    have hother_base : ∀ p : Player, p ≠ i → ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base :=
      hbc_fr.2
    have hExt_sub_fr : E_ext ⊆ G.pathEdgeFinset (σ_fr i) := by rwa [hfr_i]
    have hExt_load1 : ∀ e ∈ E_ext, G.edgeLoad σ_fr e = 1 := by
      intro e he
      have hset : (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ_fr p)) = {i} := by
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hpi : p = i
        · subst hpi; simp [hExt_sub_fr he]
        · simp only [hpi, iff_false]
          exact fun hep ↦ hExt_not_base e he (hother_base p hpi e hep)
      unfold ShapleyNetworkGame.edgeLoad
      rw [hset, card_singleton]
    have hmod_ne_of_lt :
        ∀ {x y : ℕ}, x < y → y - x < n → a (x % n) ≠ a (y % n) := by
      intro x y hxy hdiff heq_a
      have hmod_eq : x % n = y % n :=
        hinj (Nat.mod_lt x hcard) (Nat.mod_lt y hcard) heq_a
      let d := y - x
      have hy_eq : y = x + d := by omega
      have hd_lt : d < n := hdiff
      have hd_pos : 0 < d := by omega
      have hx_mod_lt : x % n < n := Nat.mod_lt x hcard
      have hadd_mod : (x + d) % n = (x % n + d) % n := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hd_lt]
      rw [hy_eq, hadd_mod] at hmod_eq
      by_cases hsum_lt : x % n + d < n
      · rw [Nat.mod_eq_of_lt hsum_lt] at hmod_eq; omega
      · have hsub_lt : x % n + d - n < n := by omega
        have hrw : x % n + d = (x % n + d - n) + n := by omega
        rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hmod_eq
        omega
    let pos_idx : ℕ → ℕ := fun t ↦ if t < K_L then (j₀ - 1) - t else (j₀ + (t - K_L)) + 1
    have hq_eq_pos : ∀ t < K, q t = a ((pos_idx t) % n) := by
      intro t _
      dsimp only [q, twoWingAnchor, q_L, q_R, pos_idx]
      split_ifs <;> rfl
    have hpos_bounds :
        ∀ t < K, j₀ - K_L ≤ pos_idx t ∧ pos_idx t ≤ j₀ + K_R ∧ pos_idx t ≠ j₀ := by
      intro t ht
      dsimp only [pos_idx]
      split_ifs with htL
      · refine ⟨by omega, by omega, by omega⟩
      · refine ⟨by omega, by omega, by omega⟩
    have hq_ne_i : ∀ t < K, q t ≠ i := by
      intro t ht
      rw [hq_eq_pos t ht]
      dsimp only [i]
      rcases hpos_bounds t ht with ⟨hlo, hhi, hne_j⟩
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · exact hmod_ne_of_lt hlt (by omega)
      · exact Ne.symm (hmod_ne_of_lt hgt (by omega))
    have hq_inj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → q t₁ = q t₂ → t₁ = t₂ := by
      intro t₁ t₂ ht₁ ht₂ heq_q
      rw [hq_eq_pos t₁ ht₁, hq_eq_pos t₂ ht₂] at heq_q
      rcases hpos_bounds t₁ ht₁ with ⟨hlo1, hhi1, _⟩
      rcases hpos_bounds t₂ ht₂ with ⟨hlo2, hhi2, _⟩
      have hp_eq : pos_idx t₁ = pos_idx t₂ := by
        by_contra hne_p
        rcases lt_or_gt_of_ne hne_p with hlt | hgt
        · exact hmod_ne_of_lt hlt (by omega) heq_q
        · exact hmod_ne_of_lt hgt (by omega) heq_q.symm
      dsimp only [pos_idx] at hp_eq
      split_ifs at hp_eq <;> omega
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
    have hstep_le_pow :
        ∀ {s : ℕ}, s < m → (s ∈ Ref → cls s + 1 < α) →
          G.walkEdgeCost (Q_step s) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
      intro s hs hlt_cls
      by_cases href : s ∈ Ref
      · have hpos_c : 0 < c_step s := (mem_filter.mp href).2
        have h1 : 1 ≤ c_step s := hc_one s hs hpos_c
        have hhi : c_step s < (256 : ℝ) ^ (cls s + 1) := (dyadicClass256_spec h1).2
        have hexp : cls s + 2 ≤ α := hlt_cls href
        have hpow_le : (256 : ℝ) ^ (cls s + 2) ≤ (256 : ℝ) ^ α :=
          pow_le_pow_right₀ (by norm_num) hexp
        have hpow_split : (256 : ℝ) ^ (cls s + 2) = 256 * (256 : ℝ) ^ (cls s + 1) := by
          rw [pow_succ, mul_comm]
        linarith [hQ_cost s hs]
      · have hle0 : c_step s ≤ 0 := by
          by_contra hgt
          exact href (mem_filter.mpr ⟨mem_range.mpr hs, lt_of_not_ge hgt⟩)
        have h0 : G.walkEdgeCost (Q_step s) = 0 :=
          le_antisymm ((hQ_cost s hs).trans hle0) (G.walkEdgeCost_nonneg _)
        rw [h0]; positivity
    have hsolo_check :
        ∀ (q_nb : Player) (_ : q_nb ≠ i)
          (W_nb : G.graph.Walk (G.src i) (G.src q_nb)),
          (∀ e ∈ W_nb.edges, e ∈ E_base) →
          (∃ τ_ab : G.Profile,
            (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
            (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
            G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
          G.playerCost σ_fr i - G.playerCost σ_fr q_nb ≤ G.walkEdgeCost W_nb := by
      intro q_nb hq_ne W_nb hW_base
      let p_ab : G.graph.Path (G.src i) (G.dst i) :=
        (W_nb.append
          (G.castDstWalk ((hmulticast q_nb).trans (hmulticast i).symm) (σ_fr q_nb).1)).toPath
      let τ_ab : G.Profile := Function.update σ_fr i p_ab
      have hτ_base : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base := by
        intro p e he
        by_cases hpi : p = i
        · subst hpi
          dsimp only [τ_ab] at he; rw [Function.update_self] at he
          have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
          rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
          rcases hsub with hW | hq_e
          · exact hW_base e hW
          · exact hother_base q_nb hq_ne e ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mpr hq_e)
        · dsimp only [τ_ab] at he; rw [Function.update_of_ne hpi] at he
          exact hother_base p hpi e he
      have hτ_zero : ∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0 := by
        intro e he
        unfold ShapleyNetworkGame.edgeLoad
        rw [card_eq_zero, filter_eq_empty_iff]
        intro p _ hep
        exact hExt_not_base e he (hτ_base p e hep)
      by_cases hlt_ab : G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr
      · exact Or.inl ⟨τ_ab, hτ_base, hτ_zero, lt_of_lt_of_le hlt_ab hpot_fr_le⟩
      · refine Or.inr ?_
        have hpc_le : G.playerCost σ_fr i ≤ G.playerCost τ_ab i := by
          have hex := G.rosenthalPotential_update_sub σ_fr i p_ab
          change G.rosenthalPotential τ_ab - G.rosenthalPotential σ_fr =
            G.playerCost τ_ab i - G.playerCost σ_fr i at hex
          linarith [le_of_not_gt hlt_ab]
        have hsub_ab :
            G.pathEdgeFinset p_ab ⊆ W_nb.edges.toFinset ∪ G.pathEdgeFinset (σ_fr q_nb) := by
          intro e he
          have h1 := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
          rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at h1
          rcases h1 with hW | hq_e
          · exact mem_union_left _ (List.mem_toFinset.mpr hW)
          · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mpr hq_e)
        have hmp_le :
            ∀ e ∈ G.pathEdgeFinset p_ab,
              G.marginalPrice σ_fr i e ≤
                (if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
                  (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then
                    G.cost e / (G.edgeLoad σ_fr e : ℝ) else 0) := by
          intro e he
          by_cases hq_mem : e ∈ G.pathEdgeFinset (σ_fr q_nb)
          · have h1 := G.marginalPrice_le_of_mem i hq_mem
            have h2 : G.marginalPrice σ_fr q_nb e = G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
              unfold marginalPrice; simp [hq_mem]
            have hnn_W : 0 ≤ (if e ∈ W_nb.edges.toFinset then G.cost e else 0) := by
              split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
            simp only [hq_mem, ↓reduceIte]; linarith
          · have hW_mem : e ∈ W_nb.edges.toFinset := by
              rcases mem_union.mp (hsub_ab he) with hW | hq_e
              · exact hW
              · exact False.elim (hq_mem hq_e)
            simp only [hW_mem, hq_mem, ↓reduceIte, add_zero]
            exact G.marginalPrice_le_cost σ_fr i e
        have hτ_pay_le :
            G.playerCost τ_ab i ≤ G.walkEdgeCost W_nb + G.playerCost σ_fr q_nb := by
          change G.playerCost (Function.update σ_fr i p_ab) i ≤ _
          rw [G.playerCost_update_eq_sum_marginalPrice σ_fr i p_ab]
          have h1 := sum_le_sum hmp_le
          rw [sum_add_distrib] at h1
          have hnn_W : ∀ e : Sym2 V, 0 ≤ (if e ∈ W_nb.edges.toFinset then G.cost e else 0) := by
            intro e; split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
          have hnn_Q : ∀ e : Sym2 V, 0 ≤
              (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then
                G.cost e / (G.edgeLoad σ_fr e : ℝ) else 0) := by
            intro e
            split_ifs <;> [exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _); exact le_rfl]
          have hsub_E : G.pathEdgeFinset p_ab ⊆ G.graph.edgeFinset := fun e he ↦
            G.graph.mem_edgeFinset.mpr (p_ab.1.edges_subset_edgeSet ((G.mem_pathEdgeFinset p_ab e).mp he))
          have hsub_W : W_nb.edges.toFinset ⊆ G.graph.edgeFinset := fun e he ↦
            G.graph.mem_edgeFinset.mpr (W_nb.edges_subset_edgeSet (List.mem_toFinset.mp he))
          have hsub_Q : G.pathEdgeFinset (σ_fr q_nb) ⊆ G.graph.edgeFinset := fun e he ↦
            G.graph.mem_edgeFinset.mpr ((σ_fr q_nb).1.edges_subset_edgeSet
              ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mp he))
          have hW_sum :
              (∑ e ∈ G.pathEdgeFinset p_ab, if e ∈ W_nb.edges.toFinset then G.cost e else 0) ≤
                G.walkEdgeCost W_nb := by
            refine (sum_le_sum_of_subset_of_nonneg hsub_E (fun e _ _ ↦ hnn_W e)).trans ?_
            rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub_W]; exact le_rfl
          have hQ_sum :
              (∑ e ∈ G.pathEdgeFinset p_ab,
                if e ∈ G.pathEdgeFinset (σ_fr q_nb) then
                  G.cost e / (G.edgeLoad σ_fr e : ℝ) else 0) ≤
                G.playerCost σ_fr q_nb := by
            refine (sum_le_sum_of_subset_of_nonneg hsub_E (fun e _ _ ↦ hnn_Q e)).trans ?_
            rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub_Q]; exact le_rfl
          linarith
        linarith
    have hleft_or_hom :
        (∃ τ_ab : G.Profile,
          (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
          (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
          G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
        (∀ t < K_L,
          G.playerCost σ_fr i - G.playerCost σ_fr (q_L t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
      by_cases hKL_pos : 0 < K_L
      · have hidx_eq : (j₀ - 1) + 1 = j₀ := by omega
        let W_nbL : G.graph.Walk (G.src i) (G.src (q_L 0)) :=
          (G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) hidx_eq)
            (Q_step (j₀ - 1))).reverse
        have hWnbL_edges : W_nbL.edges.toFinset = (Q_step (j₀ - 1)).edges.toFinset := by
          ext e; simp [W_nbL, G.castDstWalk_edges, Walk.edges_reverse]
        have hWnbL_base : ∀ e ∈ W_nbL.edges, e ∈ E_base := by
          intro e he
          have hm := List.mem_toFinset.mp (hWnbL_edges ▸ List.mem_toFinset.mpr he)
          exact hQ_base (j₀ - 1) (by omega) e hm
        have hqL0_ne : q_L 0 ≠ i := by
          have h0 : q 0 = q_L 0 := by dsimp only [q, twoWingAnchor]; simp [hKL_pos]
          rw [← h0]; exact hq_ne_i 0 (by omega)
        rcases hsolo_check (q_L 0) hqL0_ne W_nbL hWnbL_base with habL | hgeL
        · exact Or.inl habL
        · refine Or.inr fun t ht ↦ ?_
          have hWnbL_ec : G.walkEdgeCost W_nbL = G.walkEdgeCost (Q_step (j₀ - 1)) := by
            unfold walkEdgeCost; rw [hWnbL_edges]
          have hcostL : G.walkEdgeCost W_nbL ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
            rw [hWnbL_ec]
            refine hstep_le_pow (by omega) fun href ↦ ?_
            exact hval_L.2.1 (j₀ - 1) (mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩)
          have hval_subL : IsValidHarmonicRange Ref cls α (j₀ - 1 - t) (j₀ - 1) :=
            isValidHarmonicRange_sub Ref cls α (by omega) (by omega) (by omega) hval_L
          have hne_frL :
              ∀ x ≤ (j₀ - 1) - (j₀ - 1 - t), a (((j₀ - 1 - t) + x) % n) ≠ i :=
            fun x hx ↦ hmod_ne_of_lt (by omega) (by omega)
          have habsL :=
            G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
              hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
              (j_L := j₀ - 1 - t) (j_R := j₀ - 1) (by omega) (by omega) hne_frL hval_subL
          change |G.playerCost σ_fr (q_L t) - G.playerCost σ_fr (q_L 0)| ≤
            (256 : ℝ) ^ α / 32 at habsL
          linarith [(abs_le.mp habsL).1]
      · exact Or.inr fun t ht ↦ False.elim (by omega)
    rcases hleft_or_hom with habL | hhomL
    · exact Or.inl habL
    have hright_or_hom :
        (∃ τ_ab : G.Profile,
          (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
          (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
          G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
        (∀ u < K_R,
          G.playerCost σ_fr i - G.playerCost σ_fr (q_R u) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
      by_cases hKR_pos : 0 < K_R
      · let W_nbR : G.graph.Walk (G.src i) (G.src (q_R 0)) := Q_step j₀
        have hWnbR_base : ∀ e ∈ W_nbR.edges, e ∈ E_base :=
          fun e he ↦ hQ_base j₀ (by omega) e he
        have hqR0_ne : q_R 0 ≠ i := by
          have hKR0 : q K_L = q_R 0 := by
            dsimp only [q, twoWingAnchor]
            simp
          rw [← hKR0]; exact hq_ne_i K_L (by omega)
        rcases hsolo_check (q_R 0) hqR0_ne W_nbR hWnbR_base with habR | hgeR
        · exact Or.inl habR
        · refine Or.inr fun u hu ↦ ?_
          have hcostR : G.walkEdgeCost W_nbR ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
            refine hstep_le_pow (by omega) fun href ↦ ?_
            exact hval_R.2.1 j₀ (mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, href⟩)
          have hval_subR : IsValidHarmonicRange Ref cls α (j₀ + 1) ((j₀ + 1) + u) :=
            isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right _ u) (by omega) hval_R
          have hne_frR :
              ∀ x ≤ ((j₀ + 1) + u) - (j₀ + 1), a (((j₀ + 1) + x) % n) ≠ i :=
            fun x hx ↦ Ne.symm (hmod_ne_of_lt (by omega) (by omega))
          have habsR :=
            G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
              hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
              (j_L := j₀ + 1) (j_R := (j₀ + 1) + u) (by omega) (by omega) hne_frR hval_subR
          change |G.playerCost σ_fr (q_R 0) - G.playerCost σ_fr (a (((j₀ + 1) + u) % n))| ≤
            (256 : ℝ) ^ α / 32 at habsR
          have hqR_eq : a (((j₀ + 1) + u) % n) = q_R u := by
            dsimp only [q_R]; congr 2; omega
          rw [hqR_eq] at habsR
          linarith [(abs_le.mp habsR).2]
      · exact Or.inr fun u hu ↦ False.elim (by omega)
    rcases hright_or_hom with habR | hhomR
    · exact Or.inl habR
    have hhom_i :
        ∀ t < K, G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α := by
      intro t ht
      dsimp only [q, twoWingAnchor]
      split_ifs with htL
      · exact hhomL t htL
      · exact hhomR (t - K_L) (by omega)
    have hanchor_gap :
        ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K →
          |G.playerCost σ_fr (q t₁) - G.playerCost σ_fr (q t₂)| ≤ (3 / 32 : ℝ) * (256 : ℝ) ^ α :=
      G.isBaseFrozenLocalMin_twoWing_anchor_cost_abs_sub_le hmulticast m a hinj
        Q_step hQ_base c_step hc_nn hc_one hQ_cost hKL_le hjKR_le hK_lt hval_L hval_R hmin_fr
    obtain ⟨w_br, P_br_pre, E_br_suf, D, P_in, e_root,
      hD_ge1, hD_disj, hi_not_D, hw_br_info, hdom_Scand,
      hPbr_sub, hqt_decomp, hPbr_pay, hPin_sub, hsuf_sub_D, hPin_disj,
      heroot_spec, heroot_users, heroot_not_Pin, heroot_not_Pbr, _⟩ :=
      G.exists_baseFrozen_maximalRoot_twoWing_partition hpos hmulticast hmin_fr
        E_ext hExt_sub_fr hExt_not_base hExt_load1 hExt_cls K q
        hq_ne_i hq_inj hhom_i hanchor_gap
    have hKL_sum : K_L ≤ ∑ t ∈ range K_L, (D t).card := by
      calc K_L
          = ∑ _t ∈ range K_L, 1 := by simp
        _ ≤ ∑ t ∈ range K_L, (D t).card :=
            sum_le_sum fun t ht ↦ (hD_ge1 t (lt_of_lt_of_le (mem_range.mp ht) (Nat.le_add_right _ _))).1
    have hKR_sum : K_R ≤ ∑ u ∈ range K_R, (D (K_L + u)).card := by
      calc K_R
          = ∑ _u ∈ range K_R, 1 := by simp
        _ ≤ ∑ u ∈ range K_R, (D (K_L + u)).card :=
            sum_le_sum fun u hu ↦ (hD_ge1 (K_L + u) (by have := mem_range.mp hu; omega)).1
    obtain ⟨τ_abs, hτ_conf, hτ_zero_fn, hτ_drop⟩ :=
      habsorb_fn w_br P_br_pre E_br_suf D P_in
        hKL_sum hKR_sum hD_disj hi_not_D hPbr_sub hqt_decomp hPbr_pay
        hPin_sub hsuf_sub_D hPin_disj
    let M : ℕ := ∑ t ∈ range K, (D t).card
    have hK_le_M : K ≤ M := by
      dsimp only [K, M]
      rw [sum_range_add]
      omega
    refine Or.inr ⟨σ_fr, τ_abs, w_br, e_root, M, hbc_fr, hmin_fr, hpot_fr_le, hK_le_M, hτ_conf,
      fun t ht ↦ ⟨(hw_br_info t ht).1, (hw_br_info t ht).2, (heroot_spec t ht).2⟩,
      hdom_Scand, ?_, hτ_drop⟩
    intro t ht hnot_Q hnot_act
    refine hτ_zero_fn (e_root t) ?_ (heroot_not_Pin t ht) (heroot_not_Pbr t ht) hnot_Q hnot_act
    intro p hep
    by_cases hpi : p = i
    · subst hpi
      rw [hfr_i] at hep
      exact False.elim (hnot_act hep)
    · exact heroot_users t ht p hpi hep

end MaximalRootAntichainTwoWingPartition

section ScheduledTwoWingDescentTrajectory

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- **Single Macro-Step of Tripled-Tour Scheduled Two-Wing Descent (`scheduled_twoWing_macro_step`)**:
From any `IsEoptLocalMin E_opt σ_cur` state of a strictly positive-cost multicast game (`2 ≤ n`)
that is not yet a pure Nash equilibrium, extracts a non-empty zero-load external ear edge set
`E_ext` activated by `a (j₀ % n)` (`j₀ ∈ [n, 2 * n)`), proves boundary-interior exclusion
(`0 < leftHarmonicStart` and `rightHarmonicEnd < 3 * n`) whenever `(256 : ℝ) ^ 2 ≤ ∑ e ∈ E_ext, G.cost e`,
and produces a strictly lower-potential `IsEoptLocalMin E_opt σ_next` state confined to
`supp(σ_cur) ∪ E_opt ∪ E_ext` satisfying the wrap-around / proper-ball potential-drop and
wing-width invariants. -/
theorem scheduled_twoWing_macro_step
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hn2 : 2 ≤ Fintype.card Player)
    (E_opt : Set (Sym2 V))
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q_left : G.graph.Walk r (G.src (a 0)))
    (hQl_opt : ∀ e ∈ Q_left.edges, e ∈ E_opt)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_opt : ∀ s < 3 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 3 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 3 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 3 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    (hQl_end1 : G.walkEdgeCost Q_left ≤ c_step (Fintype.card Player - 1))
    (hQl_end3 : G.walkEdgeCost Q_left ≤ c_step (3 * Fintype.card Player - 1))
    {σ_cur : G.Profile}
    (hmin_cur : G.IsEoptLocalMin E_opt σ_cur)
    (hnot_nash : ¬ G.IsPureNash σ_cur) :
    let n := Fintype.card Player
    let m := 3 * n
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
    ∃ (σ_next : G.Profile) (j₀ : ℕ) (E_ext : Finset (Sym2 V)) (isWrap : Bool),
      G.IsEoptLocalMin E_opt σ_next ∧
      G.rosenthalPotential σ_next < G.rosenthalPotential σ_cur ∧
      n ≤ j₀ ∧ j₀ < 2 * n ∧
      E_ext.Nonempty ∧
      (∀ e ∈ E_ext, G.edgeLoad σ_cur e = 0 ∧ e ∉ E_opt) ∧
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_next p),
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ_cur q)) ∨ e ∈ E_opt ∨ e ∈ E_ext) ∧
      ((256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext, G.cost e) →
        let α := dyadicClass256 (∑ e ∈ E_ext, G.cost e)
        0 < leftHarmonicStart Ref cls α j₀ ∧ rightHarmonicEnd m Ref cls α j₀ < m) ∧
      (isWrap = true →
        G.rosenthalPotential σ_next - G.rosenthalPotential σ_cur ≤
          -(11 / 64 : ℝ) * ((n - 1 : ℕ) : ℝ) * (∑ e ∈ E_ext, G.cost e)) ∧
      (isWrap = false →
        (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext, G.cost e) →
        (∃ e ∈ E_ext, 0 < G.edgeLoad σ_next e) →
        let α := dyadicClass256 (∑ e ∈ E_ext, G.cost e)
        (j₀ - leftHarmonicStart Ref cls α j₀) + (rightHarmonicEnd m Ref cls α j₀ - j₀) < n) := by
  intro n m Ref cls
  have hcard_pos : 0 < n := by dsimp only [n]; omega
  obtain ⟨u, z, w, hu, _, E_ear, P₃, _, hEar_zero, hex_not_opt, _, _,
    hEar_sub_pu, _, _, hpot_act_lt⟩ :=
    G.exists_activeSuffix_single_zeroLoad_ear_of_isEoptLocalMin_not_nash
      hmulticast hmin_cur hnot_nash
  let p_u' := (((σ_cur u).1.takeUntil z hu).append (E_ear.append P₃)).toPath
  let σ_act : G.Profile := Function.update σ_cur u p_u'
  let E_base : Set (Sym2 V) :=
    {e : Sym2 V | (∃ q : Player, e ∈ G.pathEdgeFinset (σ_cur q)) ∨ e ∈ E_opt}
  let E_ext : Finset (Sym2 V) :=
    (G.pathEdgeFinset p_u').filter fun e ↦ G.edgeLoad σ_cur e = 0 ∧ e ∉ E_opt
  have hExt_ne : E_ext.Nonempty := by
    rcases hex_not_opt with ⟨e₀, he₀_ear, he₀_not_opt⟩
    refine ⟨e₀, mem_filter.mpr ⟨hEar_sub_pu (List.mem_toFinset.mpr he₀_ear),
      hEar_zero e₀ he₀_ear, he₀_not_opt⟩⟩
  have hExt_props : ∀ e ∈ E_ext, G.edgeLoad σ_cur e = 0 ∧ e ∉ E_opt :=
    fun e he ↦ (mem_filter.mp he).2
  have hExt_not_base : ∀ e ∈ E_ext, e ∉ E_base := by
    intro e he hbase
    rcases hExt_props e he with ⟨hz0, hno_opt⟩
    rcases hbase with ⟨q, heq⟩ | hopt
    · have hpos_l := G.edgeLoad_pos_of_mem heq
      omega
    · exact hno_opt hopt
  have hact_u_decomp :
      ∀ e ∈ G.pathEdgeFinset (σ_act u), e ∈ E_base ∨ e ∈ E_ext := by
    intro e he
    dsimp only [σ_act] at he; rw [Function.update_self] at he
    by_cases hopt : e ∈ E_opt
    · exact Or.inl (Or.inr hopt)
    · by_cases hz0 : G.edgeLoad σ_cur e = 0
      · exact Or.inr (mem_filter.mpr ⟨he, hz0, hopt⟩)
      · obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hz0)
        exact Or.inl (Or.inl ⟨q, (mem_filter.mp hq).2⟩)
  let k_u := (hsurj u).choose
  have hku_lt : k_u < n := (hsurj u).choose_spec.1
  have hku_eq : a k_u = u := (hsurj u).choose_spec.2
  let j₀ : ℕ := k_u + n
  have hj0_lo : n ≤ j₀ := Nat.le_add_left n k_u
  have hj0_hi : j₀ < 2 * n := by dsimp only [j₀]; omega
  have haj0_eq : a (j₀ % n) = u := by
    dsimp only [j₀]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hku_lt, hku_eq]
  have hact_other_base :
      ∀ p : Player, p ≠ a (j₀ % n) → ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base := by
    intro p hp_ne e hep
    rw [haj0_eq] at hp_ne
    dsimp only [σ_act] at hep; rw [Function.update_of_ne hp_ne] at hep
    exact Or.inl ⟨p, hep⟩
  have hExt_sub_act : E_ext ⊆ G.pathEdgeFinset (σ_act (a (j₀ % n))) := by
    rw [haj0_eq]
    dsimp only [σ_act]; rw [Function.update_self]
    exact filter_subset _ _
  have hQ_base : ∀ s < m, ∀ e ∈ (Q_step s).edges, e ∈ E_base :=
    fun s hs e he ↦ Or.inr (hQ_opt s hs e he)
  let C_ext : ℝ := ∑ e ∈ E_ext, G.cost e
  have hC_lt_pay : C_ext < G.playerCost σ_cur u := by
    have hbar := G.singleMove_activation_barrier σ_cur u p_u' hpot_act_lt
    have hsub_z : E_ext ⊆ (G.pathEdgeFinset p_u').filter (fun e ↦ G.edgeLoad σ_cur e = 0) :=
      fun e he ↦ mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1⟩
    exact lt_of_le_of_lt
      (sum_le_sum_of_subset_of_nonneg hsub_z (fun e _ _ ↦ G.cost_nonneg e)) hbar
  have hno_hit_boundary :
      (256 : ℝ) ^ 2 ≤ C_ext →
        0 < leftHarmonicStart Ref cls (dyadicClass256 C_ext) j₀ ∧
          rightHarmonicEnd m Ref cls (dyadicClass256 C_ext) j₀ < m := by
    intro hC256
    let α := dyadicClass256 C_ext
    have hα2 : 2 ≤ α := two_le_dyadicClass256 hC256
    have hC1 : 1 ≤ C_ext := le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) hC256
    have hpow_le_C : (256 : ℝ) ^ α ≤ C_ext := (dyadicClass256_spec hC1).1
    have hpow_pos : (0 : ℝ) < (256 : ℝ) ^ α := by positivity
    have hrend_le_m : rightHarmonicEnd m Ref cls α j₀ ≤ m :=
      (rightHarmonicEnd_mem_and_valid m Ref cls α (by dsimp only [m]; omega)).2.1
    by_contra hbad
    have hor : leftHarmonicStart Ref cls α j₀ = 0 ∨ rightHarmonicEnd m Ref cls α j₀ = m := by
      rcases Nat.eq_zero_or_pos (leftHarmonicStart Ref cls α j₀) with h0 | hpos_l
      · exact Or.inl h0
      · rcases lt_or_eq_of_le hrend_le_m with hlt_r | heq_r
        · exact False.elim (hbad ⟨hpos_l, hlt_r⟩)
        · exact Or.inr heq_r
    have hcap := G.tripledTour_twoSided_wrapAround_playerCost_le hmulticast hcard_pos hmin_cur
      a hinj hsurj Q_left (fun e he ↦ Or.inr (hQl_opt e he))
      Q_step (fun s hs e he ↦ Or.inr (hQ_opt s hs e he))
      c_step hc_nn hc_one hQ_cost hQl_end1 hQl_end3 hα2 hj0_lo hj0_hi hor u
    linarith
  have hconf_from_act :
      ∀ {τ : G.Profile},
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ p),
          e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₀ % n)))) →
        ∀ {σ_n : G.Profile}, G.EoptConfined E_opt τ σ_n →
        ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_n p),
          (∃ q : Player, e ∈ G.pathEdgeFinset (σ_cur q)) ∨ e ∈ E_opt ∨ e ∈ E_ext := by
    intro τ hτ σ_n hconf p e he
    rcases hconf p e he with ⟨q, heq⟩ | hopt
    · rcases hτ q e heq with hbase | hact_e
      · rcases hbase with hcur | hopt'
        · exact Or.inl hcur
        · exact Or.inr (Or.inl hopt')
      · rw [haj0_eq] at hact_e
        rcases hact_u_decomp e hact_e with hbase | hext
        · rcases hbase with hcur | hopt'
          · exact Or.inl hcur
          · exact Or.inr (Or.inl hopt')
        · exact Or.inr (Or.inr hext)
    · exact Or.inr (Or.inl hopt)
  have hconf_from_base :
      ∀ {τ_ab σ_n : G.Profile},
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) →
        G.EoptConfined E_opt τ_ab σ_n →
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_n p),
          (∃ q : Player, e ∈ G.pathEdgeFinset (σ_cur q)) ∨ e ∈ E_opt ∨ e ∈ E_ext) ∧
        (∀ e ∈ E_ext, G.edgeLoad σ_n e = 0) := by
    intro τ_ab σ_n hτ_base hconf
    have honly_base : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_n p), e ∈ E_base := by
      intro p e he
      rcases hconf p e he with ⟨q, heq⟩ | hopt
      · exact hτ_base q e heq
      · exact Or.inr hopt
    refine ⟨fun p e he ↦ ?_, fun e he ↦ ?_⟩
    · rcases honly_base p e he with hcur | hopt
      · exact Or.inl hcur
      · exact Or.inr (Or.inl hopt)
    · unfold ShapleyNetworkGame.edgeLoad
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p _ hep
      exact hExt_not_base e he (honly_base p e hep)
  by_cases hC256 : (256 : ℝ) ^ 2 ≤ C_ext
  · let α := dyadicClass256 C_ext
    have hα2 : 2 ≤ α := two_le_dyadicClass256 hC256
    have hC1 : 1 ≤ C_ext := le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) hC256
    have hExt_cls : (256 : ℝ) ^ α ≤ C_ext := (dyadicClass256_spec hC1).1
    have hj0_le_m : j₀ ≤ m := by dsimp only [m]; omega
    let ℓ := leftHarmonicStart Ref cls α j₀
    let r_end := rightHarmonicEnd m Ref cls α j₀
    have ⟨hℓ_le, hval_L0⟩ := leftHarmonicStart_le_and_valid Ref cls α j₀
    have ⟨hj_le_r, hr_le_m, hval_R0⟩ := rightHarmonicEnd_mem_and_valid m Ref cls α hj0_le_m
    let K_L := j₀ - ℓ
    let K_R := r_end - j₀
    have hKL_le : K_L ≤ j₀ := Nat.sub_le j₀ ℓ
    have hjKR_le : j₀ + K_R ≤ m := by dsimp only [K_R]; omega
    have hval_L : IsValidHarmonicRange Ref cls α (j₀ - K_L) j₀ := by
      have heq : j₀ - K_L = ℓ := by dsimp only [K_L]; omega
      rwa [heq]
    have hval_R : IsValidHarmonicRange Ref cls α j₀ (j₀ + K_R) := by
      have heq : j₀ + K_R = r_end := by dsimp only [K_R]; omega
      rwa [heq]
    by_cases hwrap : n ≤ K_L + K_R
    · -- Full-game wrap-around: truncate to `K_L' + K_R' = n - 1`!
      have ⟨hKL'_le, hjKR'_le, hK1', hK'_eq, hK'_lt, hval_L', hval_R'⟩ :=
        wrapAround_wing_truncation Ref cls hn2 hKL_le hjKR_le hwrap hval_L hval_R
      rcases G.scheduled_concrete_twoWing_abandon_or_absorb hpos hmulticast E_base m a hinj
          Q_step hQ_base c_step hc_nn hc_one hQ_cost hα2 hKL'_le hjKR'_le hK1' hK'_lt
          hval_L' hval_R' σ_act hact_other_base E_ext hExt_sub_act hExt_not_base hExt_cls with
        ⟨τ_ab, hτ_base, _, hpot_ab⟩ |
        ⟨_, τ_abs, _, _, M, _, _, _, hK'_le_M, hτ_conf, _, _, _, hτ_drop⟩
      · obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt τ_ab
        have ⟨hsupp_n, hzero_n⟩ := hconf_from_base hτ_base hconf_n
        refine ⟨σ_next, j₀, E_ext, false, hmin_n, lt_of_le_of_lt hpot_n (lt_trans hpot_ab hpot_act_lt),
          hj0_lo, hj0_hi, hExt_ne, hExt_props, hsupp_n, hno_hit_boundary,
          fun h ↦ Bool.noConfusion h, fun _ _ ⟨e, he, hpos_e⟩ ↦ ?_⟩
        rw [hzero_n e he] at hpos_e; omega
      · obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt τ_abs
        have hsupp_n := hconf_from_act hτ_conf hconf_n
        have hM_ge : ((n - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (hK'_eq ▸ hK'_le_M)
        have hC_nn : 0 ≤ C_ext := sum_nonneg fun e _ ↦ G.cost_nonneg e
        have hmul_le :
            (11 / 64 : ℝ) * ((n - 1 : ℕ) : ℝ) * C_ext ≤ (11 / 64 : ℝ) * (M : ℝ) * C_ext := by
          have h1 : (11 / 64 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (11 / 64 : ℝ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_ge (by norm_num)
          exact mul_le_mul_of_nonneg_right h1 hC_nn
        have hpot_strict : G.rosenthalPotential σ_next < G.rosenthalPotential σ_cur := by
          linarith [hpot_n, hτ_drop, hpot_act_lt,
            mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 64) (Nat.cast_nonneg M)) hC_nn]
        refine ⟨σ_next, j₀, E_ext, true, hmin_n, hpot_strict,
          hj0_lo, hj0_hi, hExt_ne, hExt_props, hsupp_n, hno_hit_boundary,
          fun _ ↦ (by linarith), fun h ↦ Bool.noConfusion h⟩
    · have hK_lt_n : K_L + K_R < n := Nat.lt_of_not_le hwrap
      by_cases hK1 : 1 ≤ K_L + K_R
      · rcases G.scheduled_concrete_twoWing_abandon_or_absorb hpos hmulticast E_base m a hinj
            Q_step hQ_base c_step hc_nn hc_one hQ_cost hα2 hKL_le hjKR_le hK1 hK_lt_n
            hval_L hval_R σ_act hact_other_base E_ext hExt_sub_act hExt_not_base hExt_cls with
          ⟨τ_ab, hτ_base, _, hpot_ab⟩ |
          ⟨_, τ_abs, _, _, M, _, _, _, _, hτ_conf, _, _, _, hτ_drop⟩
        · obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt τ_ab
          have ⟨hsupp_n, _⟩ := hconf_from_base hτ_base hconf_n
          exact ⟨σ_next, j₀, E_ext, false, hmin_n,
            lt_of_le_of_lt hpot_n (lt_trans hpot_ab hpot_act_lt),
            hj0_lo, hj0_hi, hExt_ne, hExt_props, hsupp_n, hno_hit_boundary,
            fun h ↦ Bool.noConfusion h, fun _ _ _ ↦ hK_lt_n⟩
        · obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt τ_abs
          have hsupp_n := hconf_from_act hτ_conf hconf_n
          have hC_nn : 0 ≤ C_ext := sum_nonneg fun e _ ↦ G.cost_nonneg e
          have hpot_strict : G.rosenthalPotential σ_next < G.rosenthalPotential σ_cur := by
            linarith [hpot_n, hτ_drop, hpot_act_lt,
              mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 64) (Nat.cast_nonneg M)) hC_nn]
          exact ⟨σ_next, j₀, E_ext, false, hmin_n, hpot_strict,
            hj0_lo, hj0_hi, hExt_ne, hExt_props, hsupp_n, hno_hit_boundary,
            fun h ↦ Bool.noConfusion h, fun _ _ _ ↦ hK_lt_n⟩
      · -- Isolated singleton ball `K_L + K_R = 0 < n`
        obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt σ_act
        have hact_self :
            ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_act p),
              e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₀ % n))) := by
          intro p e he
          by_cases hp : p = a (j₀ % n)
          · subst hp; exact Or.inr he
          · exact Or.inl (hact_other_base p hp e he)
        exact ⟨σ_next, j₀, E_ext, false, hmin_n, lt_of_le_of_lt hpot_n hpot_act_lt,
          hj0_lo, hj0_hi, hExt_ne, hExt_props, hconf_from_act hact_self hconf_n,
          hno_hit_boundary, fun h ↦ Bool.noConfusion h, fun _ _ _ ↦ hK_lt_n⟩
  · -- Small-scale activation `C_ext < 256^2`
    obtain ⟨σ_next, hconf_n, hmin_n, hpot_n⟩ := G.exists_isEoptLocalMin_confined E_opt σ_act
    have hact_self :
        ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_act p),
          e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₀ % n))) := by
      intro p e he
      by_cases hp : p = a (j₀ % n)
      · subst hp; exact Or.inr he
      · exact Or.inl (hact_other_base p hp e he)
    exact ⟨σ_next, j₀, E_ext, false, hmin_n, lt_of_le_of_lt hpot_n hpot_act_lt,
      hj0_lo, hj0_hi, hExt_ne, hExt_props, hconf_from_act hact_self hconf_n,
      fun h ↦ False.elim (hC256 h), fun h ↦ Bool.noConfusion h,
      fun _ h _ ↦ False.elim (hC256 h)⟩

/-- **Complete Finite Unconditional Scheduled Two-Wing Descent Trajectory
(`exists_scheduled_twoWing_trajectory_equilibrium`)**:
Starting from any `E_opt`-supported profile `σ₀` in a strictly positive-cost multicast game with
`2 ≤ Fintype.card Player` and tripled optimal terminal-shortcut tour `(a, Q_left, Q_step, c_step)`
inside `E_opt`, finite iteration of `scheduled_twoWing_macro_step` terminates unconditionally at a
pure Nash equilibrium `σ T` with:
1. `σ 0 = σ₀`, monotone nonincreasing `rosenthalPotential` along all `t < T`, and
   `G.rosenthalPotential (σ T) ≤ G.rosenthalPotential σ₀`;
2. `G.IsPureNash (σ T)` and `G.IsEoptLocalMin E_opt (σ T)` (and `IsEoptLocalMin E_opt (σ t)` at
   every post-relaxation state `1 ≤ t ≤ T`);
3. every active external edge `e ∉ E_opt` at `σ T` belongs to `E_ext_step t` for some `t < T`;
4. zero boundary-hitting scale-`≥ 2` activations (`0 < leftHarmonicStart` and
   `rightHarmonicEnd < 3 * n` whenever `(256 : ℝ) ^ 2 ≤ ∑ e ∈ E_ext_step t, G.cost e`);
5. every non-wrap scale-`≥ 2` step `t < T` that leaves any edge of `E_ext_step t` active at
   `σ (t + 1)` has strictly proper two-sided wing width `< n`; and
6. cumulative external ear cost across all full-game wrap-around steps (`isWrap t = true`) is
   at most `(128 / 11) * G.socialCost σ₀`. -/
theorem exists_scheduled_twoWing_trajectory_equilibrium
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hn2 : 2 ≤ Fintype.card Player)
    (E_opt : Set (Sym2 V))
    (σ₀ : G.Profile)
    (hσ₀_opt : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ₀ p), e ∈ E_opt)
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q_left : G.graph.Walk r (G.src (a 0)))
    (hQl_opt : ∀ e ∈ Q_left.edges, e ∈ E_opt)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_opt : ∀ s < 3 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 3 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 3 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 3 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    (hQl_end1 : G.walkEdgeCost Q_left ≤ c_step (Fintype.card Player - 1))
    (hQl_end3 : G.walkEdgeCost Q_left ≤ c_step (3 * Fintype.card Player - 1)) :
    let n := Fintype.card Player
    let m := 3 * n
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
    ∃ (T : ℕ) (σ : ℕ → G.Profile) (j_step : ℕ → ℕ)
      (E_ext_step : ℕ → Finset (Sym2 V)) (isWrap : ℕ → Bool),
      σ 0 = σ₀ ∧
      (∀ t < T, G.rosenthalPotential (σ (t + 1)) ≤ G.rosenthalPotential (σ t)) ∧
      G.rosenthalPotential (σ T) ≤ G.rosenthalPotential σ₀ ∧
      G.IsPureNash (σ T) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ T → G.IsEoptLocalMin E_opt (σ t)) ∧
      (∀ t < T, n ≤ j_step t ∧ j_step t < 2 * n) ∧
      (∀ t < T, ∀ e ∈ E_ext_step t, G.edgeLoad (σ t) e = 0 ∧ e ∉ E_opt) ∧
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ T p),
        e ∈ E_opt ∨ ∃ t < T, e ∈ E_ext_step t) ∧
      (∀ t < T, (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext_step t, G.cost e) →
        let α := dyadicClass256 (∑ e ∈ E_ext_step t, G.cost e)
        0 < leftHarmonicStart Ref cls α (j_step t) ∧
          rightHarmonicEnd m Ref cls α (j_step t) < m) ∧
      (∀ t < T, isWrap t = false →
        (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext_step t, G.cost e) →
        (∃ e ∈ E_ext_step t, 0 < G.edgeLoad (σ (t + 1)) e) →
        let α := dyadicClass256 (∑ e ∈ E_ext_step t, G.cost e)
        (j_step t - leftHarmonicStart Ref cls α (j_step t)) +
          (rightHarmonicEnd m Ref cls α (j_step t) - j_step t) < n) ∧
      (∑ t ∈ (range T).filter (fun t ↦ isWrap t = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ (128 / 11 : ℝ) * G.socialCost σ₀ := by
  intro n m Ref cls
  have hfrom_min :
      ∀ (rk : ℕ) (σ_cur : G.Profile),
        (univ.filter fun τ : G.Profile ↦
          G.rosenthalPotential τ < G.rosenthalPotential σ_cur).card = rk →
        G.IsEoptLocalMin E_opt σ_cur →
        ∃ (T' : ℕ) (σ' : ℕ → G.Profile) (j' : ℕ → ℕ)
          (E' : ℕ → Finset (Sym2 V)) (w' : ℕ → Bool),
          σ' 0 = σ_cur ∧
          (∀ t < T', G.rosenthalPotential (σ' (t + 1)) ≤ G.rosenthalPotential (σ' t)) ∧
          G.rosenthalPotential (σ' T') ≤ G.rosenthalPotential σ_cur ∧
          G.IsPureNash (σ' T') ∧
          (∀ t ≤ T', G.IsEoptLocalMin E_opt (σ' t)) ∧
          (∀ t < T', n ≤ j' t ∧ j' t < 2 * n) ∧
          (∀ t < T', ∀ e ∈ E' t, G.edgeLoad (σ' t) e = 0 ∧ e ∉ E_opt) ∧
          (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ' T' p),
            (∃ q : Player, e ∈ G.pathEdgeFinset (σ_cur q)) ∨
              e ∈ E_opt ∨ ∃ t < T', e ∈ E' t) ∧
          (∀ t < T', (256 : ℝ) ^ 2 ≤ (∑ e ∈ E' t, G.cost e) →
            let α := dyadicClass256 (∑ e ∈ E' t, G.cost e)
            0 < leftHarmonicStart Ref cls α (j' t) ∧
              rightHarmonicEnd m Ref cls α (j' t) < m) ∧
          (∀ t < T', w' t = true →
            G.rosenthalPotential (σ' (t + 1)) - G.rosenthalPotential (σ' t) ≤
              -(11 / 64 : ℝ) * ((n - 1 : ℕ) : ℝ) * (∑ e ∈ E' t, G.cost e)) ∧
          (∀ t < T', w' t = false →
            (256 : ℝ) ^ 2 ≤ (∑ e ∈ E' t, G.cost e) →
            (∃ e ∈ E' t, 0 < G.edgeLoad (σ' (t + 1)) e) →
            let α := dyadicClass256 (∑ e ∈ E' t, G.cost e)
            (j' t - leftHarmonicStart Ref cls α (j' t)) +
              (rightHarmonicEnd m Ref cls α (j' t) - j' t) < n) := by
    intro rk
    induction rk using Nat.strong_induction_on with
    | h rk ih =>
      intro σ_cur hrk hmin_cur
      by_cases hnash : G.IsPureNash σ_cur
      · refine ⟨0, fun _ ↦ σ_cur, fun _ ↦ n, fun _ ↦ ∅, fun _ ↦ false,
          rfl, fun _ ht ↦ False.elim (by omega), le_rfl, hnash,
          fun _ _ ↦ hmin_cur,
          fun _ ht ↦ False.elim (by omega),
          fun _ ht ↦ False.elim (by omega),
          fun p e he ↦ Or.inl ⟨p, he⟩,
          fun _ ht ↦ False.elim (by omega),
          fun _ ht ↦ False.elim (by omega),
          fun _ ht ↦ False.elim (by omega)⟩
      · obtain ⟨σ_next, j₀, E_ext, w₀, hmin_next, hpot_lt, hj0_lo, hj0_hi,
          _, hExt_props, hsupp_next, hno_hit, hwrap_drop, hproper_width⟩ :=
          G.scheduled_twoWing_macro_step hpos hmulticast hn2 E_opt a hinj hsurj
            Q_left hQl_opt Q_step hQ_opt c_step hc_nn hc_one hQ_cost
            hQl_end1 hQl_end3 hmin_cur hnash
        have hrk_lt :
            (univ.filter fun τ : G.Profile ↦
              G.rosenthalPotential τ < G.rosenthalPotential σ_next).card < rk := by
          rw [← hrk]
          apply card_lt_card
          rw [ssubset_iff_subset_not_subset]
          refine ⟨fun τ hτ ↦ mem_filter.mpr ⟨mem_univ τ, lt_trans (mem_filter.mp hτ).2 hpot_lt⟩,
            fun hrev ↦ ?_⟩
          have hm := hrev (mem_filter.mpr ⟨mem_univ σ_next, hpot_lt⟩)
          exact lt_irrefl _ (mem_filter.mp hm).2
        obtain ⟨T', σ', j', E', w', h0', hmono', hlast_le', hnash', hmin_all',
          hj_bds', hE_props', hsupp_last', hno_hit', hwrap_drop', hproper_width'⟩ :=
          ih _ hrk_lt σ_next rfl hmin_next
        let σ_cat : ℕ → G.Profile
          | 0 => σ_cur
          | t + 1 => σ' t
        let j_cat : ℕ → ℕ
          | 0 => j₀
          | t + 1 => j' t
        let E_cat : ℕ → Finset (Sym2 V)
          | 0 => E_ext
          | t + 1 => E' t
        let w_cat : ℕ → Bool
          | 0 => w₀
          | t + 1 => w' t
        refine ⟨T' + 1, σ_cat, j_cat, E_cat, w_cat, rfl, ?_, ?_, hnash', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro t ht
          cases t with
          | zero =>
            change G.rosenthalPotential (σ' 0) ≤ G.rosenthalPotential σ_cur
            rw [h0']; exact le_of_lt hpot_lt
          | succ s =>
            exact hmono' s (by omega)
        · change G.rosenthalPotential (σ' T') ≤ G.rosenthalPotential σ_cur
          exact le_trans hlast_le' (le_of_lt hpot_lt)
        · intro t ht
          cases t with
          | zero => exact hmin_cur
          | succ s => exact hmin_all' s (by omega)
        · intro t ht
          cases t with
          | zero => exact ⟨hj0_lo, hj0_hi⟩
          | succ s => exact hj_bds' s (by omega)
        · intro t ht
          cases t with
          | zero => exact hExt_props
          | succ s => exact hE_props' s (by omega)
        · intro p e he
          rcases hsupp_last' p e he with ⟨q, heq_n⟩ | hopt | ⟨t, ht, het⟩
          · rcases hsupp_next q e heq_n with hcur | hopt | hext0
            · exact Or.inl hcur
            · exact Or.inr (Or.inl hopt)
            · exact Or.inr (Or.inr ⟨0, Nat.zero_lt_succ T', hext0⟩)
          · exact Or.inr (Or.inl hopt)
          · exact Or.inr (Or.inr ⟨t + 1, Nat.succ_lt_succ ht, het⟩)
        · intro t ht
          cases t with
          | zero => exact hno_hit
          | succ s => exact hno_hit' s (by omega)
        · intro t ht
          cases t with
          | zero =>
            change w₀ = true →
              G.rosenthalPotential (σ' 0) - G.rosenthalPotential σ_cur ≤ _
            rw [h0']; exact hwrap_drop
          | succ s => exact hwrap_drop' s (by omega)
        · intro t ht
          cases t with
          | zero =>
            change w₀ = false → _ → (∃ e ∈ E_ext, 0 < G.edgeLoad (σ' 0) e) → _
            rw [h0']; exact hproper_width
          | succ s => exact hproper_width' s (by omega)
  obtain ⟨σ_init, hconf_init, hmin_init, hpot_init_le⟩ :=
    G.exists_isEoptLocalMin_confined E_opt σ₀
  have hinit_opt : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_init p), e ∈ E_opt := by
    intro p e he
    rcases hconf_init p e he with ⟨q, heq⟩ | hopt
    · exact hσ₀_opt q e heq
    · exact hopt
  obtain ⟨T', σ', j', E', w', h0', hmono', hlast_le', hnash', hmin_all',
    hj_bds', hE_props', hsupp_last', hno_hit', hwrap_drop', hproper_width'⟩ :=
    hfrom_min _ σ_init rfl hmin_init
  let T : ℕ := T' + 1
  let σ : ℕ → G.Profile
    | 0 => σ₀
    | t + 1 => σ' t
  let j_step : ℕ → ℕ
    | 0 => n
    | t + 1 => j' t
  let E_ext_step : ℕ → Finset (Sym2 V)
    | 0 => ∅
    | t + 1 => E' t
  let isWrap : ℕ → Bool
    | 0 => false
    | t + 1 => w' t
  have hmono_all : ∀ t < T, G.rosenthalPotential (σ (t + 1)) ≤ G.rosenthalPotential (σ t) := by
    intro t ht
    cases t with
    | zero =>
      change G.rosenthalPotential (σ' 0) ≤ G.rosenthalPotential σ₀
      rw [h0']; exact hpot_init_le
    | succ s =>
      exact hmono' s (by omega)
  have hwrap_cost_le :
      (∑ t ∈ (range T).filter (fun t ↦ isWrap t = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ (128 / 11 : ℝ) * G.socialCost σ₀ := by
    let S_wrap := (range T).filter (fun t ↦ isWrap t = true)
    have h1 :=
      G.fullGame_wrapAround_trajectory_cost_le hn2 T σ hmono_all
        S_wrap (filter_subset _ _)
        (fun _ ↦ n - 1)
        (fun t ↦ ∑ e ∈ E_ext_step t, G.cost e)
        (fun t _ ↦ sum_nonneg fun e _ ↦ G.cost_nonneg e)
        (fun _ _ ↦ le_rfl)
        (fun t ht ↦ by
          rcases mem_filter.mp ht with ⟨ht_r, hw_true⟩
          have ht_lt : t < T := mem_range.mp ht_r
          cases t with
          | zero => cases hw_true
          | succ s =>
            exact hwrap_drop' s (by omega) hw_true)
    simpa only [σ] using h1
  refine ⟨T, σ, j_step, E_ext_step, isWrap, rfl, hmono_all,
    le_trans hlast_le' hpot_init_le, hnash', ?_, ?_, ?_, ?_, ?_, ?_, hwrap_cost_le⟩
  · intro t ht1 htT
    cases t with
    | zero => omega
    | succ s => exact hmin_all' s (by omega)
  · intro t ht
    cases t with
    | zero =>
      change n ≤ n ∧ n < 2 * n
      exact ⟨le_rfl, by dsimp only [n]; omega⟩
    | succ s => exact hj_bds' s (by omega)
  · intro t ht
    cases t with
    | zero => intro e he; simp [E_ext_step] at he
    | succ s => exact hE_props' s (by omega)
  · intro p e he
    rcases hsupp_last' p e he with ⟨q, heq_init⟩ | hopt | ⟨s, hs, hes⟩
    · exact Or.inl (hinit_opt q e heq_init)
    · exact Or.inl hopt
    · exact Or.inr ⟨s + 1, Nat.succ_lt_succ hs, hes⟩
  · intro t ht
    cases t with
    | zero =>
      intro h256
      have h0_sum : (∑ e ∈ E_ext_step 0, G.cost e) = 0 := by simp [E_ext_step]
      rw [h0_sum] at h256
      norm_num at h256
    | succ s => exact hno_hit' s (by omega)
  · intro t ht
    cases t with
    | zero =>
      intro _ h256 _
      have h0_sum : (∑ e ∈ E_ext_step 0, G.cost e) = 0 := by simp [E_ext_step]
      rw [h0_sum] at h256
      norm_num at h256
    | succ s => exact hproper_width' s (by omega)

end ScheduledTwoWingDescentTrajectory

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
