/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.ArborescenceEarTransfer

/-!
# Closest-Visitor & Minimum-External-Cost Critical-Ear Transfer

Selects a critical zero-load external ear minimizing external activation cost
`∑ e ∈ S_ext, G.cost e` across all `IsCriticalZeroLoadExtEar E_opt σ` ears at any non-Nash
`IsEoptLocalMin E_opt σ` profile, transfers it cleanly to a closest visitor `u ∈ Vis` minimizing
`walkCost (takeUntil z)`, and establishes both the `Vis`-subtree cascade `τ_sub` and the
abandoned-segment bound `(Vis.card : ℝ) * walkEdgeCost E_ear < walkEdgeCost P_ab`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section ClosestVisitorEarTransfer

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Predicate stating that `S_ext` is the nonempty external edge set `E_ear \ E_opt` of an
improving single zero-load external ear with active suffix at profile `σ`. -/
def IsCriticalZeroLoadExtEar (E_opt : Set (Sym2 V)) (σ : G.Profile)
    (S_ext : Finset (Sym2 V)) : Prop :=
  S_ext.Nonempty ∧
  S_ext ⊆ G.graph.edgeFinset ∧
  (∀ e ∈ S_ext, G.edgeLoad σ e = 0 ∧ e ∉ E_opt) ∧
  ∃ (u₀ : Player) (z w : V) (hu₀ : z ∈ (σ u₀).1.support)
    (_ : G.IsActiveVertex σ w) (E_ear : G.graph.Walk z w)
    (P₃ : G.graph.Walk w (G.dst u₀)),
    E_ear.IsPath ∧
    (∀ e ∈ E_ear.edges, G.edgeLoad σ e = 0) ∧
    (E_ear.edges.toFinset.filter fun e ↦ e ∉ E_opt) = S_ext ∧
    (∀ v ∈ E_ear.support, v = z ∨ v = w ∨ ¬ G.IsActiveVertex σ v) ∧
    (∀ e ∈ P₃.edges, ∃ p : Player, e ∈ G.pathEdgeFinset (σ p)) ∧
    let p_u₀' := (((σ u₀).1.takeUntil z hu₀).append (E_ear.append P₃)).toPath
    E_ear.edges.toFinset ⊆ G.pathEdgeFinset p_u₀' ∧
    G.playerCost (Function.update σ u₀ p_u₀') u₀ < G.playerCost σ u₀

private lemma arborescence_ear_cascade_and_abandoned
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    {u₀ : Player} {z w : V} (hu₀ : z ∈ (σ u₀).1.support)
    {E_ear : G.graph.Walk z w} {P₃ : G.graph.Walk w (G.dst u₀)}
    (hEar_zero : ∀ e ∈ E_ear.edges, G.edgeLoad σ e = 0)
    (hP₃_act : ∀ e ∈ P₃.edges, ∃ p : Player, e ∈ G.pathEdgeFinset (σ p))
    (hEar_not_P₃ : ∀ e ∈ E_ear.edges, e ∉ P₃.edges)
    (hpu₀_walk_eq :
      ((((σ u₀).1.takeUntil z hu₀).append (E_ear.append P₃)).toPath).1 =
        ((σ u₀).1.takeUntil z hu₀).append (E_ear.append P₃.bypass))
    (hpc_u₀_lt :
      G.playerCost
        (Function.update σ u₀ ((((σ u₀).1.takeUntil z hu₀).append (E_ear.append P₃)).toPath)) u₀ <
        G.playerCost σ u₀) :
    let Vis : Finset Player := univ.filter fun p : Player ↦ z ∈ (σ p).1.support
    ∃ (v_m : V) (P_ab : G.graph.Walk z v_m) (τ_sub : G.Profile),
      (∀ p ∈ Vis, P_ab.edges.toFinset ⊆ G.pathEdgeFinset (σ p)) ∧
      (Vis.card : ℝ) * G.walkEdgeCost E_ear < G.walkEdgeCost P_ab ∧
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_sub p),
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_ear.edges.toFinset) ∧
      G.rosenthalPotential τ_sub - G.rosenthalPotential σ <
        -((Vis.card : ℝ) - harmonicSum Vis.card) * G.walkEdgeCost E_ear := by
  intro Vis
  have hu₀_Vis : u₀ ∈ Vis := mem_filter.mpr ⟨mem_univ u₀, hu₀⟩
  have hVis_pos : 1 ≤ Vis.card := card_pos.mpr ⟨u₀, hu₀_Vis⟩
  have hP₃_clean_act : ∀ e ∈ P₃.bypass.edges, ∃ q : Player, e ∈ G.pathEdgeFinset (σ q) :=
    fun e he ↦ hP₃_act e (Walk.edges_bypass_subset_edges P₃ he)
  obtain ⟨v_m, hvm_D, hvm_P, hfirst_DP⟩ :=
    exists_first_shared_vertex_on_walk_aet (((σ u₀).1).dropUntil z hu₀) P₃.bypass
  let P_ab : G.graph.Walk z v_m := (((σ u₀).1).dropUntil z hu₀).takeUntil v_m hvm_D
  let P_gain : G.graph.Walk w v_m := P₃.bypass.takeUntil v_m hvm_P
  let P_tail_u₀ : G.graph.Walk v_m (G.dst u₀) := (((σ u₀).1).dropUntil z hu₀).dropUntil v_m hvm_D
  have hP₃_drop_eq : P₃.bypass.dropUntil v_m hvm_P = P_tail_u₀ := by
    have hvm_u₀ := Walk.support_dropUntil_subset_support (σ u₀).1 hu₀ hvm_D
    exact (G.isEoptLocalMin_activeSimplePath_to_root_eq_dropUntil hpos hmulticast hmin
      (hmulticast u₀) _ ((Walk.bypass_isPath P₃).dropUntil hvm_P)
      (fun e he ↦ hP₃_clean_act e (Walk.edges_dropUntil_subset_edges _ hvm_P he)) hvm_u₀).trans
      (G.isEoptLocalMin_activeSimplePath_to_root_eq_dropUntil hpos hmulticast hmin
        (hmulticast u₀) P_tail_u₀ (((σ u₀).2.dropUntil hu₀).dropUntil hvm_D)
        (fun e he ↦ ⟨u₀, (G.mem_pathEdgeFinset (σ u₀) e).mpr
          (Walk.edges_dropUntil_subset_edges (σ u₀).1 hu₀
            (Walk.edges_dropUntil_subset_edges _ hvm_D he))⟩) hvm_u₀).symm
  have hdisj_ab_gain : Disjoint P_ab.edges.toFinset P_gain.edges.toFinset := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    have hm₁ := List.mem_toFinset.mp he₁; have hm₂ := List.mem_toFinset.mp he₂
    induction e using Sym2.ind with
    | _ a b =>
      exact (P_ab.edges_subset_edgeSet hm₁).ne
        ((hfirst_DP a (Walk.fst_mem_support_of_mem_edges P_ab hm₁)
            (Walk.support_takeUntil_subset_support _ hvm_P
              (Walk.fst_mem_support_of_mem_edges P_gain hm₂))).trans
          (hfirst_DP b (Walk.snd_mem_support_of_mem_edges P_ab hm₁)
            (Walk.support_takeUntil_subset_support _ hvm_P
              (Walk.snd_mem_support_of_mem_edges P_gain hm₂))).symm)
  have hdisj_ear_gain : Disjoint E_ear.edges.toFinset P_gain.edges.toFinset := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    exact hEar_not_P₃ e (List.mem_toFinset.mp he₁)
      (Walk.edges_bypass_subset_edges P₃
        (Walk.edges_takeUntil_subset_edges _ hvm_P (List.mem_toFinset.mp he₂)))
  have hDz_eq_all : ∀ (p : Player) (hp : p ∈ Vis),
      ((σ p).1).dropUntil z (mem_filter.mp hp).2 =
        G.castDstWalk ((hmulticast u₀).trans (hmulticast p).symm) (((σ u₀).1).dropUntil z hu₀) :=
    fun p hp ↦ G.isEoptLocalMin_posCost_dropUntil_eq hpos hmulticast hmin (mem_filter.mp hp).2 hu₀
  have hDz_decomp : ((σ u₀).1).dropUntil z hu₀ = P_ab.append P_tail_u₀ :=
    (Walk.take_spec (((σ u₀).1).dropUntil z hu₀) hvm_D).symm
  let P_in_z : ∀ p ∈ Vis, G.graph.Walk (G.src p) z :=
    fun p hp ↦ ((σ p).1).takeUntil z (mem_filter.mp hp).2
  let P_tail : ∀ p ∈ Vis, G.graph.Walk v_m (G.dst p) :=
    fun p _ ↦ G.castDstWalk ((hmulticast u₀).trans (hmulticast p).symm) P_tail_u₀
  have hin_sub : ∀ p (hp : p ∈ Vis), (P_in_z p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p) := by
    intro p hp e he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 (mem_filter.mp hp).2,
      Walk.edges_append, List.mem_append]
    exact Or.inl (List.mem_toFinset.mp he)
  have htail_sub : ∀ p (hp : p ∈ Vis), (P_tail p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p) := by
    intro p hp e he
    have hm : e ∈ P_tail_u₀.edges := by
      have h1 := List.mem_toFinset.mp he; dsimp only [P_tail] at h1; rwa [G.castDstWalk_edges] at h1
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 (mem_filter.mp hp).2,
      Walk.edges_append, List.mem_append, hDz_eq_all p hp, G.castDstWalk_edges,
      hDz_decomp, Walk.edges_append, List.mem_append]
    exact Or.inr (Or.inr hm)
  have hab_sub : ∀ p ∈ Vis, P_ab.edges.toFinset ⊆ G.pathEdgeFinset (σ p) := by
    intro p hp e he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 (mem_filter.mp hp).2,
      Walk.edges_append, List.mem_append, hDz_eq_all p hp, G.castDstWalk_edges,
      hDz_decomp, Walk.edges_append, List.mem_append]
    exact Or.inr (Or.inl (List.mem_toFinset.mp he))
  have hdisj_ab_in :
      ∀ p (hp : p ∈ Vis), Disjoint P_ab.edges.toFinset (P_in_z p hp).edges.toFinset := by
    intro p hp
    refine (isPath_takeUntil_disjoint_dropUntil_aet (σ p).2 (mem_filter.mp hp).2).symm.mono_left
      fun e he ↦ List.mem_toFinset.mpr ?_
    rw [hDz_eq_all p hp, G.castDstWalk_edges, hDz_decomp, Walk.edges_append, List.mem_append]
    exact Or.inl (List.mem_toFinset.mp he)
  have hdisj_ab_tail :
      ∀ p (hp : p ∈ Vis), Disjoint P_ab.edges.toFinset (P_tail p hp).edges.toFinset := by
    intro p hp
    refine (isPath_takeUntil_disjoint_dropUntil_aet ((σ u₀).2.dropUntil hu₀) hvm_D).mono_right
      fun e he ↦ ?_
    have h1 := List.mem_toFinset.mp he; dsimp only [P_tail] at h1; rw [G.castDstWalk_edges] at h1
    exact List.mem_toFinset.mpr h1
  let τ_sub := G.subtreeEarRerouteProfile σ Vis P_in_z E_ear P_gain P_tail
  have hpot_sub :=
    G.rosenthalPotential_subtreeEarReroute_sub_le σ Vis hVis_pos P_in_z E_ear P_ab ∅ P_gain P_tail
      hin_sub htail_sub hab_sub (empty_subset _) (fun e he ↦ False.elim (notMem_empty e he))
      (fun e he ↦ hEar_zero e (List.mem_toFinset.mp he))
      hdisj_ear_gain hdisj_ab_gain hdisj_ab_in hdisj_ab_tail
  let p_u₀' := (((σ u₀).1.takeUntil z hu₀).append (E_ear.append P₃)).toPath
  have hP₃_decomp : P₃.bypass = P_gain.append P_tail_u₀ := by
    rw [← hP₃_drop_eq]; exact (Walk.take_spec P₃.bypass hvm_P).symm
  let E_keep := ((σ u₀).1.takeUntil z hu₀).edges.toFinset ∪ P_tail_u₀.edges.toFinset
  have hσu₀_edges : G.pathEdgeFinset (σ u₀) = E_keep ∪ P_ab.edges.toFinset := by
    ext e; rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ u₀).1 hu₀, hDz_decomp,
      Walk.edges_append, Walk.edges_append]
    simp only [E_keep, List.mem_append, mem_union, List.mem_toFinset]; tauto
  have hpu₀_edges : G.pathEdgeFinset p_u₀' =
      E_keep ∪ (E_ear.edges.toFinset ∪ P_gain.edges.toFinset) := by
    ext e; rw [G.mem_pathEdgeFinset, hpu₀_walk_eq, hP₃_decomp,
      Walk.edges_append, Walk.edges_append, Walk.edges_append]
    simp only [E_keep, List.mem_append, mem_union, List.mem_toFinset]; tauto
  have hdisj_keep_ab : Disjoint E_keep P_ab.edges.toFinset := by
    rw [disjoint_union_left]
    exact ⟨(hdisj_ab_in u₀ hu₀_Vis).symm,
      (isPath_takeUntil_disjoint_dropUntil_aet ((σ u₀).2.dropUntil hu₀) hvm_D).symm⟩
  have hdisj_keep_new : Disjoint E_keep (E_ear.edges.toFinset ∪ P_gain.edges.toFinset) := by
    have hnd_pu : p_u₀'.1.edges.Nodup := p_u₀'.2.edges_nodup
    rw [hpu₀_walk_eq, hP₃_decomp, Walk.edges_append, Walk.edges_append, Walk.edges_append] at hnd_pu
    rcases List.nodup_append.mp hnd_pu with ⟨_, hnd2, hd_A⟩
    rcases List.nodup_append.mp hnd2 with ⟨_, hnd3, hd_Ear⟩
    rcases List.nodup_append.mp hnd3 with ⟨_, _, hd_Gain⟩
    rw [Finset.disjoint_left]; intro e heK heN
    rcases mem_union.mp heK with heA | heT
    · rcases mem_union.mp heN with heE | heG
      · exact hd_A e (List.mem_toFinset.mp heA) e
          (List.mem_append_left _ (List.mem_toFinset.mp heE)) rfl
      · exact hd_A e (List.mem_toFinset.mp heA) e
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_toFinset.mp heG))) rfl
    · rcases mem_union.mp heN with heE | heG
      · exact hd_Ear e (List.mem_toFinset.mp heE) e
          (List.mem_append_right _ (List.mem_toFinset.mp heT)) rfl
      · exact hd_Gain e (List.mem_toFinset.mp heG) e (List.mem_toFinset.mp heT) rfl
  have hΔ_single :
      G.walkEdgeCost E_ear +
          (∑ e ∈ P_gain.edges.toFinset, G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ)) -
          (∑ e ∈ P_ab.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) < 0 := by
    suffices heq :
        G.walkEdgeCost E_ear +
            (∑ e ∈ P_gain.edges.toFinset, G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ)) -
            (∑ e ∈ P_ab.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
          G.playerCost (Function.update σ u₀ p_u₀') u₀ - G.playerCost σ u₀ by linarith
    rw [G.playerCost_update_eq_sum_marginalPrice σ u₀ p_u₀']
    unfold playerCost
    rw [hpu₀_edges, hσu₀_edges, sum_union hdisj_keep_new, sum_union hdisj_ear_gain,
      sum_union hdisj_keep_ab]
    have h1 : (∑ e ∈ E_keep, G.marginalPrice σ u₀ e) =
        ∑ e ∈ E_keep, G.cost e / (G.edgeLoad σ e : ℝ) :=
      sum_congr rfl fun e he ↦ by
        have hm : e ∈ G.pathEdgeFinset (σ u₀) := by rw [hσu₀_edges]; exact mem_union_left _ he
        unfold marginalPrice; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hm)]
    have h2 : (∑ e ∈ E_ear.edges.toFinset, G.marginalPrice σ u₀ e) = G.walkEdgeCost E_ear :=
      sum_congr rfl fun e he ↦ by
        have hz0 := hEar_zero e (List.mem_toFinset.mp he)
        have hnu : e ∉ G.pathEdgeFinset (σ u₀) := fun hm ↦ by
          have hl := G.edgeLoad_pos_of_mem hm; omega
        unfold marginalPrice
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnu h), hz0]
        simp
    have h3 : (∑ e ∈ P_gain.edges.toFinset, G.marginalPrice σ u₀ e) =
        ∑ e ∈ P_gain.edges.toFinset, G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ) :=
      sum_congr rfl fun e he ↦ by
        have hnu : e ∉ G.pathEdgeFinset (σ u₀) := by
          rw [hσu₀_edges, mem_union]
          rintro (hK | hAb)
          · exact Finset.disjoint_left.mp hdisj_keep_new hK (mem_union_right _ he)
          · exact Finset.disjoint_left.mp hdisj_ab_gain hAb he
        unfold marginalPrice; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnu h)]
        push_cast; rfl
    rw [h1, h2, h3]; ring
  have hL_pos_r : (0 : ℝ) < (Vis.card : ℝ) := by exact_mod_cast hVis_pos
  have hab_lt : (Vis.card : ℝ) * G.walkEdgeCost E_ear < G.walkEdgeCost P_ab := by
    have hgain_nn : 0 ≤ ∑ e ∈ P_gain.edges.toFinset, G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ) :=
      sum_nonneg fun e _ ↦ div_nonneg (G.cost_nonneg e) (by positivity)
    calc (Vis.card : ℝ) * G.walkEdgeCost E_ear
        < (Vis.card : ℝ) * ∑ e ∈ P_ab.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ) :=
          mul_lt_mul_of_pos_left (by linarith) hL_pos_r
      _ = ∑ e ∈ P_ab.edges.toFinset, (Vis.card : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ)) := by
          rw [mul_sum]
      _ ≤ ∑ e ∈ P_ab.edges.toFinset, G.cost e := sum_le_sum fun e he ↦ by
          have hload_ge : Vis.card ≤ G.edgeLoad σ e :=
            card_le_card fun p hp ↦ mem_filter.mpr ⟨mem_univ p, hab_sub p hp he⟩
          have hload_r : (Vis.card : ℝ) ≤ (G.edgeLoad σ e : ℝ) := by exact_mod_cast hload_ge
          have hload_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) := lt_of_lt_of_le hL_pos_r hload_r
          rw [mul_div_assoc', div_le_iff₀ hload_pos]
          nlinarith [mul_le_mul_of_nonneg_left hload_r (G.cost_nonneg e)]
      _ = G.walkEdgeCost P_ab := rfl
  have hΔ₁_neg := mul_neg_of_pos_of_neg hL_pos_r hΔ_single
  simp only [sum_empty, mul_zero, sub_zero] at hpot_sub
  refine ⟨v_m, P_ab, τ_sub, hab_sub, hab_lt, fun p e he ↦ ?_, by linarith⟩
  by_cases hp : p ∈ Vis
  · dsimp only [τ_sub, subtreeEarRerouteProfile, upstreamSuperEdgeShortcutProfile] at he
    rw [dite_eq_left_of_eq_true (eq_true hp)] at he
    have hm := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset _ e).mp he)
    rw [Walk.edges_append, Walk.edges_append, Walk.edges_append] at hm
    simp only [List.mem_append] at hm
    rcases hm with hIn | ((hEar | hGain) | hTail)
    · exact Or.inl ⟨p, hin_sub p hp (List.mem_toFinset.mpr hIn)⟩
    · exact Or.inr (List.mem_toFinset.mpr hEar)
    · exact Or.inl (hP₃_clean_act e (Walk.edges_takeUntil_subset_edges _ hvm_P hGain))
    · exact Or.inl ⟨p, htail_sub p hp (List.mem_toFinset.mpr hTail)⟩
  · dsimp only [τ_sub, subtreeEarRerouteProfile, upstreamSuperEdgeShortcutProfile] at he
    rw [dite_eq_right_of_eq_false (eq_false hp)] at he
    exact Or.inl ⟨p, he⟩

/-- **Minimum-External-Cost & Closest-Visitor Subtree-Ear Cascade Step**:
At any non-Nash `IsEoptLocalMin E_opt σ` profile of a strictly positive-cost multicast game,
extracts a critical zero-load external ear `E_ear : z → w` minimizing external cost
`∑ e ∈ E_ear \ E_opt, cost e` across all `IsCriticalZeroLoadExtEar E_opt σ` ears, a closest
visitor `u ∈ Vis` minimizing `walkCost (((σ p).1).takeUntil z hp)` over `Vis`, an improving path
`p_u'` for `u` retaining `takeUntil z` and `E_ear`, an abandoned shared active segment
`P_ab : z → v_m` with `(Vis.card : ℝ) * walkEdgeCost E_ear < walkEdgeCost P_ab`, and `τ_sub`. -/
theorem isEoptLocalMin_closestVisitor_minExtEar_step
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile}
    (hmin : G.IsEoptLocalMin E_opt σ) (hnot_nash : ¬ G.IsPureNash σ) :
    ∃ (u : Player) (z w v_m : V) (hu : z ∈ (σ u).1.support)
      (E_ear : G.graph.Walk z w) (P_ab : G.graph.Walk z v_m)
      (p_u' : G.graph.Path (G.src u) (G.dst u)) (τ_sub : G.Profile),
      let Vis : Finset Player := univ.filter fun p : Player ↦ z ∈ (σ p).1.support
      let S_ext : Finset (Sym2 V) := E_ear.edges.toFinset.filter fun e ↦ e ∉ E_opt
      u ∈ Vis ∧
      1 ≤ Vis.card ∧
      G.IsCriticalZeroLoadExtEar E_opt σ S_ext ∧
      (∀ S' : Finset (Sym2 V), G.IsCriticalZeroLoadExtEar E_opt σ S' →
        (∑ e ∈ S_ext, G.cost e) ≤ ∑ e ∈ S', G.cost e) ∧
      (∀ (p : Player) (hp : z ∈ (σ p).1.support),
        G.walkCost (((σ u).1).takeUntil z hu) ≤ G.walkCost (((σ p).1).takeUntil z hp)) ∧
      E_ear.IsPath ∧
      (∀ e ∈ E_ear.edges, G.edgeLoad σ e = 0) ∧
      S_ext.Nonempty ∧
      (((σ u).1).takeUntil z hu).edges.toFinset ⊆ G.pathEdgeFinset p_u' ∧
      E_ear.edges.toFinset ⊆ G.pathEdgeFinset p_u' ∧
      (∀ e ∈ G.pathEdgeFinset p_u',
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_ear.edges.toFinset) ∧
      G.rosenthalPotential (Function.update σ u p_u') < G.rosenthalPotential σ ∧
      (∀ p ∈ Vis, P_ab.edges.toFinset ⊆ G.pathEdgeFinset (σ p)) ∧
      (Vis.card : ℝ) * G.walkEdgeCost E_ear < G.walkEdgeCost P_ab ∧
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_sub p),
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_ear.edges.toFinset) ∧
      G.rosenthalPotential τ_sub - G.rosenthalPotential σ <
        -((Vis.card : ℝ) - harmonicSum Vis.card) * G.walkEdgeCost E_ear := by
  have hex_cand : ∃ S₀ ∈ G.graph.edgeFinset.powerset.filter
      (fun S ↦ G.IsCriticalZeroLoadExtEar E_opt σ S), True := by
    obtain ⟨u₁, z₁, w₁, hu₁, hw₁, E₁, P₁, hEp₁, hEz₁, ⟨e₁, he₁, hno₁⟩,
      hEi₁, hPa₁, hEs₁, _, hpc₁, _⟩ :=
      G.exists_activeSuffix_single_zeroLoad_ear_of_isEoptLocalMin_not_nash hmulticast hmin hnot_nash
    let S₀ := E₁.edges.toFinset.filter fun e ↦ e ∉ E_opt
    have hS₀_sub : S₀ ⊆ G.graph.edgeFinset := fun e he ↦
      G.graph.mem_edgeFinset.mpr (E₁.edges_subset_edgeSet (List.mem_toFinset.mp (mem_filter.mp he).1))
    refine ⟨S₀, mem_filter.mpr ⟨mem_powerset.mpr hS₀_sub,
      ⟨⟨e₁, mem_filter.mpr ⟨List.mem_toFinset.mpr he₁, hno₁⟩⟩, hS₀_sub,
        fun e he ↦ ⟨hEz₁ e (List.mem_toFinset.mp (mem_filter.mp he).1), (mem_filter.mp he).2⟩,
        u₁, z₁, w₁, hu₁, hw₁, E₁, P₁, hEp₁, hEz₁, rfl, hEi₁, hPa₁, hEs₁, hpc₁⟩⟩, trivial⟩
  rcases hex_cand with ⟨S_init, hS_init, _⟩
  obtain ⟨S_min, hS_min_mem, hS_min_le⟩ :=
    (G.graph.edgeFinset.powerset.filter
      (fun S ↦ G.IsCriticalZeroLoadExtEar E_opt σ S)).exists_min_image
      (fun S ↦ ∑ e ∈ S, G.cost e) ⟨S_init, hS_init⟩
  have hS_crit : G.IsCriticalZeroLoadExtEar E_opt σ S_min := (mem_filter.mp hS_min_mem).2
  rcases hS_crit with ⟨hS_ne, _, _, u₀, z, w, hu₀, hw_act, E_ear, P₃,
    hEar_path, hEar_zero, hS_eq, hEar_int, hP₃_act, hEar_sub_pu₀, hpc_u₀_lt⟩
  have hex_not_opt : ∃ e ∈ E_ear.edges, e ∉ E_opt := by
    obtain ⟨e₀, he₀⟩ := hS_ne; rw [← hS_eq] at he₀
    exact ⟨e₀, List.mem_toFinset.mp (mem_filter.mp he₀).1, (mem_filter.mp he₀).2⟩
  obtain ⟨hEP_byp, hEP_clean_path, hEar_not_P₃, htake_inter_EP⟩ :=
    G.arborescence_ear_clean_suffix_and_inter hpos hmulticast hmin hu₀ hw_act
      hEar_path hEar_zero hex_not_opt hEar_int hP₃_act hEar_sub_pu₀
  have hpu₀_walk_eq :
      ((((σ u₀).1.takeUntil z hu₀).append (E_ear.append P₃)).toPath).1 =
        ((σ u₀).1.takeUntil z hu₀).append (E_ear.append P₃.bypass) := by
    change (((σ u₀).1.takeUntil z hu₀).append (E_ear.append P₃)).bypass = _
    rw [bypass_append_eq_of_disjoint_support_aet _ ((σ u₀).2.takeUntil hu₀) (E_ear.append P₃)
      (by rw [hEP_byp]; exact htake_inter_EP u₀ hu₀), hEP_byp]
  obtain ⟨v_m, P_ab, τ_sub, hab_sub, hab_lt, hτ_supp, hpot_sub⟩ :=
    G.arborescence_ear_cascade_and_abandoned hpos hmulticast hmin hu₀ hEar_zero hP₃_act
      hEar_not_P₃ hpu₀_walk_eq hpc_u₀_lt
  let Vis : Finset Player := univ.filter fun p : Player ↦ z ∈ (σ p).1.support
  have hu₀_Vis : u₀ ∈ Vis := mem_filter.mpr ⟨mem_univ u₀, hu₀⟩
  have hVis_pos : 1 ≤ Vis.card := card_pos.mpr ⟨u₀, hu₀_Vis⟩
  obtain ⟨u, hu_Vis, hu_min⟩ := Vis.exists_min_image
    (fun p ↦ if hp : z ∈ (σ p).1.support then G.walkCost (((σ p).1).takeUntil z hp) else 0)
    ⟨u₀, hu₀_Vis⟩
  have hu : z ∈ (σ u).1.support := (mem_filter.mp hu_Vis).2
  have hu_closest : ∀ (p : Player) (hp : z ∈ (σ p).1.support),
      G.walkCost (((σ u).1).takeUntil z hu) ≤ G.walkCost (((σ p).1).takeUntil z hp) := by
    intro p hp
    have h1 := hu_min p (mem_filter.mpr ⟨mem_univ p, hp⟩)
    rwa [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hp)] at h1
  let hdst_u₀_u : G.dst u₀ = G.dst u := (hmulticast u₀).trans (hmulticast u).symm
  let p_u' : G.graph.Path (G.src u) (G.dst u) :=
    ((((σ u).1).takeUntil z hu).append (G.castDstWalk hdst_u₀_u (E_ear.append P₃.bypass))).toPath
  have hpu_walk_eq :
      p_u'.1 = (((σ u).1).takeUntil z hu).append
        (G.castDstWalk hdst_u₀_u (E_ear.append P₃.bypass)) :=
    bypass_eq_self_of_isPath_aet _ (isPath_append_of_inter_eq_aet ((σ u).2.takeUntil hu)
      (G.castDstWalk_isPath_aet hdst_u₀_u hEP_clean_path)
      (fun v hv₁ hv₂ ↦ htake_inter_EP u hu v hv₁ (by rwa [G.castDstWalk_support_aet] at hv₂)))
  have hdu_u_u₀ := G.isEoptLocalMin_posCost_dropUntil_eq hpos hmulticast hmin hu₀ hu
  have halt_eq :
      (((σ u₀).1.takeUntil z hu₀).append
        (G.castDstWalk hdst_u₀_u.symm (((σ u).1).dropUntil z hu))).toPath = σ u₀ := by
    ext1; change (((σ u₀).1.takeUntil z hu₀).append _).bypass = (σ u₀).1
    rw [← hdu_u_u₀, Walk.take_spec (σ u₀).1 hu₀]; exact bypass_eq_self_of_isPath_aet _ (σ u₀).2
  have hpc_u_lt : G.playerCost (Function.update σ u p_u') u < G.playerCost σ u :=
    G.improving_deviation_transfer_at_shared_vertex σ hdst_u₀_u
      ((σ u₀).1.takeUntil z hu₀) (E_ear.append P₃.bypass)
      ((((σ u₀).1.takeUntil z hu₀).append (E_ear.append P₃)).toPath) hpu₀_walk_eq
      (((σ u).1).takeUntil z hu) (((σ u).1).dropUntil z hu) (Walk.take_spec (σ u).1 hu).symm
      (by rw [halt_eq, Function.update_eq_self]; exact hpc_u₀_lt)
  have hpot_u_lt : G.rosenthalPotential (Function.update σ u p_u') < G.rosenthalPotential σ := by
    have hex := G.rosenthalPotential_update_sub σ u p_u'; linarith
  have hP₃_clean_act : ∀ e ∈ P₃.bypass.edges, ∃ q : Player, e ∈ G.pathEdgeFinset (σ q) :=
    fun e he ↦ hP₃_act e (Walk.edges_bypass_subset_edges P₃ he)
  refine ⟨u, z, w, v_m, hu, E_ear, P_ab, p_u', τ_sub, hu_Vis, hVis_pos,
    by rw [hS_eq]; exact (mem_filter.mp hS_min_mem).2,
    fun S' hS' ↦ by
      rw [hS_eq]; exact hS_min_le S' (mem_filter.mpr ⟨mem_powerset.mpr hS'.2.1, hS'⟩),
    hu_closest, hEar_path, hEar_zero, by rwa [hS_eq], ?_, ?_, ?_, hpot_u_lt, hab_sub, hab_lt,
    hτ_supp, hpot_sub⟩
  · intro e he
    rw [G.mem_pathEdgeFinset, hpu_walk_eq, Walk.edges_append, List.mem_append]
    exact Or.inl (List.mem_toFinset.mp he)
  · intro e he
    rw [G.mem_pathEdgeFinset, hpu_walk_eq, Walk.edges_append, List.mem_append]
    refine Or.inr ?_; rw [G.castDstWalk_edges, Walk.edges_append, List.mem_append]
    exact Or.inl (List.mem_toFinset.mp he)
  · intro e he
    rw [G.mem_pathEdgeFinset, hpu_walk_eq, Walk.edges_append, List.mem_append] at he
    rcases he with hA | hS
    · refine Or.inl ⟨u, ?_⟩
      rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ u).1 hu, Walk.edges_append, List.mem_append]
      exact Or.inl hA
    · rw [G.castDstWalk_edges, Walk.edges_append, List.mem_append] at hS
      exact hS.elim (fun hE ↦ Or.inr (List.mem_toFinset.mpr hE)) (fun hP ↦ Or.inl (hP₃_clean_act e hP))

end ClosestVisitorEarTransfer

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
