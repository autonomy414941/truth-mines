import TruthMines.UndirectedShapleyPoSAsymptotics.EulerTourCharging
import TruthMines.UndirectedShapleyPoSAsymptotics.SteinerContraction

/-!
# Heavy-Cut Activation Isolation and Multi-Player Follower Cascade Potential Drop

Resolves the two structural mechanisms governing non-uniform optimal Steiner trees `T★` and
branching Steiner vertices in the intermediate aspect-ratio window `(1/2) δ(v) < c(E_v) ≤ 64 δ(v)`:

1. **Heavy-Cut Budget Isolation (`isEoptLocalMin_active_prefix_deviation_transfer`,
   `isEoptLocalMin_active_prefix_activation_budget_transfer`)**:
   Suppose at an `E_opt`-locally minimal state `σ_t` (`IsEoptLocalMin E_opt σ_t`), a player `f`
   sitting behind a heavy `T★` cut edge deviates along `p' = P_f1.append P_f2` where the prefix
   `P_f1 : src f → z₀` uses only already-active or `E_opt` edges (`supp(σ_t) ∪ E_opt`) to reach a
   vertex `z₀` currently visited by player `q` (`dst f = dst q`). Because replacing `P_f2` by `q`'s
   current suffix `P_z0` produces an `E_opt`-confined comparison path for `f`, `IsEoptLocalMin`
   forces `P_f2` to beat `P_z0` for `f`, transferring the improving deviation and the entire
   solo-activation budget of `P_f2`'s zero-load edges from `C_f(σ_t)` to `C_q(σ_t)`! Thus heavy
   `T★`-cut payments cannot catalyze high-load external ears via already-active bridges.
2. **Minimum-Steiner-Cut Bridge Lower Bound & Budget Cancellation
   (`optSocialCost_cut_bridge_lower_bound`, `cut_crossing_activation_budget_cancel`)**:
   Conversely, if `f` crosses a cut edge `a_cut ∈ supp(σ₀)` of an optimal profile `σ₀`
   (`socialCost σ₀ = optSocialCost`) via an *inactive* (`load = 0`) bridge `W_bridge : u → v` toward
   the sink-side vertex set `U_out`, optimality of `σ₀` forces
   `c(a_cut) - dist_G(v, U_out) ≤ walkEdgeCost W_bridge`. Consequently, `c(a_cut)` cancels from
   `f`'s solo-activation budget: any disjoint zero-load ear `E_ear` activated alongside `W_bridge`
   satisfies `∑_{e ∈ E_ear} c(e) < dist_G(v, U_out) + (C_f(σ_t) - c(a_cut))`.
3. **Follower-Cascade Zero-Load Potential Drop (`follower_cascade_two_player_potential_drop`)**:
   Whenever two distinct players `a ≠ b` share a suffix `P_u` at an active vertex `u` and `a`
   activates a zero-load ear subset `E_zero ⊆ P_new` in an improving suffix switch, the two-step
   follower cascade `σ → σ' → σ''` strictly decreases `rosenthalPotential` at both steps and drops
   total potential by strictly more than `(1 / 2) · ∑_{e ∈ E_zero} c(e)`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph
open scoped Classical

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-! ## 1. Heavy-Cut Budget Isolation Across Active Bridges -/

omit [Fintype V] in
private lemma disjoint_toFinset_of_nodup_cb :
    ∀ (L₁ L₂ : List (Sym2 V)), (L₁ ++ L₂).Nodup → Disjoint L₁.toFinset L₂.toFinset
  | [], _, _ => by simp
  | e :: rest, L₂, hnodup => by
      rcases List.nodup_cons.mp hnodup with ⟨hnot, hrest⟩
      simp only [List.append_eq, List.mem_append] at hnot
      push Not at hnot
      rw [List.toFinset_cons, disjoint_insert_left]
      exact ⟨List.mem_toFinset.not.mpr hnot.2, disjoint_toFinset_of_nodup_cb rest L₂ hrest⟩

omit [Fintype V] in
private lemma sum_inter_add_diff_cb (A B : Finset (Sym2 V)) (f : Sym2 V → ℝ) :
    (∑ e ∈ A ∩ B, f e) + (∑ e ∈ A \ B, f e) = ∑ e ∈ A, f e := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    disjoint_sdiff_self_right.mono_left inter_subset_right
  have hunion : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  rw [← sum_union hdisj, hunion]

omit [Fintype V] in
private lemma sum_union_le_cb (A B : Finset (Sym2 V)) (f : Sym2 V → ℝ)
    (hf : ∀ e, 0 ≤ f e) :
    (∑ e ∈ A ∪ B, f e) ≤ (∑ e ∈ A, f e) + ∑ e ∈ B, f e := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hunion : A ∪ (B \ A) = A ∪ B := union_sdiff_self_eq_union
  rw [← hunion, sum_union hdisj]
  have hle : (∑ e ∈ B \ A, f e) ≤ ∑ e ∈ B, f e :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ hf e)
  linarith

lemma castDstWalk_support {x y z : V} (hyz : y = z) (w : G.graph.Walk x y) :
    (G.castDstWalk hyz w).support = w.support := by
  subst hyz
  rfl

/-- **Active-Prefix Improving Deviation Transfer at `IsEoptLocalMin`**:
If `σ_t` is `E_opt`-locally minimal and player `f`'s improving path `p' = P_f1.append P_f2` reaches
a vertex `z₀` on player `q`'s current path `(σ_t q).1 = P_q1.append P_z0` (`G.dst f = G.dst q`) via
an active/`E_opt`-confined prefix `P_f1`, then `(P_q1.append P_f2).toPath` is a strictly improving
unilateral deviation for player `q` at `σ_t`. -/
theorem isEoptLocalMin_active_prefix_deviation_transfer
    {E_opt : Set (Sym2 V)} {σ_t : G.Profile}
    (hmin : G.IsEoptLocalMin E_opt σ_t)
    {f q : Player} {z₀ : V} (hdst : G.dst f = G.dst q)
    (P_f1 : G.graph.Walk (G.src f) z₀)
    (P_f2 : G.graph.Walk z₀ (G.dst f))
    (p' : G.graph.Path (G.src f) (G.dst f))
    (hp' : p'.1 = P_f1.append P_f2)
    (hact_f1 : ∀ e ∈ P_f1.edges,
      (∃ r : Player, e ∈ G.pathEdgeFinset (σ_t r)) ∨ e ∈ E_opt)
    (P_q1 : G.graph.Walk (G.src q) z₀)
    (P_z0 : G.graph.Walk z₀ (G.dst q))
    (hσq : (σ_t q).1 = P_q1.append P_z0)
    (himp_f : G.playerCost (Function.update σ_t f p') f < G.playerCost σ_t f) :
    G.playerCost (Function.update σ_t q (P_q1.append (G.castDstWalk hdst P_f2)).toPath) q <
      G.playerCost σ_t q := by
  let p_alt := (P_f1.append (G.castDstWalk hdst.symm P_z0)).toPath
  have hconf : G.EoptConfined E_opt σ_t (Function.update σ_t f p_alt) := by
    intro p e hep
    by_cases hpf : p = f
    · subst hpf
      rw [Function.update_self] at hep
      have hsub := Walk.edges_toPath_subset_edges (P_f1.append (G.castDstWalk hdst.symm P_z0))
        ((G.mem_pathEdgeFinset _ e).mp hep)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hf1 | hz0
      · exact hact_f1 e hf1
      · refine Or.inl ⟨q, ?_⟩
        rw [G.mem_pathEdgeFinset, hσq, Walk.edges_append, List.mem_append]
        exact Or.inr hz0
    · rw [Function.update_of_ne hpf] at hep
      exact Or.inl ⟨p, hep⟩
  have hpot_le : G.rosenthalPotential σ_t ≤ G.rosenthalPotential (Function.update σ_t f p_alt) :=
    hmin _ hconf
  have hdiff_alt := G.rosenthalPotential_update_sub σ_t f p_alt
  have hcost_le_alt : G.playerCost σ_t f ≤ G.playerCost (Function.update σ_t f p_alt) f := by
    change G.rosenthalPotential (Function.update σ_t f p_alt) - G.rosenthalPotential σ_t =
      G.playerCost (Function.update σ_t f p_alt) f - G.playerCost σ_t f at hdiff_alt
    linarith
  exact G.improving_deviation_transfer_at_shared_vertex
    σ_t hdst P_f1 P_f2 p' hp' P_q1 P_z0 hσq (himp_f.trans_le hcost_le_alt)

/-- **Heavy-Cut Solo-Activation Budget Transfer Theorem**:
Under the hypotheses of `isEoptLocalMin_active_prefix_deviation_transfer`, if `z₀` is the unique
shared vertex between `P_q1` and `P_f2` (as holds automatically when `z₀` is the last vertex of
`σ_t q` visited by `p'`), then `P_q1.append P_f2` is already a simple path and the total cost of
*all* zero-load (`edgeLoad σ_t = 0`) edges on `P_f2` is strictly bounded by `G.playerCost σ_t q`
(isolating `P_f2`'s activation budget from `G.playerCost σ_t f`). -/
theorem isEoptLocalMin_active_prefix_activation_budget_transfer
    {E_opt : Set (Sym2 V)} {σ_t : G.Profile}
    (hmin : G.IsEoptLocalMin E_opt σ_t)
    {f q : Player} {z₀ : V} (hdst : G.dst f = G.dst q)
    (P_f1 : G.graph.Walk (G.src f) z₀)
    (P_f2 : G.graph.Walk z₀ (G.dst f))
    (p' : G.graph.Path (G.src f) (G.dst f))
    (hp' : p'.1 = P_f1.append P_f2)
    (hact_f1 : ∀ e ∈ P_f1.edges,
      (∃ r : Player, e ∈ G.pathEdgeFinset (σ_t r)) ∨ e ∈ E_opt)
    (P_q1 : G.graph.Walk (G.src q) z₀)
    (P_z0 : G.graph.Walk z₀ (G.dst q))
    (hσq : (σ_t q).1 = P_q1.append P_z0)
    (hmeet : ∀ x ∈ P_q1.support, x ∈ P_f2.support → x = z₀)
    (himp_f : G.playerCost (Function.update σ_t f p') f < G.playerCost σ_t f) :
    (∑ e ∈ P_f2.edges.toFinset.filter (fun e ↦ G.edgeLoad σ_t e = 0), G.cost e) <
      G.playerCost σ_t q := by
  -- 1. Build the explicit simple path `p_q_simple = ⟨P_q1.append (castDstWalk hdst P_f2), hisPath⟩`.
  have hnodup_q : (P_q1.support ++ P_z0.support.tail).Nodup := by
    have h1 := (σ_t q).2.support_nodup
    rwa [hσq, Walk.support_append] at h1
  have hnodup_q1 : P_q1.support.Nodup := (List.nodup_append.mp hnodup_q).1
  have hnodup_f : (P_f1.support ++ P_f2.support.tail).Nodup := by
    have h1 := p'.2.support_nodup
    rwa [hp', Walk.support_append] at h1
  have hnodup_f2_tail : P_f2.support.tail.Nodup := (List.nodup_append.mp hnodup_f).2.1
  have hz0_mem_f1 : z₀ ∈ P_f1.support := Walk.end_mem_support P_f1
  have hz0_not_tail : z₀ ∉ P_f2.support.tail :=
    fun hmem ↦ (List.nodup_append.mp hnodup_f).2.2 z₀ hz0_mem_f1 z₀ hmem rfl
  let W_f2 := G.castDstWalk hdst P_f2
  have hW_supp : W_f2.support = P_f2.support := G.castDstWalk_support hdst P_f2
  have hisPath : (P_q1.append W_f2).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, hW_supp]
    refine List.nodup_append.mpr ⟨hnodup_q1, hnodup_f2_tail, ?_⟩
    intro x hxq y hy_tail hxy
    subst hxy
    have hxf2 : x ∈ P_f2.support := List.mem_of_mem_tail hy_tail
    have hxz0 : x = z₀ := hmeet x hxq hxf2
    subst hxz0
    exact hz0_not_tail hy_tail
  let p_q_simple : G.graph.Path (G.src q) (G.dst q) := ⟨P_q1.append W_f2, hisPath⟩
  -- 2. Check `p_q_simple` is strictly improving for `q` (by the same marginal-price transfer!).
  let p_alt := (P_f1.append (G.castDstWalk hdst.symm P_z0)).toPath
  have hconf : G.EoptConfined E_opt σ_t (Function.update σ_t f p_alt) := by
    intro p e hep
    by_cases hpf : p = f
    · subst hpf
      rw [Function.update_self] at hep
      have hsub := Walk.edges_toPath_subset_edges (P_f1.append (G.castDstWalk hdst.symm P_z0))
        ((G.mem_pathEdgeFinset _ e).mp hep)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hf1 | hz0
      · exact hact_f1 e hf1
      · refine Or.inl ⟨q, ?_⟩
        rw [G.mem_pathEdgeFinset, hσq, Walk.edges_append, List.mem_append]
        exact Or.inr hz0
    · rw [Function.update_of_ne hpf] at hep
      exact Or.inl ⟨p, hep⟩
  have hpot_le : G.rosenthalPotential σ_t ≤ G.rosenthalPotential (Function.update σ_t f p_alt) :=
    hmin _ hconf
  have hdiff_alt := G.rosenthalPotential_update_sub σ_t f p_alt
  have hstrict_f :
      G.playerCost (Function.update σ_t f p') f <
        G.playerCost (Function.update σ_t f p_alt) f := by
    change G.rosenthalPotential (Function.update σ_t f p_alt) - G.rosenthalPotential σ_t =
      G.playerCost (Function.update σ_t f p_alt) f - G.playerCost σ_t f at hdiff_alt
    linarith
  -- Compare `p_q_simple` directly against `(P_q1.append W_f2).toPath`:
  -- Wait: `(P_q1.append W_f2).toPath` has edges `⊆ (P_q1.append W_f2).edges`, whereas `p_q_simple`
  -- has exact edges `P_q1.edges ∪ P_f2.edges`. Let's repeat the 10-line marginalPrice transfer directly on `p_q_simple`!
  let E_f1 := P_f1.edges.toFinset
  let E_f2 := P_f2.edges.toFinset
  let E_q1 := P_q1.edges.toFinset
  let E_z0 := P_z0.edges.toFinset
  have hdisj_f : Disjoint E_f1 E_f2 := by
    have heq : p'.1.edges = P_f1.edges ++ P_f2.edges := by rw [hp', Walk.edges_append]
    exact disjoint_toFinset_of_nodup_cb P_f1.edges P_f2.edges (heq ▸ p'.2.isTrail.edges_nodup)
  have hdisj_q : Disjoint E_q1 E_z0 := by
    have heq : (σ_t q).1.edges = P_q1.edges ++ P_z0.edges := by rw [hσq, Walk.edges_append]
    exact disjoint_toFinset_of_nodup_cb P_q1.edges P_z0.edges (heq ▸ (σ_t q).2.isTrail.edges_nodup)
  have hpf_eq : G.pathEdgeFinset p' = E_f1 ∪ E_f2 := by
    unfold ShapleyNetworkGame.pathEdgeFinset
    rw [hp', Walk.edges_append, List.toFinset_append]
  have hσq_eq : G.pathEdgeFinset (σ_t q) = E_q1 ∪ E_z0 := by
    unfold ShapleyNetworkGame.pathEdgeFinset
    rw [hσq, Walk.edges_append, List.toFinset_append]
  have hp'_cost :
      G.playerCost (Function.update σ_t f p') f =
        (∑ e ∈ E_f1, G.marginalPrice σ_t f e) + ∑ e ∈ E_f2, G.marginalPrice σ_t f e := by
    rw [G.playerCost_update_eq_sum_marginalPrice, hpf_eq, sum_union hdisj_f]
  have halt_sub : G.pathEdgeFinset p_alt ⊆ E_f1 ∪ E_z0 := by
    intro e he
    have h1 := Walk.edges_toPath_subset_edges (P_f1.append (G.castDstWalk hdst.symm P_z0))
      ((G.mem_pathEdgeFinset _ e).mp he)
    rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at h1
    rcases h1 with h1 | h2
    · exact mem_union_left _ (List.mem_toFinset.mpr h1)
    · exact mem_union_right _ (List.mem_toFinset.mpr h2)
  have halt_le :
      G.playerCost (Function.update σ_t f p_alt) f ≤
        (∑ e ∈ E_f1, G.marginalPrice σ_t f e) + ∑ e ∈ E_z0, G.marginalPrice σ_t f e := by
    rw [G.playerCost_update_eq_sum_marginalPrice]
    exact (sum_le_sum_of_subset_of_nonneg halt_sub
      (fun e _ _ ↦ G.marginalPrice_nonneg σ_t f e)).trans
      (sum_union_le_cb E_f1 E_z0 _ (fun e ↦ G.marginalPrice_nonneg σ_t f e))
  have hdiff_f_lt :
      (∑ e ∈ E_f2 \ E_z0, G.marginalPrice σ_t f e) <
        ∑ e ∈ E_z0 \ E_f2, G.marginalPrice σ_t f e := by
    have h1 := sum_inter_add_diff_cb E_f2 E_z0 (G.marginalPrice σ_t f)
    have h2 := sum_inter_add_diff_cb E_z0 E_f2 (G.marginalPrice σ_t f)
    rw [inter_comm E_z0 E_f2] at h2
    linarith
  have hpq_sub : G.pathEdgeFinset p_q_simple ⊆
      (E_q1 ∪ (E_f2 ∩ E_z0)) ∪ ((E_f2 \ E_z0) \ E_q1) := by
    intro e he
    change e ∈ (P_q1.append W_f2).edges.toFinset at he
    rw [Walk.edges_append, List.toFinset_append] at he
    have hW_edges : W_f2.edges.toFinset = E_f2 := by
      dsimp only [W_f2, E_f2]
      rw [G.castDstWalk_edges]
    rw [hW_edges] at he
    rcases mem_union.mp he with hq1 | hf2
    · exact mem_union_left _ (mem_union_left _ hq1)
    · by_cases hq1 : e ∈ E_q1
      · exact mem_union_left _ (mem_union_left _ hq1)
      · by_cases hz0 : e ∈ E_z0
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hf2, hz0⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hf2, hz0⟩, hq1⟩)
  have hpq_le :
      G.playerCost (Function.update σ_t q p_q_simple) q ≤
        (∑ e ∈ E_q1, G.marginalPrice σ_t q e) +
          (∑ e ∈ E_f2 ∩ E_z0, G.marginalPrice σ_t q e) +
          ∑ e ∈ (E_f2 \ E_z0) \ E_q1, G.marginalPrice σ_t q e := by
    rw [G.playerCost_update_eq_sum_marginalPrice]
    calc (∑ e ∈ G.pathEdgeFinset p_q_simple, G.marginalPrice σ_t q e)
        ≤ ∑ e ∈ (E_q1 ∪ (E_f2 ∩ E_z0)) ∪ ((E_f2 \ E_z0) \ E_q1), G.marginalPrice σ_t q e :=
          sum_le_sum_of_subset_of_nonneg hpq_sub (fun e _ _ ↦ G.marginalPrice_nonneg σ_t q e)
      _ ≤ (∑ e ∈ E_q1 ∪ (E_f2 ∩ E_z0), G.marginalPrice σ_t q e) +
            ∑ e ∈ (E_f2 \ E_z0) \ E_q1, G.marginalPrice σ_t q e :=
          sum_union_le_cb _ _ _ (fun e ↦ G.marginalPrice_nonneg σ_t q e)
      _ ≤ (∑ e ∈ E_q1, G.marginalPrice σ_t q e) +
            (∑ e ∈ E_f2 ∩ E_z0, G.marginalPrice σ_t q e) +
            ∑ e ∈ (E_f2 \ E_z0) \ E_q1, G.marginalPrice σ_t q e := by
          have hu2 := sum_union_le_cb E_q1 (E_f2 ∩ E_z0) _ (fun e ↦ G.marginalPrice_nonneg σ_t q e)
          linarith
  have hq_old :
      G.playerCost σ_t q =
        (∑ e ∈ E_q1, G.marginalPrice σ_t q e) +
          (∑ e ∈ E_f2 ∩ E_z0, G.marginalPrice σ_t q e) +
          ∑ e ∈ E_z0 \ E_f2, G.marginalPrice σ_t q e := by
    rw [G.playerCost_eq_sum_marginalPrice, hσq_eq, sum_union hdisj_q,
      ← sum_inter_add_diff_cb E_z0 E_f2, inter_comm E_z0 E_f2, add_assoc]
  have hadd_le :
      (∑ e ∈ (E_f2 \ E_z0) \ E_q1, G.marginalPrice σ_t q e) ≤
        ∑ e ∈ E_f2 \ E_z0, G.marginalPrice σ_t f e := by
    calc (∑ e ∈ (E_f2 \ E_z0) \ E_q1, G.marginalPrice σ_t q e)
        ≤ ∑ e ∈ (E_f2 \ E_z0) \ E_q1, G.marginalPrice σ_t f e := by
          apply sum_le_sum
          intro e he
          have hnot_q : e ∉ G.pathEdgeFinset (σ_t q) := by
            rw [hσq_eq, mem_union]
            push Not
            exact ⟨(mem_sdiff.mp he).2, (mem_sdiff.mp (mem_sdiff.mp he).1).2⟩
          exact G.marginalPrice_ge_of_notMem f hnot_q
      _ ≤ ∑ e ∈ E_f2 \ E_z0, G.marginalPrice σ_t f e :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ G.marginalPrice_nonneg σ_t f e)
  have hdrop_ge :
      (∑ e ∈ E_z0 \ E_f2, G.marginalPrice σ_t f e) ≤
        ∑ e ∈ E_z0 \ E_f2, G.marginalPrice σ_t q e := by
    apply sum_le_sum
    intro e he
    have hmem_q : e ∈ G.pathEdgeFinset (σ_t q) := by
      rw [hσq_eq]
      exact mem_union_right _ (mem_sdiff.mp he).1
    exact G.marginalPrice_le_of_mem f hmem_q
  have himp_q_simple : G.playerCost (Function.update σ_t q p_q_simple) q < G.playerCost σ_t q := by
    linarith
  have hpot_q_lt :
      G.rosenthalPotential (Function.update σ_t q p_q_simple) < G.rosenthalPotential σ_t := by
    have hd := G.rosenthalPotential_update_sub σ_t q p_q_simple
    change G.rosenthalPotential (Function.update σ_t q p_q_simple) - G.rosenthalPotential σ_t =
      G.playerCost (Function.update σ_t q p_q_simple) q - G.playerCost σ_t q at hd
    linarith
  have hbar_q := G.singleMove_activation_barrier σ_t q p_q_simple hpot_q_lt
  have hsub_zero :
      E_f2.filter (fun e ↦ G.edgeLoad σ_t e = 0) ⊆
        (G.pathEdgeFinset p_q_simple).filter (fun e ↦ G.edgeLoad σ_t e = 0) := by
    intro e he
    rcases mem_filter.mp he with ⟨he_f2, hzero⟩
    refine mem_filter.mpr ⟨?_, hzero⟩
    change e ∈ (P_q1.append W_f2).edges.toFinset
    rw [Walk.edges_append, List.toFinset_append]
    apply mem_union_right
    dsimp only [W_f2]
    rw [G.castDstWalk_edges]
    exact he_f2
  exact (sum_le_sum_of_subset_of_nonneg hsub_zero (fun e _ _ ↦ G.cost_nonneg e)).trans_lt hbar_q

/-! ## 2. Minimum-Steiner-Cut Bridge Lower Bound and Heavy-Edge Budget Cancellation -/

/-- **Minimum-Steiner-Cut Bridge Lower Bound**:
If `σ₀` achieves `G.optSocialCost` and `a_cut` is an active edge of `σ₀` such that replacing `a_cut`
by `W_bridge : u → v` and `W_proj : v → z` admits a valid routing profile `σ_bypass` supported in
`(supp(σ₀) \ {a_cut}) ∪ W_bridge ∪ W_proj`, then
`G.cost a_cut ≤ G.walkEdgeCost W_bridge + G.walkEdgeCost W_proj`. -/
theorem optSocialCost_cut_bridge_lower_bound
    (σ₀ : G.Profile) (hopt : G.socialCost σ₀ = G.optSocialCost)
    {a_cut : Sym2 V} (ha_edge : a_cut ∈ G.graph.edgeFinset)
    (ha_pos : 0 < G.edgeLoad σ₀ a_cut)
    {u v z : V}
    (W_bridge : G.graph.Walk u v)
    (W_proj : G.graph.Walk v z)
    (σ_bypass : G.Profile)
    (hbypass : ∀ (p : Player), ∀ e ∈ G.pathEdgeFinset (σ_bypass p),
      (e ≠ a_cut ∧ ∃ q : Player, e ∈ G.pathEdgeFinset (σ₀ q)) ∨
      e ∈ W_bridge.edges.toFinset ∨
      e ∈ W_proj.edges.toFinset) :
    G.cost a_cut ≤ G.walkEdgeCost W_bridge + G.walkEdgeCost W_proj := by
  let S₀_rest := (G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ₀ e)).erase a_cut
  have ha_mem_S₀ : a_cut ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ₀ e) :=
    mem_filter.mpr ⟨ha_edge, ha_pos⟩
  have hS₀_split : G.socialCost σ₀ = G.cost a_cut + ∑ e ∈ S₀_rest, G.cost e := by
    unfold ShapleyNetworkGame.socialCost
    rw [← add_sum_erase _ _ ha_mem_S₀]
  have hbyp_sub :
      G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_bypass e) ⊆
        (S₀_rest ∪ W_bridge.edges.toFinset) ∪ W_proj.edges.toFinset := by
    intro e he
    rcases mem_filter.mp he with ⟨hedge, hpos⟩
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hep : e ∈ G.pathEdgeFinset (σ_bypass p) := (mem_filter.mp hp).2
    rcases hbypass p e hep with ⟨hne, q, hq⟩ | hwb | hwp
    · refine mem_union_left _ (mem_union_left _ ?_)
      exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hedge, G.edgeLoad_pos_of_mem hq⟩⟩
    · exact mem_union_left _ (mem_union_right _ hwb)
    · exact mem_union_right _ hwp
  have hbyp_le :
      G.socialCost σ_bypass ≤
        (∑ e ∈ S₀_rest, G.cost e) + G.walkEdgeCost W_bridge + G.walkEdgeCost W_proj := by
    unfold ShapleyNetworkGame.socialCost ShapleyNetworkGame.walkEdgeCost
    calc (∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_bypass e), G.cost e)
        ≤ ∑ e ∈ (S₀_rest ∪ W_bridge.edges.toFinset) ∪ W_proj.edges.toFinset, G.cost e :=
          sum_le_sum_of_subset_of_nonneg hbyp_sub (fun e _ _ ↦ G.cost_nonneg e)
      _ ≤ (∑ e ∈ S₀_rest ∪ W_bridge.edges.toFinset, G.cost e) +
            ∑ e ∈ W_proj.edges.toFinset, G.cost e :=
          sum_union_le_cb _ _ _ (fun e ↦ G.cost_nonneg e)
      _ ≤ (∑ e ∈ S₀_rest, G.cost e) +
            (∑ e ∈ W_bridge.edges.toFinset, G.cost e) +
            ∑ e ∈ W_proj.edges.toFinset, G.cost e := by
          have hu2 := sum_union_le_cb S₀_rest W_bridge.edges.toFinset _ (fun e ↦ G.cost_nonneg e)
          linarith
  have hopt_le_byp : G.optSocialCost ≤ G.socialCost σ_bypass :=
    G.optSocialCost_le σ_bypass
  linarith

/-- **Heavy-Cut Solo-Activation Budget Cancellation Corollary**:
If `c(a_cut) ≤ walkEdgeCost W_bridge + δ_out` (from `optSocialCost_cut_bridge_lower_bound`) and
player `f`'s potential-decreasing deviation `p'` at `σ_t` activates both the zero-load bridge
`W_bridge` and a disjoint zero-load ear `E_ear`, then `c(a_cut)` cancels from `C_f(σ_t)`:
`∑_{e ∈ E_ear} c(e) < δ_out + (C_f(σ_t) - c(a_cut))`. -/
theorem cut_crossing_activation_budget_cancel
    (σ_t : G.Profile) (f : Player)
    (p' : G.graph.Path (G.src f) (G.dst f))
    (hlt : G.rosenthalPotential (Function.update σ_t f p') < G.rosenthalPotential σ_t)
    {u v : V} (W_bridge : G.graph.Walk u v)
    (E_ear : Finset (Sym2 V))
    (hdisj : Disjoint W_bridge.edges.toFinset E_ear)
    (hbridge_zero :
      W_bridge.edges.toFinset ⊆
        (G.pathEdgeFinset p').filter (fun e ↦ G.edgeLoad σ_t e = 0))
    (hear_zero :
      E_ear ⊆ (G.pathEdgeFinset p').filter (fun e ↦ G.edgeLoad σ_t e = 0))
    {c_cut δ_out : ℝ}
    (hcut : c_cut ≤ G.walkEdgeCost W_bridge + δ_out) :
    (∑ e ∈ E_ear, G.cost e) < δ_out + (G.playerCost σ_t f - c_cut) := by
  have hbar := G.singleMove_activation_barrier σ_t f p' hlt
  have hunion_sub :
      W_bridge.edges.toFinset ∪ E_ear ⊆
        (G.pathEdgeFinset p').filter (fun e ↦ G.edgeLoad σ_t e = 0) :=
    union_subset hbridge_zero hear_zero
  have hsum_le :
      G.walkEdgeCost W_bridge + (∑ e ∈ E_ear, G.cost e) ≤
        ∑ e ∈ (G.pathEdgeFinset p').filter (fun e ↦ G.edgeLoad σ_t e = 0), G.cost e := by
    unfold ShapleyNetworkGame.walkEdgeCost
    rw [← sum_union hdisj]
    exact sum_le_sum_of_subset_of_nonneg hunion_sub (fun e _ _ ↦ G.cost_nonneg e)
  linarith

/-! ## 3. Multi-Player Follower-Cascade Potential Drop on Zero-Load Ears -/

/-- **Two-Player Follower-Cascade Potential Drop Theorem**:
Suppose distinct players `a ≠ b` (`G.dst a = G.dst b`) share suffix `P_u` from an active vertex `u`
in `σ`, and `a` makes a strictly improving suffix switch `p_a'.1 = P_a1.append P_new` activating a
subset of zero-load edges `E_zero ⊆ P_new.edges.toFinset` (`∀ e ∈ E_zero, edgeLoad σ e = 0`).
Let `σ' := Function.update σ a p_a'` and
`σ'' := Function.update σ' b (P_b1.append (castDstWalk hdst P_new)).toPath`.
Then both steps strictly decrease `rosenthalPotential`, and the combined cascade drops potential by
`G.rosenthalPotential σ - G.rosenthalPotential σ'' ≥
  2 * (G.playerCost σ a - G.playerCost σ' a) + (1 / 2) * ∑ e ∈ E_zero, G.cost e`
(in particular, `> (1 / 2) * ∑ e ∈ E_zero, G.cost e`). -/
theorem follower_cascade_two_player_potential_drop
    (σ : G.Profile) {a b : Player} (hab : a ≠ b) {u : V} (hdst : G.dst a = G.dst b)
    (P_a1 : G.graph.Walk (G.src a) u) (P_u : G.graph.Walk u (G.dst a))
    (hσa : (σ a).1 = P_a1.append P_u)
    (P_b1 : G.graph.Walk (G.src b) u)
    (hσb : (σ b).1 = P_b1.append (G.castDstWalk hdst P_u))
    (P_new : G.graph.Walk u (G.dst a))
    (p_a' : G.graph.Path (G.src a) (G.dst a)) (hp_a' : p_a'.1 = P_a1.append P_new)
    (himp_a : G.playerCost (Function.update σ a p_a') a < G.playerCost σ a)
    (E_zero : Finset (Sym2 V))
    (hzero_sub : E_zero ⊆ P_new.edges.toFinset)
    (hzero_load : ∀ e ∈ E_zero, G.edgeLoad σ e = 0) :
    let σ' := Function.update σ a p_a'
    let p_b' := (P_b1.append (G.castDstWalk hdst P_new)).toPath
    let σ'' := Function.update σ' b p_b'
    G.rosenthalPotential σ'' < G.rosenthalPotential σ' ∧
    G.rosenthalPotential σ' < G.rosenthalPotential σ ∧
    2 * (G.playerCost σ a - G.playerCost σ' a) + (1 / 2 : ℝ) * (∑ e ∈ E_zero, G.cost e) ≤
      G.rosenthalPotential σ - G.rosenthalPotential σ'' := by
  set σ' := Function.update σ a p_a'
  set p_b' := (P_b1.append (G.castDstWalk hdst P_new)).toPath
  set σ'' := Function.update σ' b p_b'
  have hσ'a : σ' a = p_a' := Function.update_self a p_a' σ
  have hσ'b : σ' b = σ b := Function.update_of_ne hab.symm p_a' σ
  have hpot1 := G.rosenthalPotential_update_sub σ a p_a'
  change G.rosenthalPotential σ' - G.rosenthalPotential σ =
    G.playerCost σ' a - G.playerCost σ a at hpot1
  have hpot2 := G.rosenthalPotential_update_sub σ' b p_b'
  change G.rosenthalPotential σ'' - G.rosenthalPotential σ' =
    G.playerCost σ'' b - G.playerCost σ' b at hpot2
  have himp_b : G.playerCost σ'' b < G.playerCost σ' b :=
    G.follower_cascade_at_shared_suffix σ hab hdst P_a1 P_u hσa P_b1 hσb P_new p_a' hp_a' himp_a
  refine ⟨by linarith, by linarith, ?_⟩
  -- Compare `G.playerCost σ'' b - G.playerCost σ' b` against `G.playerCost σ' a - G.playerCost σ a`
  -- accounting for the `1 / 2` sharing discount on `E_zero`!
  let E_a1 := P_a1.edges.toFinset
  let E_b1 := P_b1.edges.toFinset
  let E_u := P_u.edges.toFinset
  let E_new := P_new.edges.toFinset
  have hdisj_a : Disjoint E_a1 E_u := by
    have heq : (σ a).1.edges = P_a1.edges ++ P_u.edges := by rw [hσa, Walk.edges_append]
    exact disjoint_toFinset_of_nodup_cb P_a1.edges P_u.edges (heq ▸ (σ a).2.isTrail.edges_nodup)
  have hdisj_pa' : Disjoint E_a1 E_new := by
    have heq : p_a'.1.edges = P_a1.edges ++ P_new.edges := by rw [hp_a', Walk.edges_append]
    exact disjoint_toFinset_of_nodup_cb P_a1.edges P_new.edges (heq ▸ p_a'.2.isTrail.edges_nodup)
  have hdisj_b : Disjoint E_b1 E_u := by
    have heq : (σ b).1.edges = P_b1.edges ++ P_u.edges := by
      rw [hσb, Walk.edges_append, G.castDstWalk_edges]
    exact disjoint_toFinset_of_nodup_cb P_b1.edges P_u.edges (heq ▸ (σ b).2.isTrail.edges_nodup)
  have hσa_eq : G.pathEdgeFinset (σ a) = E_a1 ∪ E_u := by
    unfold ShapleyNetworkGame.pathEdgeFinset
    rw [hσa, Walk.edges_append, List.toFinset_append]
  have hpa'_eq : G.pathEdgeFinset p_a' = E_a1 ∪ E_new := by
    unfold ShapleyNetworkGame.pathEdgeFinset
    rw [hp_a', Walk.edges_append, List.toFinset_append]
  have hσb_eq : G.pathEdgeFinset (σ b) = E_b1 ∪ E_u := by
    unfold ShapleyNetworkGame.pathEdgeFinset
    rw [hσb, Walk.edges_append, List.toFinset_append, G.castDstWalk_edges]
  -- Every `e ∈ E_zero` has `edgeLoad σ e = 0`, so `e ∉ E_u` and `e ∉ E_b1`, meaning
  -- `E_zero ⊆ (E_new \ E_u)`.
  have hzero_in_diff : E_zero ⊆ E_new \ E_u := by
    intro e he
    refine mem_sdiff.mpr ⟨hzero_sub he, ?_⟩
    intro he_u
    have he_σa : e ∈ G.pathEdgeFinset (σ a) := by
      rw [hσa_eq]
      exact mem_union_right _ he_u
    have hpos := G.edgeLoad_pos_of_mem he_σa
    have hz := hzero_load e he
    omega
  have ha_diff_eq :
      G.playerCost σ' a - G.playerCost σ a =
        (∑ e ∈ E_new \ E_u, G.marginalPrice σ a e) -
          ∑ e ∈ E_u \ E_new, G.marginalPrice σ a e := by
    have h1 : G.playerCost σ' a =
        (∑ e ∈ E_a1, G.marginalPrice σ a e) +
          (∑ e ∈ E_new ∩ E_u, G.marginalPrice σ a e) +
          ∑ e ∈ E_new \ E_u, G.marginalPrice σ a e := by
      rw [G.playerCost_update_eq_sum_marginalPrice, hpa'_eq, sum_union hdisj_pa',
        ← sum_inter_add_diff_cb E_new E_u, add_assoc]
    have h2 : G.playerCost σ a =
        (∑ e ∈ E_a1, G.marginalPrice σ a e) +
          (∑ e ∈ E_new ∩ E_u, G.marginalPrice σ a e) +
          ∑ e ∈ E_u \ E_new, G.marginalPrice σ a e := by
      rw [G.playerCost_eq_sum_marginalPrice, hσa_eq, sum_union hdisj_a,
        ← sum_inter_add_diff_cb E_u E_new, inter_comm E_u E_new, add_assoc]
    linarith
  have hb_sub : G.pathEdgeFinset p_b' ⊆
      (E_b1 ∪ (E_new ∩ E_u)) ∪ ((E_new \ E_u) \ E_b1) := by
    intro e he
    have h1 := Walk.edges_toPath_subset_edges (P_b1.append (G.castDstWalk hdst P_new))
      ((G.mem_pathEdgeFinset _ e).mp he)
    rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at h1
    rcases h1 with hb1 | hnew
    · exact mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr hb1))
    · have hnew' : e ∈ E_new := List.mem_toFinset.mpr hnew
      by_cases hb1 : e ∈ E_b1
      · exact mem_union_left _ (mem_union_left _ hb1)
      · by_cases hu : e ∈ E_u
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hnew', hu⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hnew', hu⟩, hb1⟩)
  have hb_new_le :
      G.playerCost σ'' b ≤
        (∑ e ∈ E_b1, G.marginalPrice σ' b e) +
          (∑ e ∈ E_new ∩ E_u, G.marginalPrice σ' b e) +
          ∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ' b e := by
    rw [G.playerCost_update_eq_sum_marginalPrice]
    calc (∑ e ∈ G.pathEdgeFinset p_b', G.marginalPrice σ' b e)
        ≤ ∑ e ∈ (E_b1 ∪ (E_new ∩ E_u)) ∪ ((E_new \ E_u) \ E_b1), G.marginalPrice σ' b e :=
          sum_le_sum_of_subset_of_nonneg hb_sub (fun e _ _ ↦ G.marginalPrice_nonneg σ' b e)
      _ ≤ (∑ e ∈ E_b1 ∪ (E_new ∩ E_u), G.marginalPrice σ' b e) +
            ∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ' b e :=
          sum_union_le_cb _ _ _ (fun e ↦ G.marginalPrice_nonneg σ' b e)
      _ ≤ (∑ e ∈ E_b1, G.marginalPrice σ' b e) +
            (∑ e ∈ E_new ∩ E_u, G.marginalPrice σ' b e) +
            ∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ' b e := by
          have hu2 := sum_union_le_cb E_b1 (E_new ∩ E_u) _ (fun e ↦ G.marginalPrice_nonneg σ' b e)
          linarith
  have hb_old_eq :
      G.playerCost σ' b =
        (∑ e ∈ E_b1, G.marginalPrice σ' b e) +
          (∑ e ∈ E_new ∩ E_u, G.marginalPrice σ' b e) +
          ∑ e ∈ E_u \ E_new, G.marginalPrice σ' b e := by
    rw [G.playerCost_eq_sum_marginalPrice, hσ'b, hσb_eq, sum_union hdisj_b,
      ← sum_inter_add_diff_cb E_u E_new, inter_comm E_u E_new, add_assoc]
  -- Bound `(∑_{(E_new \ E_u) \ E_b1} π'_b) + (1 / 2) * ∑_{E_zero} c ≤ ∑_{E_new \ E_u} π_a`
  -- term-by-term over `e ∈ E_new \ E_u`!
  have hnew_discount :
      (∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ' b e) +
          (1 / 2 : ℝ) * (∑ e ∈ E_zero, G.cost e) ≤
        ∑ e ∈ E_new \ E_u, G.marginalPrice σ a e := by
    have hsplit1 :
        (∑ e ∈ (E_new \ E_u) \ E_b1, G.marginalPrice σ' b e) =
          ∑ e ∈ E_new \ E_u,
            (if e ∉ E_b1 then G.marginalPrice σ' b e else 0) := by
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ ↦ rfl)
      ext x
      simp only [mem_sdiff, mem_filter]
    have hsplit2 :
        (1 / 2 : ℝ) * (∑ e ∈ E_zero, G.cost e) =
          ∑ e ∈ E_new \ E_u,
            (if e ∈ E_zero then (1 / 2 : ℝ) * G.cost e else 0) := by
      rw [mul_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hzero_in_diff]
    rw [hsplit1, hsplit2, ← sum_add_distrib]
    apply sum_le_sum
    intro e he_diff
    rcases mem_sdiff.mp he_diff with ⟨he_new, he_not_u⟩
    have he_not_a1 : e ∉ E_a1 := Finset.disjoint_right.mp hdisj_pa' he_new
    have he_not_σa : e ∉ G.pathEdgeFinset (σ a) := by
      rw [hσa_eq, mem_union]
      push Not
      exact ⟨he_not_a1, he_not_u⟩
    have he_pa' : e ∈ G.pathEdgeFinset p_a' := by
      rw [hpa'_eq]
      exact mem_union_right _ he_new
    by_cases hz : e ∈ E_zero
    · -- `edgeLoad σ e = 0`, so `e ∉ E_b1`, `π_a(e) = c(e)`, and `π'_b(e) = c(e) / 2`!
      have hload0 : G.edgeLoad σ e = 0 := hzero_load e hz
      have he_not_b1 : e ∉ E_b1 := by
        intro hb1
        have hb_mem : e ∈ G.pathEdgeFinset (σ b) := by
          rw [hσb_eq]
          exact mem_union_left _ hb1
        have hpos := G.edgeLoad_pos_of_mem hb_mem
        omega
      have he_not_σ'b : e ∉ G.pathEdgeFinset (σ' b) := by
        rw [hσ'b, hσb_eq, mem_union]
        push Not
        exact ⟨he_not_b1, he_not_u⟩
      have hload1 : G.edgeLoad σ' e = 1 := by
        have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' a e
        have h2 := G.edgeLoad_eq_edgeLoadOther_add σ a e
        rw [G.edgeLoadOther_update σ a p_a' e, hσ'a] at h1
        simp only [he_pa', he_not_σa, ↓reduceIte, add_zero] at h1 h2
        omega
      simp only [he_not_b1, not_false_eq_true, hz, ↓reduceIte]
      unfold marginalPrice
      simp only [he_not_σ'b, he_not_σa, ↓reduceIte, hload0, hload1]
      norm_num
      linarith [G.cost_nonneg e]
    · simp only [hz, ↓reduceIte, add_zero]
      by_cases hb1 : e ∈ E_b1
      · simp only [hb1, not_true_eq_false, ↓reduceIte]
        exact G.marginalPrice_nonneg σ a e
      · simp only [hb1, not_false_eq_true, ↓reduceIte]
        have he_not_σ'b : e ∉ G.pathEdgeFinset (σ' b) := by
          rw [hσ'b, hσb_eq, mem_union]
          push Not
          exact ⟨hb1, he_not_u⟩
        have hload_inc : G.edgeLoad σ' e = G.edgeLoad σ e + 1 := by
          have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' a e
          have h2 := G.edgeLoad_eq_edgeLoadOther_add σ a e
          rw [G.edgeLoadOther_update σ a p_a' e, hσ'a] at h1
          simp only [he_pa', he_not_σa, ↓reduceIte, add_zero] at h1 h2
          omega
        unfold marginalPrice
        simp only [he_not_σ'b, he_not_σa, ↓reduceIte, hload_inc]
        push_cast
        have hden : (0 : ℝ) < (G.edgeLoad σ e : ℝ) + 1 := by positivity
        exact div_le_div_of_nonneg_left (G.cost_nonneg e) hden (by linarith)
  have hdrop_ge :
      (∑ e ∈ E_u \ E_new, G.marginalPrice σ a e) ≤
        ∑ e ∈ E_u \ E_new, G.marginalPrice σ' b e := by
    apply sum_le_sum
    intro e he
    have he_u : e ∈ E_u := (mem_sdiff.mp he).1
    have he_σa : e ∈ G.pathEdgeFinset (σ a) := by
      rw [hσa_eq]
      exact mem_union_right _ he_u
    have he_σ'b : e ∈ G.pathEdgeFinset (σ' b) := by
      rw [hσ'b, hσb_eq]
      exact mem_union_right _ he_u
    have hload_pos : (0 : ℝ) < (G.edgeLoad σ' e : ℝ) :=
      Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem he_σ'b)
    have hload_le : G.edgeLoad σ' e ≤ G.edgeLoad σ e := by
      have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' a e
      have h2 := G.edgeLoad_eq_edgeLoadOther_add σ a e
      rw [G.edgeLoadOther_update σ a p_a' e] at h1
      simp only [he_σa, ↓reduceIte] at h2
      split_ifs at h1 <;> omega
    unfold marginalPrice
    simp only [he_σa, he_σ'b, ↓reduceIte]
    exact div_le_div_of_nonneg_left (G.cost_nonneg e) hload_pos (Nat.cast_le.mpr hload_le)
  linarith

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
