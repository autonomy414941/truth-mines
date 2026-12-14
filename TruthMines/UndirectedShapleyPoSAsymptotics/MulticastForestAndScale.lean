import TruthMines.UndirectedShapleyPoSAsymptotics.MultiScaleCharging
import TruthMines.UndirectedShapleyPoSAsymptotics.EulerTourCharging

/-!
# Scale Invariance, Unconditional Acyclicity of Multicast Equilibria, and Active-Tree Contraction

To instantiate the multi-scale super-edge decomposition theorem
`priceOfStability_le_of_multiscale_superEdge_decomposition` (`MultiScaleCharging.lean`) on general
undirected multicast Shapley network design games without minimum-cost floor hypotheses, without
external `MakeTree` perturbations at equilibrium, and without external `T⁺` bridge metrics, this
module establishes three structural pillars:

1. **Exact Scale Invariance and Small-Edge Cost Pruning (`priceOfStability_scaleGame_eq`,
   `small_edges_cost_sum_le`)**:
   Rescaling all edge costs of `G` by any positive factor `λ > 0` leaves `(G.scaleGame λ _).Profile`
   definitionally identical to `G.Profile`, preserves `IsPureNash` iff, scales `optSocialCost` and
   `bestNashSocialCost` by `λ`, and preserves `priceOfStability` identically. Choosing
   `λ = 256³ * |E(G)| / OPT` (when `OPT > 0`) ensures that all edges of rescaled cost `< 256²` sum
   across the entire graph to at most `(1 / 256) * OPT'`, eliminating minimum-edge-cost assumptions.

2. **Unconditional Acyclicity of Positive-Cost Active Edges in Any Multicast Pure Nash Equilibrium
   (`multicast_nash_shared_vertex_suffix_eq`, `multicast_pureNash_no_positiveCost_circuit`,
   `multicast_pureNash_no_positiveCost_cycle`)**:
   In *every* pure Nash equilibrium `σ` of *every* undirected multicast game (common destination
   `∀ i j, G.dst i = G.dst j`), any two players visiting a common vertex `u` pay the exact same
   shared suffix cost from `u` to the sink, inducing a well-defined vertex potential `π(u)` that
   strictly decreases along every traversed positive-cost edge. Rotating any non-empty closed trail
   (`Walk.IsCircuit`, and hence any `Walk.IsCycle`) of positive-cost active edges to its maximum-`π`
   vertex `u` forces two distinct outgoing positive-cost edges at `u` to belong simultaneously to a
   single player's suffix starting at `u`, a contradiction. Thus positive-cost active edges of any
   multicast pure Nash equilibrium automatically form a forest without invoking `MakeTree`.

3. **Active-Tree Prefix-Distance Branching Contraction (`tree_distance_contraction_bound`,
   `tree_distance_far_superEdges_le_nine_mul_close`,
   `priceOfStability_le_of_tree_distance_multiscale_decomposition`)**:
   Generalizes `SteinerContraction.lean` (`far_steiner_superEdges_le_nine_mul_close`) and
   `MultiScaleCharging.lean` (`priceOfStability_le_of_multiscale_superEdge_decomposition`) from
   ambient graph distance `distToVertexSet U` to *any* nonnegative active-tree prefix distance
   `d : V → ℝ` satisfying `d (parent u) ≤ d u + walkCost (W u)` (such as the minimum active
   tree-prefix cost from a user `i_w` actually traversing `W w`). Every non-contracting super-edge
   `w ∈ B \ C` then admits an *already-active* bridge inside `supp(σ)` of cost `≤ 2 * walkCost(W w)`
   rooted at an actual user of `W w`, avoiding unused external `T⁺` bridges and `t_w = sink`
   degeneracies.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-! ## 1. Scale Invariance and Small-Edge Cost Pruning -/

/-- Rescale all edge costs of `G` by a nonnegative scalar `c_scale ≥ 0`. Note that
`(G.scaleGame c_scale hc).Profile` is definitionally `G.Profile`. -/
def scaleGame (G : ShapleyNetworkGame V Player) (c_scale : ℝ) (hc : 0 ≤ c_scale) :
    ShapleyNetworkGame V Player where
  graph := G.graph
  cost := fun e ↦ c_scale * G.cost e
  cost_nonneg := fun e ↦ mul_nonneg hc (G.cost_nonneg e)
  src := G.src
  dst := G.dst
  reachable := G.reachable

lemma edgeLoad_scaleGame (G : ShapleyNetworkGame V Player) (c_scale : ℝ) (hc : 0 ≤ c_scale)
    (σ : (G.scaleGame c_scale hc).Profile) (e : Sym2 V) :
    (G.scaleGame c_scale hc).edgeLoad σ e = G.edgeLoad σ e :=
  rfl

lemma playerCost_scaleGame (G : ShapleyNetworkGame V Player) (c_scale : ℝ) (hc : 0 ≤ c_scale)
    (σ : (G.scaleGame c_scale hc).Profile) (i : Player) :
    (G.scaleGame c_scale hc).playerCost σ i = c_scale * G.playerCost σ i := by
  change (∑ e ∈ G.pathEdgeFinset (σ i), (c_scale * G.cost e) / (G.edgeLoad σ e : ℝ)) =
    c_scale * ∑ e ∈ G.pathEdgeFinset (σ i), G.cost e / (G.edgeLoad σ e : ℝ)
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  ring

lemma socialCost_scaleGame (G : ShapleyNetworkGame V Player) (c_scale : ℝ) (hc : 0 ≤ c_scale)
    (σ : (G.scaleGame c_scale hc).Profile) :
    (G.scaleGame c_scale hc).socialCost σ = c_scale * G.socialCost σ := by
  unfold socialCost
  have hflt :
      (G.scaleGame c_scale hc).graph.edgeFinset.filter
          (fun e ↦ 0 < (G.scaleGame c_scale hc).edgeLoad σ e) =
        G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e) := rfl
  rw [hflt, mul_sum]
  rfl

lemma rosenthalPotential_scaleGame (G : ShapleyNetworkGame V Player) (c_scale : ℝ) (hc : 0 ≤ c_scale)
    (σ : (G.scaleGame c_scale hc).Profile) :
    (G.scaleGame c_scale hc).rosenthalPotential σ = c_scale * G.rosenthalPotential σ := by
  unfold rosenthalPotential
  have hfg : (G.scaleGame c_scale hc).graph.edgeFinset = G.graph.edgeFinset := rfl
  rw [hfg, mul_sum]
  apply sum_congr rfl
  intro e _
  change (c_scale * G.cost e) * harmonicSum (G.edgeLoad σ e) =
    c_scale * (G.cost e * harmonicSum (G.edgeLoad σ e))
  ring

lemma isPureNash_scaleGame_iff (G : ShapleyNetworkGame V Player) {c_scale : ℝ}
    (hc : 0 < c_scale) (σ : G.Profile) :
    (G.scaleGame c_scale hc.le).IsPureNash σ ↔ G.IsPureNash σ := by
  constructor
  · intro hn i p'
    have h : (G.scaleGame c_scale hc.le).playerCost σ i ≤
        (G.scaleGame c_scale hc.le).playerCost (Function.update σ i p') i := hn i p'
    rw [G.playerCost_scaleGame c_scale hc.le σ i,
      G.playerCost_scaleGame c_scale hc.le (Function.update σ i p') i] at h
    exact le_of_mul_le_mul_left h hc
  · intro hn i p'
    let σ' : (G.scaleGame c_scale hc.le).Profile := σ
    calc (G.scaleGame c_scale hc.le).playerCost σ' i
        = c_scale * G.playerCost σ i := G.playerCost_scaleGame c_scale hc.le σ' i
      _ ≤ c_scale * G.playerCost (Function.update σ i p') i :=
          mul_le_mul_of_nonneg_left (hn i p') hc.le
      _ = (G.scaleGame c_scale hc.le).playerCost (Function.update σ' i p') i :=
          (G.playerCost_scaleGame c_scale hc.le (Function.update σ' i p') i).symm

lemma optSocialCost_scaleGame (G : ShapleyNetworkGame V Player) (c_scale : ℝ) (hc : 0 ≤ c_scale) :
    (G.scaleGame c_scale hc).optSocialCost = c_scale * G.optSocialCost := by
  obtain ⟨σ₀, h₀⟩ := G.exists_optSocialCost_eq
  apply le_antisymm
  · have hle := (G.scaleGame c_scale hc).optSocialCost_le σ₀
    rw [G.socialCost_scaleGame c_scale hc σ₀, h₀] at hle
    exact hle
  · obtain ⟨σ₁, h₁⟩ := (G.scaleGame c_scale hc).exists_optSocialCost_eq
    rw [← h₁, G.socialCost_scaleGame c_scale hc σ₁]
    exact mul_le_mul_of_nonneg_left (G.optSocialCost_le σ₁) hc

lemma bestNashSocialCost_scaleGame (G : ShapleyNetworkGame V Player) {c_scale : ℝ}
    (hc : 0 < c_scale) :
    (G.scaleGame c_scale hc.le).bestNashSocialCost = c_scale * G.bestNashSocialCost := by
  let _ : Fintype G.Profile := Fintype.ofFinite G.Profile
  apply le_antisymm
  · apply le_of_mul_le_mul_left _ (inv_pos.mpr hc)
    rw [inv_mul_cancel_left₀ hc.ne']
    apply G.le_bestNashSocialCost
    intro σ hn
    have hn' : (G.scaleGame c_scale hc.le).IsPureNash σ :=
      (G.isPureNash_scaleGame_iff hc σ).mpr hn
    have hle := (G.scaleGame c_scale hc.le).bestNashSocialCost_le hn'
    rw [G.socialCost_scaleGame c_scale hc.le σ] at hle
    calc c_scale⁻¹ * (G.scaleGame c_scale hc.le).bestNashSocialCost
        ≤ c_scale⁻¹ * (c_scale * G.socialCost σ) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
      _ = G.socialCost σ := inv_mul_cancel_left₀ hc.ne' _
  · apply (G.scaleGame c_scale hc.le).le_bestNashSocialCost
    intro σ hn'
    have hn : G.IsPureNash σ := (G.isPureNash_scaleGame_iff hc σ).mp hn'
    rw [G.socialCost_scaleGame c_scale hc.le σ]
    exact mul_le_mul_of_nonneg_left (G.bestNashSocialCost_le hn) hc.le

/-- `priceOfStability` is strictly invariant under positive rescaling of edge costs. -/
theorem priceOfStability_scaleGame_eq (G : ShapleyNetworkGame V Player) {c_scale : ℝ}
    (hc : 0 < c_scale) :
    (G.scaleGame c_scale hc.le).priceOfStability = G.priceOfStability := by
  unfold priceOfStability
  rw [G.bestNashSocialCost_scaleGame hc, G.optSocialCost_scaleGame c_scale hc.le,
    mul_div_mul_left _ _ hc.ne']

/-- Total cost of all edges below threshold `τ` across the entire graph is at most `|E(G)| * τ`. -/
lemma small_edges_cost_sum_le (G : ShapleyNetworkGame V Player) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ G.cost e ≤ τ), G.cost e) ≤
      (G.graph.edgeFinset.card : ℝ) * τ := by
  calc (∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ G.cost e ≤ τ), G.cost e)
      ≤ ∑ _e ∈ G.graph.edgeFinset.filter (fun e ↦ G.cost e ≤ τ), τ :=
        sum_le_sum fun e he ↦ (mem_filter.mp he).2
    _ = ((G.graph.edgeFinset.filter (fun e ↦ G.cost e ≤ τ)).card : ℝ) * τ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (G.graph.edgeFinset.card : ℝ) * τ := by
        have hcard : (G.graph.edgeFinset.filter (fun e ↦ G.cost e ≤ τ)).card ≤
            G.graph.edgeFinset.card := card_filter_le _ _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hτ

/-! ## 2. Unconditional Acyclicity of Positive-Cost Active Edges in Multicast Equilibria -/

/-- Shared Shapley payment along the edge set of a walk `w` under profile `σ`. -/
noncomputable def walkSharedPay (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    {x y : V} (w : G.graph.Walk x y) : ℝ :=
  ∑ e ∈ w.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)

lemma walkSharedPay_nonneg (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    {x y : V} (w : G.graph.Walk x y) :
    0 ≤ G.walkSharedPay σ w :=
  sum_nonneg fun e _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)

lemma walkSharedPay_castDstWalk (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    {x y z : V} (hyz : y = z) (w : G.graph.Walk x y) :
    G.walkSharedPay σ (G.castDstWalk hyz w) = G.walkSharedPay σ w := by
  unfold walkSharedPay
  rw [G.castDstWalk_edges]

lemma walkSharedPay_append_of_isPath (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    {x y z : V} (w₁ : G.graph.Walk x y) (w₂ : G.graph.Walk y z)
    (hp : (w₁.append w₂).IsPath) :
    G.walkSharedPay σ (w₁.append w₂) = G.walkSharedPay σ w₁ + G.walkSharedPay σ w₂ := by
  have hnodup : (w₁.edges ++ w₂.edges).Nodup := by
    rw [← Walk.edges_append]
    exact Walk.edges_nodup_of_support_nodup hp.support_nodup
  rcases List.nodup_append.mp hnodup with ⟨_, _, hne_edges⟩
  have hdisj : Disjoint w₁.edges.toFinset w₂.edges.toFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact hne_edges e (List.mem_toFinset.mp he₁) e (List.mem_toFinset.mp he₂) rfl
  unfold walkSharedPay
  rw [Walk.edges_append, List.toFinset_append, sum_union hdisj]

lemma playerCost_eq_takeUntil_add_dropUntil (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (i : Player) {u : V} (hu : u ∈ (σ i).1.support) :
    G.playerCost σ i =
      G.walkSharedPay σ ((σ i).1.takeUntil u hu) +
        G.walkSharedPay σ ((σ i).1.dropUntil u hu) := by
  have hspec := Walk.take_spec (σ i).1 hu
  have hp : (((σ i).1.takeUntil u hu).append ((σ i).1.dropUntil u hu)).IsPath := by
    rw [hspec]
    exact (σ i).2
  have htot : G.playerCost σ i = G.walkSharedPay σ (σ i).1 := rfl
  rw [htot, ← G.walkSharedPay_append_of_isPath σ _ _ hp, hspec]

/-- **Multicast Shared-Vertex Suffix Payment Equality and Edge Containment**:
In any pure Nash equilibrium `σ`, if two players `i, j` share destination (`G.dst i = G.dst j`)
and both visit vertex `u`, then:
1. Their suffixes from `u` to the destination have identical shared Shapley payment; and
2. Every positive-cost edge traversed by `j` after `u` must also belong to `σ i`. -/
theorem multicast_nash_shared_vertex_suffix_eq
    (G : ShapleyNetworkGame V Player) {σ : G.Profile} (hnash : G.IsPureNash σ)
    {i j : Player} (hdst : G.dst i = G.dst j)
    {u : V} (hui : u ∈ (σ i).1.support) (huj : u ∈ (σ j).1.support) :
    G.walkSharedPay σ ((σ i).1.dropUntil u hui) =
        G.walkSharedPay σ ((σ j).1.dropUntil u huj) ∧
      ∀ e ∈ ((σ j).1.dropUntil u huj).edges, 0 < G.cost e → e ∈ G.pathEdgeFinset (σ i) := by
  have hle_aux :
      ∀ {a b : Player} (hab : G.dst a = G.dst b)
        (hua : u ∈ (σ a).1.support) (hub : u ∈ (σ b).1.support),
        G.walkSharedPay σ ((σ a).1.dropUntil u hua) +
            (∑ e ∈ (((σ b).1.dropUntil u hub).edges.toFinset) \ G.pathEdgeFinset (σ a),
              G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) ≤
          G.walkSharedPay σ ((σ b).1.dropUntil u hub) := by
    intro a b hab hua hub
    let Pa := (σ a).1.takeUntil u hua
    let Sa := (σ a).1.dropUntil u hua
    let Sb := (σ b).1.dropUntil u hub
    let p' : G.graph.Path (G.src a) (G.dst a) :=
      (Pa.append (G.castDstWalk hab.symm Sb)).toPath
    have hsub_p' : G.pathEdgeFinset p' ⊆ Pa.edges.toFinset ∪ Sb.edges.toFinset := by
      intro e he
      have h1 : e ∈ (Pa.append (G.castDstWalk hab.symm Sb)).edges :=
        Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p' e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at h1
      rcases h1 with hPa | hSb
      · exact mem_union_left _ (List.mem_toFinset.mpr hPa)
      · exact mem_union_right _ (List.mem_toFinset.mpr hSb)
    have hPa_sub : Pa.edges.toFinset ⊆ G.pathEdgeFinset (σ a) := by
      intro e he
      rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ a).1 hua, Walk.edges_append]
      exact List.mem_append_left _ (List.mem_toFinset.mp he)
    have hSb_sub : Sb.edges.toFinset ⊆ G.pathEdgeFinset (σ b) := by
      intro e he
      rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ b).1 hub, Walk.edges_append]
      exact List.mem_append_right _ (List.mem_toFinset.mp he)
    have hdev :
        G.playerCost (Function.update σ a p') a ≤
          (∑ e ∈ Pa.edges.toFinset, G.marginalPrice σ a e) +
            ∑ e ∈ Sb.edges.toFinset, G.marginalPrice σ a e := by
      rw [G.playerCost_update_eq_sum_marginalPrice]
      calc (∑ e ∈ G.pathEdgeFinset p', G.marginalPrice σ a e)
          ≤ ∑ e ∈ Pa.edges.toFinset ∪ Sb.edges.toFinset, G.marginalPrice σ a e :=
            sum_le_sum_of_subset_of_nonneg hsub_p' (fun e _ _ ↦ G.marginalPrice_nonneg σ a e)
        _ ≤ (∑ e ∈ Pa.edges.toFinset, G.marginalPrice σ a e) +
              ∑ e ∈ Sb.edges.toFinset, G.marginalPrice σ a e := by
            have hdisj_u :
                Disjoint Pa.edges.toFinset (Sb.edges.toFinset \ Pa.edges.toFinset) :=
              disjoint_sdiff_self_right
            have hun :
                Pa.edges.toFinset ∪ Sb.edges.toFinset =
                  Pa.edges.toFinset ∪ (Sb.edges.toFinset \ Pa.edges.toFinset) :=
              union_sdiff_self_eq_union.symm
            rw [hun, sum_union hdisj_u]
            have hle_s :
                (∑ e ∈ Sb.edges.toFinset \ Pa.edges.toFinset, G.marginalPrice σ a e) ≤
                  ∑ e ∈ Sb.edges.toFinset, G.marginalPrice σ a e :=
              sum_le_sum_of_subset_of_nonneg sdiff_subset
                (fun e _ _ ↦ G.marginalPrice_nonneg σ a e)
            linarith
    have hPa_eq : (∑ e ∈ Pa.edges.toFinset, G.marginalPrice σ a e) = G.walkSharedPay σ Pa := by
      unfold walkSharedPay
      apply sum_congr rfl
      intro e he
      have hmem : e ∈ G.pathEdgeFinset (σ a) := hPa_sub he
      unfold marginalPrice
      simp [hmem]
    have hSb_split :
        (∑ e ∈ Sb.edges.toFinset, G.marginalPrice σ a e) +
            (∑ e ∈ Sb.edges.toFinset \ G.pathEdgeFinset (σ a),
              G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) =
          G.walkSharedPay σ Sb := by
      have hunion_Sb :
          (Sb.edges.toFinset ∩ G.pathEdgeFinset (σ a)) ∪
              (Sb.edges.toFinset \ G.pathEdgeFinset (σ a)) =
            Sb.edges.toFinset := by
        ext e
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
      have hdisj_Sb :
          Disjoint (Sb.edges.toFinset ∩ G.pathEdgeFinset (σ a))
            (Sb.edges.toFinset \ G.pathEdgeFinset (σ a)) :=
        disjoint_inf_sdiff
      have hmp_split :
          (∑ e ∈ Sb.edges.toFinset, G.marginalPrice σ a e) =
            (∑ e ∈ Sb.edges.toFinset ∩ G.pathEdgeFinset (σ a), G.marginalPrice σ a e) +
              ∑ e ∈ Sb.edges.toFinset \ G.pathEdgeFinset (σ a), G.marginalPrice σ a e := by
        rw [← sum_union hdisj_Sb, hunion_Sb]
      have hpay_split :
          G.walkSharedPay σ Sb =
            (∑ e ∈ Sb.edges.toFinset ∩ G.pathEdgeFinset (σ a),
                G.cost e / (G.edgeLoad σ e : ℝ)) +
              ∑ e ∈ Sb.edges.toFinset \ G.pathEdgeFinset (σ a),
                G.cost e / (G.edgeLoad σ e : ℝ) := by
        unfold walkSharedPay
        rw [← sum_union hdisj_Sb, hunion_Sb]
      have hinter :
          (∑ e ∈ Sb.edges.toFinset ∩ G.pathEdgeFinset (σ a), G.marginalPrice σ a e) =
            ∑ e ∈ Sb.edges.toFinset ∩ G.pathEdgeFinset (σ a),
              G.cost e / (G.edgeLoad σ e : ℝ) := by
        apply sum_congr rfl
        intro e he
        have hma : e ∈ G.pathEdgeFinset (σ a) := (mem_inter.mp he).2
        unfold marginalPrice
        simp [hma]
      have hsdiff :
          (∑ e ∈ Sb.edges.toFinset \ G.pathEdgeFinset (σ a), G.marginalPrice σ a e) +
              (∑ e ∈ Sb.edges.toFinset \ G.pathEdgeFinset (σ a),
                G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) =
            ∑ e ∈ Sb.edges.toFinset \ G.pathEdgeFinset (σ a),
              G.cost e / (G.edgeLoad σ e : ℝ) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro e he
        rcases mem_sdiff.mp he with ⟨heSb, hnota⟩
        have hmb : e ∈ G.pathEdgeFinset (σ b) := hSb_sub heSb
        have hmp := G.marginalPrice_eq_sub_inv_load_mul_succ hmb hnota
        have hmp_b : G.marginalPrice σ b e = G.cost e / (G.edgeLoad σ e : ℝ) := by
          unfold marginalPrice
          simp [hmb]
        rw [hmp, hmp_b]
        ring
      linarith
    have hn_a := hnash a p'
    have hsplit_a := G.playerCost_eq_takeUntil_add_dropUntil σ a hua
    change G.playerCost σ a = G.walkSharedPay σ Pa + G.walkSharedPay σ Sa at hsplit_a
    linarith
  have h1 := hle_aux hdst hui huj
  have h2 := hle_aux hdst.symm huj hui
  have hnn_term : ∀ e : Sym2 V,
      0 ≤ G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) := by
    intro e
    have hcast_nn : (0 : ℝ) ≤ (G.edgeLoad σ e : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (G.cost_nonneg e) (mul_nonneg hcast_nn (by linarith))
  have hnn1 :
      0 ≤ ∑ e ∈ (((σ j).1.dropUntil u huj).edges.toFinset) \ G.pathEdgeFinset (σ i),
          G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) :=
    sum_nonneg fun e _ ↦ hnn_term e
  have hnn2 :
      0 ≤ ∑ e ∈ (((σ i).1.dropUntil u hui).edges.toFinset) \ G.pathEdgeFinset (σ j),
          G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) :=
    sum_nonneg fun e _ ↦ hnn_term e
  have heq :
      G.walkSharedPay σ ((σ i).1.dropUntil u hui) =
        G.walkSharedPay σ ((σ j).1.dropUntil u huj) := by
    linarith
  refine ⟨heq, ?_⟩
  intro e he hcost
  by_contra hnot
  have hmem_sdiff :
      e ∈ (((σ j).1.dropUntil u huj).edges.toFinset) \ G.pathEdgeFinset (σ i) :=
    mem_sdiff.mpr ⟨List.mem_toFinset.mpr he, hnot⟩
  have he_in_j : e ∈ G.pathEdgeFinset (σ j) := by
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ j).1 huj, Walk.edges_append]
    exact List.mem_append_right _ he
  have hload_pos : 0 < G.edgeLoad σ e := G.edgeLoad_pos_of_mem he_in_j
  have hterm_pos :
      0 < G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) := by
    have hcast_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) := by exact_mod_cast hload_pos
    exact div_pos hcost (mul_pos hcast_pos (by linarith))
  have hsum_ge :
      G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) ≤
        ∑ e' ∈ (((σ j).1.dropUntil u huj).edges.toFinset) \ G.pathEdgeFinset (σ i),
          G.cost e' / ((G.edgeLoad σ e' : ℝ) * ((G.edgeLoad σ e' : ℝ) + 1)) :=
    single_le_sum (fun e' _ ↦ hnn_term e') hmem_sdiff
  linarith

omit [Fintype V] in
/-- If a simple path `p : H.Walk a b` (`p.IsPath`) traverses `s(x, y)`, then `x, y ∈ p.support`
and either `p.dropUntil x hx = Walk.cons hadj (p.dropUntil y hy)` or
`p.dropUntil y hy = Walk.cons hadj.symm (p.dropUntil x hx)`. -/
lemma isPath_dropUntil_edge_dichotomy {H : SimpleGraph V} {a b x y : V}
    {p : H.Walk a b} (hp : p.IsPath) (he : s(x, y) ∈ p.edges) :
    ∃ (hx : x ∈ p.support) (hy : y ∈ p.support) (hadj : H.Adj x y),
      p.dropUntil x hx = Walk.cons hadj (p.dropUntil y hy) ∨
        p.dropUntil y hy = Walk.cons hadj.symm (p.dropUntil x hx) := by
  induction p with
  | nil => simp at he
  | @cons u v w hadj₀ q ih =>
    rw [Walk.cons_isPath_iff] at hp
    rcases hp with ⟨hq_path, hu_not_q⟩
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with he_head | he_tail
    · rw [Sym2.eq_iff] at he_head
      rcases he_head with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hxu : x ∈ (Walk.cons hadj₀ q).support := Walk.start_mem_support _
        have hyv : y ∈ (Walk.cons hadj₀ q).support :=
          List.mem_cons_of_mem _ (Walk.start_mem_support q)
        refine ⟨hxu, hyv, hadj₀, Or.inl ?_⟩
        have hne_xy : x ≠ y := fun h ↦ hu_not_q (h ▸ Walk.start_mem_support q)
        have hdx : (Walk.cons hadj₀ q).dropUntil x hxu = Walk.cons hadj₀ q := by
          simp [Walk.dropUntil]
        have hdy : (Walk.cons hadj₀ q).dropUntil y hyv = q.dropUntil y (Walk.start_mem_support q) := by
          simp [Walk.dropUntil, hne_xy]
        have hdy0 : q.dropUntil y (Walk.start_mem_support q) = q := by
          cases q <;> simp [Walk.dropUntil]
        rw [hdx, hdy, hdy0]
      · have hxv : x ∈ (Walk.cons hadj₀ q).support :=
          List.mem_cons_of_mem _ (Walk.start_mem_support q)
        have hyu : y ∈ (Walk.cons hadj₀ q).support := Walk.start_mem_support _
        refine ⟨hxv, hyu, hadj₀.symm, Or.inr ?_⟩
        have hne_yx : y ≠ x := fun h ↦ hu_not_q (h ▸ Walk.start_mem_support q)
        have hdy : (Walk.cons hadj₀ q).dropUntil y hyu = Walk.cons hadj₀ q := by
          simp [Walk.dropUntil]
        have hdx : (Walk.cons hadj₀ q).dropUntil x hxv = q.dropUntil x (Walk.start_mem_support q) := by
          simp [Walk.dropUntil, hne_yx]
        have hdx0 : q.dropUntil x (Walk.start_mem_support q) = q := by
          cases q <;> simp [Walk.dropUntil]
        rw [hdy, hdx, hdx0]
    · obtain ⟨hxq, hyq, hadj_xy, hdic⟩ := ih hq_path he_tail
      have hux : u ≠ x := fun h ↦ hu_not_q (h ▸ hxq)
      have huy : u ≠ y := fun h ↦ hu_not_q (h ▸ hyq)
      have hxc : x ∈ (Walk.cons hadj₀ q).support := List.mem_cons_of_mem _ hxq
      have hyc : y ∈ (Walk.cons hadj₀ q).support := List.mem_cons_of_mem _ hyq
      refine ⟨hxc, hyc, hadj_xy, ?_⟩
      have hdx : (Walk.cons hadj₀ q).dropUntil x hxc = q.dropUntil x hxq := by
        simp [Walk.dropUntil, hux]
      have hdy : (Walk.cons hadj₀ q).dropUntil y hyc = q.dropUntil y hyq := by
        simp [Walk.dropUntil, huy]
      rw [hdx, hdy]
      exact hdic

lemma walkSharedPay_cons_of_isPath (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    {x y z : V} (hadj : G.graph.Adj x y) (q : G.graph.Walk y z)
    (hp : (Walk.cons hadj q).IsPath) :
    G.walkSharedPay σ (Walk.cons hadj q) =
      G.cost s(x, y) / (G.edgeLoad σ s(x, y) : ℝ) + G.walkSharedPay σ q := by
  have h1 : Walk.cons hadj q = (Walk.cons hadj Walk.nil).append q := rfl
  have hp' : ((Walk.cons hadj Walk.nil).append q).IsPath := h1 ▸ hp
  rw [h1, G.walkSharedPay_append_of_isPath σ _ _ hp']
  have hsingle : G.walkSharedPay σ (Walk.cons hadj Walk.nil) =
      G.cost s(x, y) / (G.edgeLoad σ s(x, y) : ℝ) := by
    unfold walkSharedPay
    simp
  rw [hsingle]

/-- Canonical vertex suffix potential `π(u)` at an active vertex in profile `σ` (defaulting to `0`
if no player visits `u`). -/
noncomputable def activeVertexPotential (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (u : V) : ℝ :=
  if h : ∃ i : Player, u ∈ (σ i).1.support then
    G.walkSharedPay σ ((σ h.choose).1.dropUntil u h.choose_spec)
  else 0

lemma activeVertexPotential_eq_of_mem (G : ShapleyNetworkGame V Player)
    {σ : G.Profile} (hnash : G.IsPureNash σ) (hmulticast : ∀ i j : Player, G.dst i = G.dst j)
    (i : Player) {u : V} (hu : u ∈ (σ i).1.support) :
    G.activeVertexPotential σ u = G.walkSharedPay σ ((σ i).1.dropUntil u hu) := by
  unfold activeVertexPotential
  split_ifs with hex
  · exact (G.multicast_nash_shared_vertex_suffix_eq hnash
      (hmulticast hex.choose i) hex.choose_spec hu).1
  · exact False.elim (hex ⟨i, hu⟩)

/-- **Unconditional Acyclicity of Positive-Cost Active Edges in Any Multicast Equilibrium
(Circuit Form)**:
In *every* pure Nash equilibrium `σ` of *every* undirected multicast game
(`∀ i j, G.dst i = G.dst j`), no non-empty closed trail (`Walk.IsCircuit`) can consist exclusively
of positive-cost active edges (`0 < G.cost e ∧ 0 < G.edgeLoad σ e`). -/
theorem multicast_pureNash_no_positiveCost_circuit
    (G : ShapleyNetworkGame V Player) {σ : G.Profile} (hnash : G.IsPureNash σ)
    (hmulticast : ∀ i j : Player, G.dst i = G.dst j)
    (v₀ : V) (cyc : G.graph.Walk v₀ v₀) (hcirc : cyc.IsCircuit) :
    ¬ (∀ e ∈ cyc.edges, 0 < G.cost e ∧ 0 < G.edgeLoad σ e) := by
  intro hall
  let S_sup : Finset V := cyc.support.toFinset
  have hS_ne : S_sup.Nonempty := ⟨v₀, List.mem_toFinset.mpr (Walk.start_mem_support cyc)⟩
  obtain ⟨u, huS, hmax⟩ := exists_max_image S_sup (G.activeVertexPotential σ) hS_ne
  have hu_sup : u ∈ cyc.support := List.mem_toFinset.mp huS
  let c' : G.graph.Walk u u := cyc.rotate u hu_sup
  have hcirc' : c'.IsCircuit := hcirc.rotate hu_sup
  have hrot_edges : c'.edges ~r cyc.edges := Walk.rotate_edges cyc u hu_sup
  have hall' : ∀ e ∈ c'.edges, 0 < G.cost e ∧ 0 < G.edgeLoad σ e :=
    fun e he ↦ hall e (hrot_edges.perm.subset he)
  have hrot_sup : c'.support.tail ~r cyc.support.tail := Walk.support_rotate cyc u hu_sup
  cases hc' : c' with
  | nil => exact hcirc'.ne_nil hc'
  | @cons _ x₁ _ hadj₁ q₁ =>
    have htail_sub : ∀ x ∈ q₁.support, x ∈ cyc.support := by
      intro x hx
      have hxt : x ∈ c'.support.tail := by
        rw [hc', Walk.support_cons, List.tail_cons]
        exact hx
      exact List.tail_subset _ (hrot_sup.perm.subset hxt)
    cases hqrev : q₁.reverse with
    | nil =>
      have hlen0 : q₁.reverse.length = 0 := by rw [hqrev]; rfl
      rw [Walk.length_reverse] at hlen0
      cases q₁ with
      | nil => exact G.graph.ne_of_adj hadj₁ rfl
      | cons _ _ => simp at hlen0
    | @cons _ x₂ _ hadj₂ r₂ =>
      let e₁ : Sym2 V := s(u, x₁)
      let e₂ : Sym2 V := s(u, x₂)
      have he₁_c' : e₁ ∈ c'.edges := by
        rw [hc']
        simp [e₁]
      have he₂_qrev : e₂ ∈ q₁.reverse.edges := by rw [hqrev]; simp [e₂]
      have he₂_q₁ : e₂ ∈ q₁.edges := by
        rw [Walk.edges_reverse, List.mem_reverse] at he₂_qrev
        exact he₂_qrev
      have he₂_c' : e₂ ∈ c'.edges := by
        rw [hc']
        exact List.mem_cons_of_mem _ he₂_q₁
      have hnodup_c' : (Walk.cons hadj₁ q₁).edges.Nodup := hc' ▸ hcirc'.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnodup_c'
      have he₁_ne_e₂ : e₁ ≠ e₂ := by
        intro h
        have hmem : s(u, x₁) ∈ q₁.edges := by simpa [e₁, e₂, ← h] using he₂_q₁
        exact hnodup_c'.1 hmem
      have hx₁_sup : x₁ ∈ cyc.support := htail_sub x₁ (Walk.start_mem_support q₁)
      have hx₂_qrev : x₂ ∈ q₁.reverse.support := by
        rw [hqrev]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support r₂)
      have hx₂_q₁ : x₂ ∈ q₁.support := by
        rw [Walk.support_reverse, List.mem_reverse] at hx₂_qrev
        exact hx₂_qrev
      have hx₂_sup : x₂ ∈ cyc.support := htail_sub x₂ hx₂_q₁
      have hπ_x₁_le : G.activeVertexPotential σ x₁ ≤ G.activeVertexPotential σ u :=
        hmax x₁ (List.mem_toFinset.mpr hx₁_sup)
      have hπ_x₂_le : G.activeVertexPotential σ x₂ ≤ G.activeVertexPotential σ u :=
        hmax x₂ (List.mem_toFinset.mpr hx₂_sup)
      have horient :
          ∀ {z : V} (_hadj_uz : G.graph.Adj u z),
            0 < G.cost s(u, z) →
            0 < G.edgeLoad σ s(u, z) →
            G.activeVertexPotential σ z ≤ G.activeVertexPotential σ u →
            G.activeVertexPotential σ z < G.activeVertexPotential σ u ∧
              ∀ (p : Player), s(u, z) ∈ G.pathEdgeFinset (σ p) →
                ∃ (hup : u ∈ (σ p).1.support) (hzp : z ∈ (σ p).1.support)
                  (hadj' : G.graph.Adj u z),
                  (σ p).1.dropUntil u hup = Walk.cons hadj' ((σ p).1.dropUntil z hzp) := by
        intro z _hadj_uz hcost_uz hload_uz hle_uz
        obtain ⟨p₀, hp₀_mem⟩ := Finset.card_pos.mp hload_uz
        have hp₀_edge : s(u, z) ∈ (σ p₀).1.edges :=
          (G.mem_pathEdgeFinset (σ p₀) s(u, z)).mp (mem_filter.mp hp₀_mem).2
        have hpos_share : 0 < G.cost s(u, z) / (G.edgeLoad σ s(u, z) : ℝ) := by
          have hcast : (0 : ℝ) < (G.edgeLoad σ s(u, z) : ℝ) := by exact_mod_cast hload_uz
          exact div_pos hcost_uz hcast
        have hstep_p :
            ∀ (p : Player), s(u, z) ∈ (σ p).1.edges →
              ∃ (hup : u ∈ (σ p).1.support) (hzp : z ∈ (σ p).1.support)
                (hadj' : G.graph.Adj u z),
                (σ p).1.dropUntil u hup = Walk.cons hadj' ((σ p).1.dropUntil z hzp) ∧
                  G.activeVertexPotential σ z < G.activeVertexPotential σ u := by
          intro p hp_e
          obtain ⟨hup, hzp, hadj', hdic⟩ := isPath_dropUntil_edge_dichotomy (σ p).2 hp_e
          have hπu := G.activeVertexPotential_eq_of_mem hnash hmulticast p hup
          have hπz := G.activeVertexPotential_eq_of_mem hnash hmulticast p hzp
          rcases hdic with hfwd | hbwd
          · have hdu_path : ((σ p).1.dropUntil u hup).IsPath := (σ p).2.dropUntil hup
            rw [hfwd] at hπu hdu_path
            rw [G.walkSharedPay_cons_of_isPath σ hadj' _ hdu_path, ← hπz] at hπu
            exact ⟨hup, hzp, hadj', hfwd, by linarith⟩
          · have hdz_path : ((σ p).1.dropUntil z hzp).IsPath := (σ p).2.dropUntil hzp
            rw [hbwd] at hπz hdz_path
            rw [G.walkSharedPay_cons_of_isPath σ hadj'.symm _ hdz_path, Sym2.eq_swap, ← hπu] at hπz
            linarith
        obtain ⟨_, _, _, _, hstrict⟩ := hstep_p p₀ hp₀_edge
        refine ⟨hstrict, fun p hp_mem ↦ ?_⟩
        obtain ⟨hup, hzp, hadj', hfwd, _⟩ :=
          hstep_p p ((G.mem_pathEdgeFinset (σ p) s(u, z)).mp hp_mem)
        exact ⟨hup, hzp, hadj', hfwd⟩
      rcases hall' e₁ he₁_c' with ⟨hc₁_pos, hl₁_pos⟩
      rcases hall' e₂ he₂_c' with ⟨hc₂_pos, hl₂_pos⟩
      obtain ⟨_, hor₁⟩ := horient hadj₁ hc₁_pos hl₁_pos hπ_x₁_le
      obtain ⟨_, hor₂⟩ := horient hadj₂ hc₂_pos hl₂_pos hπ_x₂_le
      obtain ⟨i, hi_flt⟩ := Finset.card_pos.mp hl₁_pos
      obtain ⟨j, hj_flt⟩ := Finset.card_pos.mp hl₂_pos
      have hi_e₁ : e₁ ∈ G.pathEdgeFinset (σ i) := (mem_filter.mp hi_flt).2
      have hj_e₂ : e₂ ∈ G.pathEdgeFinset (σ j) := (mem_filter.mp hj_flt).2
      obtain ⟨hui, hx₁i, hadj₁', hdrop_i₁⟩ := hor₁ i hi_e₁
      obtain ⟨huj, hx₂j, hadj₂', hdrop_j₂⟩ := hor₂ j hj_e₂
      have he₂_in_Sj : e₂ ∈ ((σ j).1.dropUntil u huj).edges := by
        rw [hdrop_j₂]
        simp [e₂]
      have hi_e₂ : e₂ ∈ G.pathEdgeFinset (σ i) :=
        (G.multicast_nash_shared_vertex_suffix_eq hnash (hmulticast i j) hui huj).2
          e₂ he₂_in_Sj hc₂_pos
      obtain ⟨hui', hx₂i, hadj₂'', hdrop_i₂⟩ := hor₂ i hi_e₂
      have hproof_eq : hui' = hui := Subsingleton.elim _ _
      subst hproof_eq
      have hdrop_eq :
          Walk.cons hadj₁' ((σ i).1.dropUntil x₁ hx₁i) =
            Walk.cons hadj₂'' ((σ i).1.dropUntil x₂ hx₂i) :=
        hdrop_i₁.symm.trans hdrop_i₂
      have hhead :
          (Walk.cons hadj₁' ((σ i).1.dropUntil x₁ hx₁i)).edges.head? =
            (Walk.cons hadj₂'' ((σ i).1.dropUntil x₂ hx₂i)).edges.head? :=
        congrArg (fun w ↦ w.edges.head?) hdrop_eq
      simp only [Walk.edges_cons, List.head?_cons, Option.some.injEq] at hhead
      exact he₁_ne_e₂ hhead

/-- **Unconditional Acyclicity of Positive-Cost Active Edges in Any Multicast Equilibrium
(Simple-Cycle Corollary)**:
No simple cycle (`Walk.IsCycle`) in `G.graph` consists exclusively of positive-cost active edges
of any multicast pure Nash equilibrium `σ`. -/
theorem multicast_pureNash_no_positiveCost_cycle
    (G : ShapleyNetworkGame V Player) {σ : G.Profile} (hnash : G.IsPureNash σ)
    (hmulticast : ∀ i j : Player, G.dst i = G.dst j)
    (v₀ : V) (cyc : G.graph.Walk v₀ v₀) (hcyc : cyc.IsCycle) :
    ¬ (∀ e ∈ cyc.edges, 0 < G.cost e ∧ 0 < G.edgeLoad σ e) :=
  G.multicast_pureNash_no_positiveCost_circuit hnash hmulticast v₀ cyc hcyc.isCircuit

/-! ## 3. Active-Tree Prefix-Distance Branching Contraction & `priceOfStability` Reduction -/

/-- **Abstract Active-Tree Prefix-Distance Contraction Theorem**:
Generalizes `steiner_branching_contraction_bound` (`SteinerContraction.lean`) from ambient graph
distance `distToVertexSet U` to *any* nonnegative function `d : V → ℝ` satisfying the child-to-parent
subadditivity `d (parent u) ≤ d u + walkCost (W u)` for all `u ∈ B` (in particular, the shortest
active tree-prefix distance downward inside `T(σ)` to a leaf user of `u`). -/
theorem tree_distance_contraction_bound
    (G : ShapleyNetworkGame V Player)
    (d : V → ℝ) (hd_nn : ∀ u : V, 0 ≤ d u)
    (B C : Finset V) (hCB : C ⊆ B)
    (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hd_step : ∀ u ∈ B, d (parent u) ≤ d u + G.walkCost (W u))
    (hbranch : ∀ v ∈ C, 2 ≤ (B.filter fun u ↦ parent u = v).card)
    {γ : ℝ} (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1)
    (hfar : ∀ v ∈ C, G.walkCost (W v) ≤ γ * d v) :
    (∑ v ∈ C, G.walkCost (W v)) ≤
      ((1 + γ) / (1 - γ)) * ∑ w ∈ B \ C, (d w + G.walkCost (W w)) := by
  let Φd : V → ℝ := fun u ↦ d u + G.walkCost (W u)
  have hΦd_nn : ∀ u : V, 0 ≤ Φd u :=
    fun u ↦ add_nonneg (hd_nn u) (G.walkCost_nonneg (W u))
  have hv_bound :
      ∀ v ∈ C, Φd v ≤ ((1 + γ) / 2) * ∑ u ∈ B.filter (fun u ↦ parent u = v), Φd u := by
    intro v hvC
    let Ch := B.filter fun u ↦ parent u = v
    have hcard_ge : (2 : ℝ) ≤ (Ch.card : ℝ) := by exact_mod_cast hbranch v hvC
    have hchild_le : ∀ u ∈ Ch, d v ≤ Φd u := by
      intro u huCh
      rcases mem_filter.mp huCh with ⟨huB, hpar⟩
      rw [← hpar]
      exact hd_step u huB
    have h2dist : 2 * d v ≤ ∑ u ∈ Ch, Φd u := by
      calc 2 * d v
          ≤ (Ch.card : ℝ) * d v := mul_le_mul_of_nonneg_right hcard_ge (hd_nn v)
        _ = ∑ _u ∈ Ch, d v := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Ch, Φd u := sum_le_sum hchild_le
    have hΦv_le : Φd v ≤ (1 + γ) * d v := by
      dsimp only [Φd]
      linarith [hfar v hvC]
    have h1γ_nn : 0 ≤ (1 + γ) / 2 := by linarith
    calc Φd v
        ≤ (1 + γ) * d v := hΦv_le
      _ = ((1 + γ) / 2) * (2 * d v) := by ring
      _ ≤ ((1 + γ) / 2) * ∑ u ∈ Ch, Φd u := mul_le_mul_of_nonneg_left h2dist h1γ_nn
  have hsum_C_le :
      (∑ v ∈ C, Φd v) ≤
        ((1 + γ) / 2) * ∑ v ∈ C, ∑ u ∈ B.filter (fun u ↦ parent u = v), Φd u := by
    calc (∑ v ∈ C, Φd v)
        ≤ ∑ v ∈ C, ((1 + γ) / 2) * ∑ u ∈ B.filter (fun u ↦ parent u = v), Φd u :=
          sum_le_sum hv_bound
      _ = ((1 + γ) / 2) * ∑ v ∈ C, ∑ u ∈ B.filter (fun u ↦ parent u = v), Φd u :=
          (mul_sum _ _ _).symm
  have hdisj_children :
      (∑ v ∈ C, ∑ u ∈ B.filter (fun u ↦ parent u = v), Φd u) ≤ ∑ u ∈ B, Φd u := by
    have hrew :
        ∀ v ∈ C,
          (∑ u ∈ B.filter (fun u ↦ parent u = v), Φd u) =
            ∑ u ∈ B, if parent u = v then Φd u else 0 := by
      intro v _
      rw [sum_filter]
    rw [sum_congr rfl hrew, sum_comm]
    apply sum_le_sum
    intro u _
    by_cases hmem : parent u ∈ C
    · simp [hmem]
    · have hzero : (∑ v ∈ C, if parent u = v then Φd u else 0) = 0 := by
        apply sum_eq_zero
        intro v hvC
        have hne : parent u ≠ v := fun h ↦ hmem (h ▸ hvC)
        simp [hne]
      rw [hzero]
      exact hΦd_nn u
  have hB_split : (∑ u ∈ B, Φd u) = (∑ v ∈ C, Φd v) + ∑ w ∈ B \ C, Φd w := by
    have hunion : C ∪ (B \ C) = B := union_sdiff_of_subset hCB
    conv_lhs => rw [← hunion]
    exact sum_union disjoint_sdiff_self_right
  have h1γ_nn : 0 ≤ (1 + γ) / 2 := by linarith
  have hcomb :
      (∑ v ∈ C, Φd v) ≤ ((1 + γ) / 2) * ((∑ v ∈ C, Φd v) + ∑ w ∈ B \ C, Φd w) :=
    hsum_C_le.trans (mul_le_mul_of_nonneg_left (hdisj_children.trans_eq hB_split) h1γ_nn)
  have hpos_gap : 0 < 1 - γ := by linarith
  have hcancel :
      (∑ v ∈ C, Φd v) ≤ ((1 + γ) / (1 - γ)) * ∑ w ∈ B \ C, Φd w := by
    have hlin : (1 - γ) * (∑ v ∈ C, Φd v) ≤ (1 + γ) * ∑ w ∈ B \ C, Φd w := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos_gap]
    linarith
  have hwalk_le_Φd : (∑ v ∈ C, G.walkCost (W v)) ≤ ∑ v ∈ C, Φd v :=
    sum_le_sum fun v _ ↦ by dsimp only [Φd]; linarith [hd_nn v]
  exact hwalk_le_Φd.trans hcancel

/-- Factor-`9` specialization of `tree_distance_contraction_bound` at `γ = 1 / 2`. -/
theorem tree_distance_far_superEdges_le_nine_mul_close
    (G : ShapleyNetworkGame V Player)
    (d : V → ℝ) (hd_nn : ∀ u : V, 0 ≤ d u)
    (B C : Finset V) (hCB : C ⊆ B)
    (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hd_step : ∀ u ∈ B, d (parent u) ≤ d u + G.walkCost (W u))
    (hbranch : ∀ v ∈ C, 2 ≤ (B.filter fun u ↦ parent u = v).card)
    (hfar : ∀ v ∈ C, G.walkCost (W v) ≤ (1 / 2 : ℝ) * d v)
    (hclose : ∀ w ∈ B \ C, (1 / 2 : ℝ) * d w ≤ G.walkCost (W w)) :
    (∑ v ∈ C, G.walkCost (W v)) ≤ 9 * ∑ w ∈ B \ C, G.walkCost (W w) := by
  have hbase :=
    G.tree_distance_contraction_bound d hd_nn B C hCB parent W hd_step hbranch
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hfar
  have hterm :
      (∑ w ∈ B \ C, (d w + G.walkCost (W w))) ≤ 3 * ∑ w ∈ B \ C, G.walkCost (W w) := by
    rw [mul_sum]
    apply sum_le_sum
    intro w hw
    linarith [hclose w hw]
  calc (∑ v ∈ C, G.walkCost (W v))
      ≤ ((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) *
          ∑ w ∈ B \ C, (d w + G.walkCost (W w)) := hbase
    _ = 3 * ∑ w ∈ B \ C, (d w + G.walkCost (W w)) := by norm_num
    _ ≤ 3 * (3 * ∑ w ∈ B \ C, G.walkCost (W w)) :=
        mul_le_mul_of_nonneg_left hterm (by norm_num)
    _ = 9 * ∑ w ∈ B \ C, G.walkCost (W w) := by ring

/-- **End-to-End `priceOfStability` Constant Upper Bound Under Active-Tree Distance + Small-Edge
Allowance**:
Upgrades `priceOfStability_le_of_multiscale_superEdge_decomposition` to allow:
1. Any active-tree prefix distance `d : V → ℝ` (`0 ≤ d`, `d(parent u) ≤ d(u) + walkCost(W u)`),
   eliminating ambient `distToVertexSet` / external `T⁺` bridges; and
2. An exempt small-edge set `E_small` of total cost `≤ OPT` (such as all edges of rescaled cost
   `< 256²`), yielding `G.priceOfStability ≤ 2 + 20 * multiScaleChargingConst`. -/
theorem priceOfStability_le_of_tree_distance_multiscale_decomposition
    {S : Type*} [DecidableEq S]
    (G : ShapleyNetworkGame V Player)
    (σ_opt σ_star : G.Profile)
    (hopt : G.socialCost σ_opt = G.optSocialCost)
    (hnash : G.IsPureNash σ_star)
    (E_small : Finset (Sym2 V))
    (hsmall : (∑ e ∈ E_small, G.cost e) ≤ G.optSocialCost)
    (d : V → ℝ) (hd_nn : ∀ u : V, 0 ≤ d u)
    (B C : Finset V) (hCB : C ⊆ B)
    (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hd_step : ∀ u ∈ B, d (parent u) ≤ d u + G.walkCost (W u))
    (hcover : ∀ e ∈ G.graph.edgeFinset,
      0 < G.edgeLoad σ_star e → 0 = G.edgeLoad σ_opt e → e ∉ E_small →
        ∃ u ∈ B, e ∈ (W u).edges.toFinset)
    (hbranch : ∀ v ∈ C, 2 ≤ (B.filter fun u ↦ parent u = v).card)
    (hfar : ∀ v ∈ C, G.walkCost (W v) ≤ (1 / 2 : ℝ) * d v)
    (hclose : ∀ w ∈ B \ C, (1 / 2 : ℝ) * d w ≤ G.walkCost (W w))
    (Ref : Finset S) (c_ref : S → ℝ) (cls : S → ℕ)
    (href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s)
    (α : V → ℕ) (isCase1 : V → Bool) (b : V → S) (I : V → Finset S)
    (hc_upper : ∀ w ∈ B \ C, G.walkCost (W w) ≤ (256 : ℝ) ^ (α w + 1))
    (hb_mem : ∀ w ∈ B \ C, isCase1 w = true → b w ∈ Ref)
    (hb_heavy : ∀ w ∈ B \ C, isCase1 w = true → α w ≤ cls (b w) + 1)
    (hb_inj : ∀ w₁ ∈ B \ C, ∀ w₂ ∈ B \ C,
      isCase1 w₁ = true → isCase1 w₂ = true → α w₁ = α w₂ → b w₁ = b w₂ → w₁ = w₂)
    (hI_sub : ∀ w ∈ B \ C, isCase1 w = false → I w ⊆ Ref)
    (hdisj : ∀ w₁ ∈ B \ C, ∀ w₂ ∈ B \ C,
      isCase1 w₁ = false → isCase1 w₂ = false → w₁ ≠ w₂ → α w₁ = α w₂ → Disjoint (I w₁) (I w₂))
    (hα_ge : ∀ w ∈ B \ C, isCase1 w = false → 2 ≤ α w)
    (hsat : ∀ w ∈ B \ C, isCase1 w = false →
      (256 : ℝ) ^ (α w) / 64 ≤
        ∑ β ∈ range (α w - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum (((I w).filter fun s ↦ cls s = β).card)) ^ 2)
    (htour : (∑ s ∈ Ref, c_ref s) ≤ 2 * G.optSocialCost) :
    G.priceOfStability ≤ 2 + 20 * multiScaleChargingConst := by
  have hfar_b :=
    G.tree_distance_far_superEdges_le_nine_mul_close d hd_nn B C hCB parent W
      hd_step hbranch hfar hclose
  have hclose_b :=
    multiscale_disjoint_interval_charging_bound Ref c_ref cls href_cls (B \ C)
      (fun w ↦ G.walkCost (W w)) α isCase1 b I
      hc_upper hb_mem hb_heavy hb_inj hI_sub hdisj hα_ge hsat
  have hsplit_B :
      (∑ u ∈ B, G.walkCost (W u)) =
        (∑ v ∈ C, G.walkCost (W v)) + ∑ w ∈ B \ C, G.walkCost (W w) := by
    have hun : C ∪ (B \ C) = B := union_sdiff_of_subset hCB
    conv_lhs => rw [← hun]
    exact sum_union disjoint_sdiff_self_right
  have hC_pos := multiScaleChargingConst_pos
  have htree : (∑ u ∈ B, G.walkCost (W u)) ≤ (20 * multiScaleChargingConst) * G.optSocialCost := by
    nlinarith
  let E_act := G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_star e)
  let E_opt_edges := G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_opt e)
  let E_W := B.biUnion (fun u ↦ (W u).edges.toFinset)
  have hsub : E_act ⊆ (E_opt_edges ∪ E_small) ∪ E_W := by
    intro e he
    rcases mem_filter.mp he with ⟨hedge, hpos_star⟩
    by_cases hpos_opt : 0 < G.edgeLoad σ_opt e
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hedge, hpos_opt⟩))
    · by_cases hes : e ∈ E_small
      · exact mem_union_left _ (mem_union_right _ hes)
      · have hz : 0 = G.edgeLoad σ_opt e := (Nat.eq_zero_of_not_pos hpos_opt).symm
        obtain ⟨u, huB, heW⟩ := hcover e hedge hpos_star hz hes
        exact mem_union_right _ (mem_biUnion.mpr ⟨u, huB, heW⟩)
  have hsum_union_le :
      ∀ X Y : Finset (Sym2 V),
        (∑ e ∈ X ∪ Y, G.cost e) ≤ (∑ e ∈ X, G.cost e) + ∑ e ∈ Y, G.cost e := by
    intro X Y
    have hun : X ∪ Y = X ∪ (Y \ X) := union_sdiff_self_eq_union.symm
    rw [hun, sum_union disjoint_sdiff_self_right]
    have hs : (∑ e ∈ Y \ X, G.cost e) ≤ ∑ e ∈ Y, G.cost e :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ G.cost_nonneg e)
    linarith
  have hbi_le : (∑ e ∈ E_W, G.cost e) ≤ ∑ u ∈ B, G.walkCost (W u) := by
    have hbi_aux :
        ∀ S_sub : Finset V,
          (∑ e ∈ S_sub.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e) ≤
            ∑ u ∈ S_sub, ∑ e ∈ (W u).edges.toFinset, G.cost e := by
      intro S_sub
      refine Finset.induction_on S_sub (by simp) ?_
      intro a s ha ih
      rw [biUnion_insert, sum_insert ha]
      have h1 := hsum_union_le ((W a).edges.toFinset)
        (s.biUnion (fun u ↦ (W u).edges.toFinset))
      linarith
    calc (∑ e ∈ E_W, G.cost e)
        ≤ ∑ u ∈ B, ∑ e ∈ (W u).edges.toFinset, G.cost e := hbi_aux B
      _ = ∑ u ∈ B, G.walkEdgeCost (W u) := rfl
      _ ≤ ∑ u ∈ B, G.walkCost (W u) :=
          sum_le_sum fun u _ ↦ G.walkEdgeCost_le_walkCost (W u)
  have hopt_eq : (∑ e ∈ E_opt_edges, G.cost e) = G.optSocialCost := by
    have h1 : (∑ e ∈ E_opt_edges, G.cost e) = G.socialCost σ_opt := rfl
    rw [h1, hopt]
  have hsc_le :
      G.socialCost σ_star ≤ (2 + 20 * multiScaleChargingConst) * G.optSocialCost := by
    have hact_eq : G.socialCost σ_star = ∑ e ∈ E_act, G.cost e := rfl
    rw [hact_eq]
    have h1 : (∑ e ∈ E_act, G.cost e) ≤ ∑ e ∈ (E_opt_edges ∪ E_small) ∪ E_W, G.cost e :=
      sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ G.cost_nonneg e)
    have h2 := hsum_union_le (E_opt_edges ∪ E_small) E_W
    have h3 := hsum_union_le E_opt_edges E_small
    linarith
  exact G.priceOfStability_le_of_isPureNash hnash (by linarith) hsc_le

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
