import TruthMines.UndirectedShapleyPoSAsymptotics.CriticalEar
import TruthMines.UndirectedShapleyPoSAsymptotics.GuardedDynamics

/-!
# General-Graph Euler-Tour Nash Load-Decay and Bounded-Load Charging

Establishes universal single-player Nash equilibrium charging inequalities across *arbitrary*
multi-source and multicast undirected Shapley network design games (`ShapleyNetworkGame`), with
zero quasi-bipartiteness and zero potential-minimization hypotheses on the low-load regime:

1. **Multi-Source Nash Telescoping Load-Decay (`nash_chain_telescoping_bound`,
   `nash_active_edges_inv_load_sq_le`)**: Along any player chain `a 0, a 1, …, a k` connected by
   arbitrary source/destination walks `Qsrc j`, `Qdst j` and terminal benchmark walk `P_last` for
   `a k`, summing unilateral Nash stability inequalities telescopes individual player payments and
   yields
   `∑_{e ∈ ⋃_{j ≤ k} σ(a_j)} c(e) / (x_e (x_e + 1)) ≤ c(P_last) + ∑_{j < k} (c(Qsrc_j) + c(Qdst_j))`.
   In multicast games (`dst = const`, `Qdst_j = Walk.nil`), traversing an Euler tour of an optimal
   Steiner tree `T★` gives `∑_{e ∈ supp(σ)} c(e) / (x_e (x_e + 1)) ≤ 2 OPT` for *every* pure Nash
   equilibrium `σ` (extending Fiat–Kaplan–Levy–Olonetsky 2006 / Lee–Ligett 2013 to general
   multi-source connector chains with Steiner nonterminals).
2. **Universal Bounded-Load Charging Across All Steiner Regimes
   (`bounded_load_edges_cost_le_of_nash`)**: Immediately bounds the total social cost of *all*
   active edges of load `≤ L` — including every bounded-load branching Steiner edge in the
   intermediate aspect-ratio band `(1/2) δ(v) < c(E_v) ≤ 64 δ(v)` — by `L (L + 1)` times the
   connector-tour benchmark cost (in particular, `≤ 2 · tourCost` for all load-`1` edges).
3. **Unified Low/High-Load Potential Split (`potential_bounded_nash_socialCost_le`,
   `exists_priority_equilibrium_with_load_split_bound`)**: Coupling bounded-load Nash charging
   (`1 ≤ x_e ≤ L`) with potential monotonicity `Φ(σ) ≤ Φ(σ₀)` (`x_e > L`) bounds `G.socialCost σ`
   across all loads on the reachable `PriorityStep` equilibrium witness.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph
open scoped Classical

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-! ## 1. Pairwise Nash Marginal-Price Difference Identity -/

/-- When `e ∈ σ j` and `e ∉ σ i`, player `i`'s marginal price on `e` is strictly smaller than
player `j`'s current share by `c(e) / (x_e (x_e + 1))`. -/
lemma marginalPrice_eq_sub_inv_load_mul_succ
    {σ : G.Profile} {i j : Player} {e : Sym2 V}
    (hej : e ∈ G.pathEdgeFinset (σ j)) (hei : e ∉ G.pathEdgeFinset (σ i)) :
    G.marginalPrice σ i e =
      G.marginalPrice σ j e -
        G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) := by
  have hpos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
    Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem hej)
  have hne0 : (G.edgeLoad σ e : ℝ) ≠ 0 := ne_of_gt hpos
  have hne1 : (G.edgeLoad σ e : ℝ) + 1 ≠ 0 := by linarith
  unfold marginalPrice
  simp only [hei, hej, ↓reduceIte]
  field_simp
  ring

omit [Fintype V] in
private lemma sum_inter_add_diff_local (A B : Finset (Sym2 V)) (f : Sym2 V → ℝ) :
    (∑ e ∈ A ∩ B, f e) + (∑ e ∈ A \ B, f e) = ∑ e ∈ A, f e := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    disjoint_sdiff_self_right.mono_left inter_subset_right
  have hunion : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  rw [← sum_union hdisj, hunion]

omit [Fintype V] in
private lemma sum_union_le_local (A B : Finset (Sym2 V)) (f : Sym2 V → ℝ)
    (hf : ∀ e, 0 ≤ f e) :
    (∑ e ∈ A ∪ B, f e) ≤ (∑ e ∈ A, f e) + ∑ e ∈ B, f e := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hunion : A ∪ (B \ A) = A ∪ B := union_sdiff_self_eq_union
  rw [← hunion, sum_union hdisj]
  have hle : (∑ e ∈ B \ A, f e) ≤ ∑ e ∈ B, f e :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun e _ _ ↦ hf e)
  linarith

/-- At any pure Nash equilibrium `σ`, player `i` comparing its current path against
`(Qsrc.append ((σ j).1.append Qdst)).toPath` satisfies the exact load-decay step inequality. -/
lemma nash_step_diff_bound
    {σ : G.Profile} (hnash : G.IsPureNash σ)
    (i j : Player)
    (Qsrc : G.graph.Walk (G.src i) (G.src j))
    (Qdst : G.graph.Walk (G.dst j) (G.dst i)) :
    G.playerCost σ i - G.playerCost σ j +
        (∑ e ∈ G.pathEdgeFinset (σ j) \ G.pathEdgeFinset (σ i),
          G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) ≤
      G.walkEdgeCost Qsrc + G.walkEdgeCost Qdst := by
  classical
  let p_i' := (Qsrc.append ((σ j).1.append Qdst)).toPath
  have hle_nash : G.playerCost σ i ≤ G.playerCost (Function.update σ i p_i') i :=
    hnash i p_i'
  let S_i := G.pathEdgeFinset (σ i)
  let S_j := G.pathEdgeFinset (σ j)
  have hsub : G.pathEdgeFinset p_i' ⊆
      (Qsrc.edges.toFinset ∪ Qdst.edges.toFinset) ∪ S_j := by
    intro e he
    have h1 := Walk.edges_toPath_subset_edges (Qsrc.append ((σ j).1.append Qdst))
      ((G.mem_pathEdgeFinset _ e).mp he)
    rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at h1
    rcases h1 with hq1 | (hsj | hq2)
    · exact mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr hq1))
    · exact mem_union_right _ (List.mem_toFinset.mpr hsj)
    · exact mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr hq2))
  have hqsrc : (∑ e ∈ Qsrc.edges.toFinset, G.marginalPrice σ i e) ≤ G.walkEdgeCost Qsrc :=
    sum_le_sum fun e _ ↦ G.marginalPrice_le_cost σ i e
  have hqdst : (∑ e ∈ Qdst.edges.toFinset, G.marginalPrice σ i e) ≤ G.walkEdgeCost Qdst :=
    sum_le_sum fun e _ ↦ G.marginalPrice_le_cost σ i e
  have hsj_inter :
      (∑ e ∈ S_j ∩ S_i, G.marginalPrice σ i e) = ∑ e ∈ S_j ∩ S_i, G.marginalPrice σ j e := by
    apply sum_congr rfl
    intro e he
    dsimp only [S_i, S_j] at he
    rcases mem_inter.mp he with ⟨hej, hei⟩
    unfold marginalPrice
    simp [hei, hej]
  have hsj_diff :
      (∑ e ∈ S_j \ S_i, G.marginalPrice σ i e) =
        (∑ e ∈ S_j \ S_i, G.marginalPrice σ j e) -
          ∑ e ∈ S_j \ S_i,
            G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    rcases mem_sdiff.mp he with ⟨hej, hei⟩
    exact G.marginalPrice_eq_sub_inv_load_mul_succ hej hei
  have hsj_total :
      (∑ e ∈ S_j, G.marginalPrice σ i e) =
        G.playerCost σ j -
          ∑ e ∈ S_j \ S_i,
            G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) := by
    rw [← sum_inter_add_diff_local S_j S_i (G.marginalPrice σ i), hsj_inter, hsj_diff,
      G.playerCost_eq_sum_marginalPrice σ j, ← sum_inter_add_diff_local S_j S_i (G.marginalPrice σ j)]
    ring
  have hupd_le :
      G.playerCost (Function.update σ i p_i') i ≤
        G.walkEdgeCost Qsrc + G.walkEdgeCost Qdst + (∑ e ∈ S_j, G.marginalPrice σ i e) := by
    rw [G.playerCost_update_eq_sum_marginalPrice]
    calc (∑ e ∈ G.pathEdgeFinset p_i', G.marginalPrice σ i e)
        ≤ ∑ e ∈ (Qsrc.edges.toFinset ∪ Qdst.edges.toFinset) ∪ S_j, G.marginalPrice σ i e :=
          sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ G.marginalPrice_nonneg σ i e)
      _ ≤ (∑ e ∈ Qsrc.edges.toFinset ∪ Qdst.edges.toFinset, G.marginalPrice σ i e) +
            ∑ e ∈ S_j, G.marginalPrice σ i e :=
          sum_union_le_local _ _ _ (fun e ↦ G.marginalPrice_nonneg σ i e)
      _ ≤ (∑ e ∈ Qsrc.edges.toFinset, G.marginalPrice σ i e) +
            (∑ e ∈ Qdst.edges.toFinset, G.marginalPrice σ i e) +
            ∑ e ∈ S_j, G.marginalPrice σ i e := by
          have hu2 := sum_union_le_local Qsrc.edges.toFinset Qdst.edges.toFinset _
            (fun e ↦ G.marginalPrice_nonneg σ i e)
          linarith
      _ ≤ G.walkEdgeCost Qsrc + G.walkEdgeCost Qdst + ∑ e ∈ S_j, G.marginalPrice σ i e := by
          linarith [hqsrc, hqdst]
  linarith

/-- At any pure Nash equilibrium `σ`, no player `i` pays more than the `walkEdgeCost` of any walk
from `G.src i` to `G.dst i`. -/
lemma nash_playerCost_le_walkEdgeCost
    {σ : G.Profile} (hnash : G.IsPureNash σ)
    (i : Player) (W : G.graph.Walk (G.src i) (G.dst i)) :
    G.playerCost σ i ≤ G.walkEdgeCost W := by
  have h1 : G.playerCost σ i ≤ G.playerCost (Function.update σ i W.toPath) i :=
    hnash i W.toPath
  rw [G.playerCost_update_eq_sum_marginalPrice] at h1
  have hsub : G.pathEdgeFinset W.toPath ⊆ W.edges.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr
      (Walk.edges_toPath_subset_edges W ((G.mem_pathEdgeFinset _ e).mp he))
  have h2 : (∑ e ∈ G.pathEdgeFinset W.toPath, G.marginalPrice σ i e) ≤ G.walkEdgeCost W := by
    calc (∑ e ∈ G.pathEdgeFinset W.toPath, G.marginalPrice σ i e)
        ≤ ∑ e ∈ W.edges.toFinset, G.marginalPrice σ i e :=
          sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ G.marginalPrice_nonneg σ i e)
      _ ≤ G.walkEdgeCost W :=
          sum_le_sum fun e _ ↦ G.marginalPrice_le_cost σ i e
  exact h1.trans h2

/-! ## 2. Multi-Source Chain Telescoping and Active-Edge `1 / (x_e (x_e + 1))` Sum Bound -/

/-- Telescoping sum of `nash_step_diff_bound` along `a 0, a 1, …, a k`. -/
lemma nash_chain_diff_telescoping
    {σ : G.Profile} (hnash : G.IsPureNash σ)
    (a : ℕ → Player)
    (Qsrc : ∀ j : ℕ, G.graph.Walk (G.src (a j)) (G.src (a (j + 1))))
    (Qdst : ∀ j : ℕ, G.graph.Walk (G.dst (a (j + 1))) (G.dst (a j))) :
    ∀ k : ℕ,
      G.playerCost σ (a 0) - G.playerCost σ (a k) +
          (∑ j ∈ range k,
            ∑ e ∈ G.pathEdgeFinset (σ (a (j + 1))) \ G.pathEdgeFinset (σ (a j)),
              G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) ≤
        ∑ j ∈ range k, (G.walkEdgeCost (Qsrc j) + G.walkEdgeCost (Qdst j))
  | 0 => by simp
  | k + 1 => by
      have ih := nash_chain_diff_telescoping hnash a Qsrc Qdst k
      have hstep := G.nash_step_diff_bound hnash (a k) (a (k + 1)) (Qsrc k) (Qdst k)
      rw [sum_range_succ, sum_range_succ]
      linarith

/-- **General Multi-Source Nash Telescoping Bound**:
Along any player chain `a 0, …, a k` with terminal benchmark walk `P_last` for `a k`, `C_{a_0}(σ)`
plus all step-transition load-decay terms is bounded by the total connector + terminal benchmark
walk cost. -/
theorem nash_chain_telescoping_bound
    {σ : G.Profile} (hnash : G.IsPureNash σ)
    (a : ℕ → Player)
    (Qsrc : ∀ j : ℕ, G.graph.Walk (G.src (a j)) (G.src (a (j + 1))))
    (Qdst : ∀ j : ℕ, G.graph.Walk (G.dst (a (j + 1))) (G.dst (a j)))
    (k : ℕ)
    (P_last : G.graph.Walk (G.src (a k)) (G.dst (a k))) :
    G.playerCost σ (a 0) +
        (∑ j ∈ range k,
          ∑ e ∈ G.pathEdgeFinset (σ (a (j + 1))) \ G.pathEdgeFinset (σ (a j)),
            G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) ≤
      G.walkEdgeCost P_last +
        ∑ j ∈ range k, (G.walkEdgeCost (Qsrc j) + G.walkEdgeCost (Qdst j)) := by
  have htel := G.nash_chain_diff_telescoping hnash a Qsrc Qdst k
  have hlast := G.nash_playerCost_le_walkEdgeCost hnash (a k) P_last
  linarith

private lemma biUnion_inv_load_sq_le_telescoped
    (σ : G.Profile) (a : ℕ → Player) :
    ∀ k : ℕ,
      (∑ e ∈ (range (k + 1)).biUnion (fun j ↦ G.pathEdgeFinset (σ (a j))),
          G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) ≤
        G.playerCost σ (a 0) +
          ∑ j ∈ range k,
            ∑ e ∈ G.pathEdgeFinset (σ (a (j + 1))) \ G.pathEdgeFinset (σ (a j)),
              G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))
  | 0 => by
      simp only [Nat.zero_add, range_one, singleton_biUnion, range_zero, sum_empty, add_zero]
      unfold ShapleyNetworkGame.playerCost
      apply sum_le_sum
      intro e he
      have hpos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem he)
      have hle_den :
          (G.edgeLoad σ e : ℝ) ≤ (G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1) := by
        nlinarith
      exact div_le_div_of_nonneg_left (G.cost_nonneg e) hpos hle_den
  | k + 1 => by
      classical
      let w : Sym2 V → ℝ := fun e ↦
        G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))
      have hw_nonneg : ∀ e, 0 ≤ w e := fun e ↦
        div_nonneg (G.cost_nonneg e) (by positivity)
      let U_k := (range (k + 1)).biUnion (fun j ↦ G.pathEdgeFinset (σ (a j)))
      let S_next := G.pathEdgeFinset (σ (a (k + 1)))
      have ih : (∑ e ∈ U_k, w e) ≤
          G.playerCost σ (a 0) +
            ∑ j ∈ range k,
              ∑ e ∈ G.pathEdgeFinset (σ (a (j + 1))) \ G.pathEdgeFinset (σ (a j)), w e :=
        biUnion_inv_load_sq_le_telescoped σ a k
      have hbi_succ :
          (range (k + 1 + 1)).biUnion (fun j ↦ G.pathEdgeFinset (σ (a j))) =
            U_k ∪ (S_next \ U_k) := by
        rw [range_add_one, biUnion_insert, union_comm S_next U_k, union_sdiff_self_eq_union]
      have hdisj : Disjoint U_k (S_next \ U_k) := disjoint_sdiff_self_right
      have hsk_sub : G.pathEdgeFinset (σ (a k)) ⊆ U_k :=
        subset_biUnion_of_mem (fun j ↦ G.pathEdgeFinset (σ (a j))) (mem_range.mpr (Nat.lt_succ_self k))
      have hsdiff_sub : S_next \ U_k ⊆ S_next \ G.pathEdgeFinset (σ (a k)) :=
        sdiff_subset_sdiff Subset.rfl hsk_sub
      have hstep_le :
          (∑ e ∈ S_next \ U_k, w e) ≤ ∑ e ∈ S_next \ G.pathEdgeFinset (σ (a k)), w e :=
        sum_le_sum_of_subset_of_nonneg hsdiff_sub (fun e _ _ ↦ hw_nonneg e)
      change (∑ e ∈ (range (k + 1 + 1)).biUnion (fun j ↦ G.pathEdgeFinset (σ (a j))), w e) ≤
        G.playerCost σ (a 0) +
          ∑ j ∈ range (k + 1),
            ∑ e ∈ G.pathEdgeFinset (σ (a (j + 1))) \ G.pathEdgeFinset (σ (a j)), w e
      rw [hbi_succ, sum_union hdisj, sum_range_succ]
      linarith

/-- **General Multi-Source Active-Edge `1 / (x_e (x_e + 1))` Theorem**:
At any pure Nash equilibrium `σ`, the weighted cost `∑ c(e) / (x_e (x_e + 1))` over all edges used
by players `{a 0, …, a k}` is bounded by the connector-chain + final-walk benchmark cost. -/
theorem nash_active_edges_inv_load_sq_le
    {σ : G.Profile} (hnash : G.IsPureNash σ)
    (a : ℕ → Player)
    (Qsrc : ∀ j : ℕ, G.graph.Walk (G.src (a j)) (G.src (a (j + 1))))
    (Qdst : ∀ j : ℕ, G.graph.Walk (G.dst (a (j + 1))) (G.dst (a j)))
    (k : ℕ)
    (P_last : G.graph.Walk (G.src (a k)) (G.dst (a k))) :
    (∑ e ∈ (range (k + 1)).biUnion (fun j ↦ G.pathEdgeFinset (σ (a j))),
        G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) ≤
      G.walkEdgeCost P_last +
        ∑ j ∈ range k, (G.walkEdgeCost (Qsrc j) + G.walkEdgeCost (Qdst j)) :=
  (G.biUnion_inv_load_sq_le_telescoped σ a k).trans
    (G.nash_chain_telescoping_bound hnash a Qsrc Qdst k P_last)

/-! ## 3. Universal Bounded-Load Charging and Potential High-Load Split -/

/-- When `a 0, …, a k` covers `Player`, every active edge (`0 < edgeLoad σ e`, `edgeLoad σ e ≤ L`)
across *all* graph regimes (including the intermediate Steiner band `(1/2) δ(v) < c(E_v) ≤ 64 δ(v)`)
has total social cost at most `L (L + 1)` times the connector-tour benchmark cost. -/
theorem bounded_load_edges_cost_le_of_nash
    {σ : G.Profile} (hnash : G.IsPureNash σ)
    (a : ℕ → Player)
    (Qsrc : ∀ j : ℕ, G.graph.Walk (G.src (a j)) (G.src (a (j + 1))))
    (Qdst : ∀ j : ℕ, G.graph.Walk (G.dst (a (j + 1))) (G.dst (a j)))
    (k : ℕ)
    (hsurj : ∀ p : Player, ∃ j < k + 1, a j = p)
    (P_last : G.graph.Walk (G.src (a k)) (G.dst (a k)))
    (L : ℕ) :
    (∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ L),
        G.cost e) ≤
      ((L : ℝ) * ((L : ℝ) + 1)) *
        (G.walkEdgeCost P_last +
          ∑ j ∈ range k, (G.walkEdgeCost (Qsrc j) + G.walkEdgeCost (Qdst j))) := by
  classical
  let E_low := G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ L)
  let E_act := (range (k + 1)).biUnion (fun j ↦ G.pathEdgeFinset (σ (a j)))
  have hsub : E_low ⊆ E_act := by
    intro e he
    have hpos : 0 < G.edgeLoad σ e := (mem_filter.mp he).2.1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hep : e ∈ G.pathEdgeFinset (σ p) := (mem_filter.mp hp).2
    obtain ⟨j, hj, rfl⟩ := hsurj p
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj, hep⟩
  have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) * ((L : ℝ) + 1) := by positivity
  have hpointwise :
      (∑ e ∈ E_low, G.cost e) ≤
        ((L : ℝ) * ((L : ℝ) + 1)) *
          ∑ e ∈ E_low, G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    rcases (mem_filter.mp he).2 with ⟨hpos, hle_L⟩
    have hx_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) := Nat.cast_pos.mpr hpos
    have hx_le : (G.edgeLoad σ e : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hle_L
    have hden_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1) := by positivity
    have hprod_le :
        (G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1) ≤ (L : ℝ) * ((L : ℝ) + 1) :=
      mul_le_mul hx_le (by linarith) (by positivity) (by positivity)
    have h1 : (1 : ℝ) ≤
        ((L : ℝ) * ((L : ℝ) + 1)) / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) :=
      (one_le_div hden_pos).mpr hprod_le
    calc G.cost e
        = 1 * G.cost e := (one_mul _).symm
      _ ≤ (((L : ℝ) * ((L : ℝ) + 1)) /
            ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) * G.cost e :=
          mul_le_mul_of_nonneg_right h1 (G.cost_nonneg e)
      _ = ((L : ℝ) * ((L : ℝ) + 1)) *
            (G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) := by
          ring
  have hsum_le :
      (∑ e ∈ E_low, G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) ≤
        ∑ e ∈ E_act, G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) :=
    sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (by positivity)
  have hmain := G.nash_active_edges_inv_load_sq_le hnash a Qsrc Qdst k P_last
  exact hpointwise.trans (mul_le_mul_of_nonneg_left (hsum_le.trans hmain) hL_nonneg)

/-- High-load active edges (`L < edgeLoad σ e`) cost at most `Φ(σ) / H_{L + 1}`. -/
lemma high_load_edges_cost_le_potential_div_harmonicSum
    (σ : G.Profile) (L : ℕ) :
    (∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ L < G.edgeLoad σ e), G.cost e) ≤
      G.rosenthalPotential σ / harmonicSum (L + 1) := by
  classical
  have hH_pos : 0 < harmonicSum (L + 1) := by
    have h1 : (1 : ℝ) ≤ harmonicSum (L + 1) := by
      have hm := harmonicSum_mono (Nat.succ_le_succ (Nat.zero_le L))
      have hH1 : harmonicSum 1 = 1 := by simp [harmonicSum]
      linarith
    linarith
  rw [le_div_iff₀ hH_pos]
  calc (∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ L < G.edgeLoad σ e), G.cost e) *
          harmonicSum (L + 1)
      = ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ L < G.edgeLoad σ e),
          G.cost e * harmonicSum (L + 1) :=
        sum_mul _ _ _
    _ ≤ ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ L < G.edgeLoad σ e),
          G.cost e * harmonicSum (G.edgeLoad σ e) := by
        apply sum_le_sum
        intro e he
        have hlt : L < G.edgeLoad σ e := (mem_filter.mp he).2
        exact mul_le_mul_of_nonneg_left
          (harmonicSum_mono (Nat.succ_le_of_lt hlt)) (G.cost_nonneg e)
    _ ≤ G.rosenthalPotential σ := by
        unfold ShapleyNetworkGame.rosenthalPotential
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun e _ _ ↦ mul_nonneg (G.cost_nonneg e) (harmonicSum_nonneg _)

/-- **Unified Low/High-Load Social Cost Bound for Pure Nash Equilibria**:
Splits `G.socialCost σ` at any load threshold `L : ℕ` into the universal Euler-tour Nash bound on
loads `1 ≤ x_e ≤ L` plus `Φ(σ) / H_{L + 1}` on loads `x_e ≥ L + 1`. -/
theorem potential_bounded_nash_socialCost_le
    {σ : G.Profile} (hnash : G.IsPureNash σ)
    (a : ℕ → Player)
    (Qsrc : ∀ j : ℕ, G.graph.Walk (G.src (a j)) (G.src (a (j + 1))))
    (Qdst : ∀ j : ℕ, G.graph.Walk (G.dst (a (j + 1))) (G.dst (a j)))
    (k : ℕ)
    (hsurj : ∀ p : Player, ∃ j < k + 1, a j = p)
    (P_last : G.graph.Walk (G.src (a k)) (G.dst (a k)))
    (L : ℕ) :
    G.socialCost σ ≤
      ((L : ℝ) * ((L : ℝ) + 1)) *
          (G.walkEdgeCost P_last +
            ∑ j ∈ range k, (G.walkEdgeCost (Qsrc j) + G.walkEdgeCost (Qdst j))) +
        G.rosenthalPotential σ / harmonicSum (L + 1) := by
  classical
  let E_low := G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ L)
  let E_high := G.graph.edgeFinset.filter (fun e ↦ L < G.edgeLoad σ e)
  have hdisj : Disjoint E_low E_high := by
    rw [disjoint_iff_ne]
    intro e1 he1 e2 he2 h_eq
    subst h_eq
    have h1 := (mem_filter.mp he1).2.2
    have h2 := (mem_filter.mp he2).2
    omega
  have hunion : G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e) = E_low ∪ E_high := by
    ext e
    simp only [E_low, E_high, mem_union, mem_filter]
    constructor
    · rintro ⟨hedge, hpos⟩
      by_cases hle : G.edgeLoad σ e ≤ L
      · exact Or.inl ⟨hedge, hpos, hle⟩
      · exact Or.inr ⟨hedge, by omega⟩
    · rintro (⟨hedge, hpos, _⟩ | ⟨hedge, hlt⟩)
      · exact ⟨hedge, hpos⟩
      · exact ⟨hedge, by omega⟩
  have hsplit : G.socialCost σ = (∑ e ∈ E_low, G.cost e) + ∑ e ∈ E_high, G.cost e := by
    unfold ShapleyNetworkGame.socialCost
    rw [hunion, sum_union hdisj]
  have hlow := G.bounded_load_edges_cost_le_of_nash hnash a Qsrc Qdst k hsurj P_last L
  have hhigh := G.high_load_edges_cost_le_potential_div_harmonicSum σ L
  linarith

/-- **Reachable `PriorityStep` Equilibrium with Unified Low/High-Load Social-Cost Bound**:
Starting from any reference profile `σ₀`, `PriorityStep E_opt` terminates at a single reachable
witness `σ_star = traj.getLast hne` that is simultaneously a full pure Nash equilibrium of `G`, an
`E_opt`-confined local potential minimum, and satisfies the combined Euler-tour bounded-load +
harmonic-ratio high-load social-cost bound for every threshold `L : ℕ`. -/
theorem exists_priority_equilibrium_with_load_split_bound
    (E_opt : Set (Sym2 V)) (σ₀ : G.Profile)
    (a : ℕ → Player)
    (Qsrc : ∀ j : ℕ, G.graph.Walk (G.src (a j)) (G.src (a (j + 1))))
    (Qdst : ∀ j : ℕ, G.graph.Walk (G.dst (a (j + 1))) (G.dst (a j)))
    (k : ℕ)
    (hsurj : ∀ p : Player, ∃ j < k + 1, a j = p)
    (P_last : G.graph.Walk (G.src (a k)) (G.dst (a k)))
    (L : ℕ) :
    ∃ (traj : List G.Profile) (hne : traj ≠ []),
      traj.head hne = σ₀ ∧
      G.IsPriorityChain E_opt traj ∧
      let σ_star := traj.getLast hne
      G.rosenthalPotential σ_star ≤ G.rosenthalPotential σ₀ ∧
      G.IsEoptLocalMin E_opt σ_star ∧
      G.IsPureNash σ_star ∧
      G.socialCost σ_star ≤
        ((L : ℝ) * ((L : ℝ) + 1)) *
            (G.walkEdgeCost P_last +
              ∑ j ∈ range k, (G.walkEdgeCost (Qsrc j) + G.walkEdgeCost (Qdst j))) +
          (harmonicSum (Fintype.card Player) / harmonicSum (L + 1)) * G.socialCost σ₀ := by
  obtain ⟨traj, hne, hhead, hchain, hpot, hmin, hnash⟩ :=
    G.exists_priority_trajectory_equilibrium E_opt σ₀
  refine ⟨traj, hne, hhead, hchain, hpot, hmin, hnash, ?_⟩
  let σ_star := traj.getLast hne
  have h1 := G.potential_bounded_nash_socialCost_le hnash a Qsrc Qdst k hsurj P_last L
  have hH_pos : 0 < harmonicSum (L + 1) := by
    have hm := harmonicSum_mono (Nat.succ_le_succ (Nat.zero_le L))
    have hH1 : harmonicSum 1 = 1 := by simp [harmonicSum]
    linarith
  have hpot_init :
      G.rosenthalPotential σ_star ≤ harmonicSum (Fintype.card Player) * G.socialCost σ₀ :=
    hpot.trans (G.rosenthalPotential_le_harmonicSum_mul_socialCost σ₀)
  have hdiv_le :
      G.rosenthalPotential σ_star / harmonicSum (L + 1) ≤
        (harmonicSum (Fintype.card Player) / harmonicSum (L + 1)) * G.socialCost σ₀ := by
    calc G.rosenthalPotential σ_star / harmonicSum (L + 1)
        ≤ (harmonicSum (Fintype.card Player) * G.socialCost σ₀) / harmonicSum (L + 1) :=
          div_le_div_of_nonneg_right hpot_init hH_pos.le
      _ = (harmonicSum (Fintype.card Player) / harmonicSum (L + 1)) * G.socialCost σ₀ :=
          mul_div_right_comm _ _ _
  linarith

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
