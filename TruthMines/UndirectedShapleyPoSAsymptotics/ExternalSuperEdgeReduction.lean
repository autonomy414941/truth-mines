/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.WitnessMultiplicityAndReduction

/-!
# External-Heavy & High-Load-Prefix Super-Edge Reduction for General Multicast Games

Refines the master witness-ball crowding reduction of `WitnessMultiplicityAndReduction.lean` by
eliminating three structural categories of degree-`2` super-edges whose crowding along the doubled
optimal terminal-shortcut tour need not be bounded (such as `E_opt`-internal caterpillar spines
`W v₀ ⊆ E_opt` and super-edges preceded by expensive low-load entry legs):

1. **Optimal vs. External Super-Edge Cost Decomposition (`optPartEdgeCost`, `extPartEdgeCost`,
   `optHeavy_superEdges_walkCost_sum_le_two_mul_socialCost`)**:
   Every simple super-edge `W w` (`w ∈ B`, `(W w).IsPath`) splits its cost into edges inside
   `E_opt = {e | 0 < edgeLoad σ_opt e}` and external edges outside `E_opt`. Any subset of pairwise
   edge-disjoint super-edges with `extPartEdgeCost E_opt (W w) < (1 / 2) * walkCost (W w)` satisfies
   `walkCost (W w) ≤ 2 * optPartEdgeCost E_opt (W w)` and therefore sums across the entire graph to
   at most `2 * socialCost σ_opt = 2 * OPT`.

2. **Global Elimination of Low-Load-Prefixed Super-Edges (`playerLowLoadCost`,
   `sum_playerLowLoadCost_le_mul_optSocialCost`, `lowLoadPrefix_superEdges_walkCost_sum_le`)**:
   Defining `playerLowLoadCost σ p` as the total cost of edges of load `≤ 25` traversed by `(σ p).1`,
   double-counting against `multicast_bounded_load_cost_le` (`L = 25`) bounds
   `∑ p, playerLowLoadCost σ p ≤ 32500 * OPT`. Combining `witness_same_class_close_superEdges_card_le_512`
   with geometric summation across base-`256` dyadic scales bounds the total cost of **all**
   large (`≥ 256²`), close super-edges `w` with `walkCost (W w) ≤ 4 * playerLowLoadCost σ (wit w)`
   by `17106212500 * OPT`, ensuring that every remaining witness path merges to load `≥ 26` within
   distance `< (1 / 4) * walkCost (W w)` of `src (wit w)`.

3. **Refined Master Multicast `priceOfStability` Reduction
   (`multicast_posCost_socialCost_le_of_external_highLoad_crowding`,
   `multicast_priceOfStability_le_of_external_highLoad_crowding`)**:
   Reduces an unconditional `O(1)` bound on `G.priceOfStability` for all undirected multicast games
   to bounding wrap-around (`E_wrap`, `≤ C_wrap * OPT`) and proper-ball witness crowding (`≤ M₀`)
   solely on genuinely external-heavy (`extPartEdgeCost ≥ (1 / 2) * walkCost`), high-load-prefixed
   (`4 * playerLowLoadCost σ (wit w) < walkCost`), high-load (`26 ≤ load < n`), large (`≥ 256²`),
   active-tree-close super-edges.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section ExternalAndLowLoadPrefixPruning

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Cost of edges in `W.edges.toFinset` belonging to a reference edge set `E_opt`. -/
def optPartEdgeCost (E_opt : Finset (Sym2 V)) {u v : V} (W : G.graph.Walk u v) : ℝ :=
  ∑ e ∈ W.edges.toFinset.filter (· ∈ E_opt), G.cost e

/-- Cost of edges in `W.edges.toFinset` outside a reference edge set `E_opt`. -/
def extPartEdgeCost (E_opt : Finset (Sym2 V)) {u v : V} (W : G.graph.Walk u v) : ℝ :=
  ∑ e ∈ W.edges.toFinset.filter (· ∉ E_opt), G.cost e

lemma optPartEdgeCost_nonneg (E_opt : Finset (Sym2 V)) {u v : V} (W : G.graph.Walk u v) :
    0 ≤ G.optPartEdgeCost E_opt W :=
  sum_nonneg fun e _ ↦ G.cost_nonneg e

lemma extPartEdgeCost_nonneg (E_opt : Finset (Sym2 V)) {u v : V} (W : G.graph.Walk u v) :
    0 ≤ G.extPartEdgeCost E_opt W :=
  sum_nonneg fun e _ ↦ G.cost_nonneg e

lemma optPartEdgeCost_add_extPartEdgeCost_eq_walkEdgeCost
    (E_opt : Finset (Sym2 V)) {u v : V} (W : G.graph.Walk u v) :
    G.optPartEdgeCost E_opt W + G.extPartEdgeCost E_opt W = G.walkEdgeCost W := by
  unfold optPartEdgeCost extPartEdgeCost walkEdgeCost
  exact sum_filter_add_sum_filter_not W.edges.toFinset (· ∈ E_opt) G.cost

lemma optPartEdgeCost_add_extPartEdgeCost_eq_walkCost_of_isPath
    (E_opt : Finset (Sym2 V)) {u v : V} (W : G.graph.Walk u v) (hW : W.IsPath) :
    G.optPartEdgeCost E_opt W + G.extPartEdgeCost E_opt W = G.walkCost W := by
  rw [G.optPartEdgeCost_add_extPartEdgeCost_eq_walkEdgeCost E_opt W,
    G.walkEdgeCost_eq_walkCost_of_isPath W hW]

/-- **Optimal-Heavy Super-Edge Pruning Bound**:
Across any pairwise edge-disjoint family `{W w | w ∈ S}` of simple paths in `G.graph`, those paths
whose external cost outside `E_opt = {e ∈ edgeFinset | 0 < edgeLoad σ_opt e}` is strictly less than
`(1 / 2) * walkCost (W w)` have total walk cost at most `2 * G.socialCost σ_opt`. -/
theorem optHeavy_superEdges_walkCost_sum_le_two_mul_socialCost
    (σ_opt : G.Profile)
    (S : Finset V) (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hW_path : ∀ u ∈ S, (W u).IsPath)
    (hW_disj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
      Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset) :
    let E_opt := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ_opt e
    let S_optHeavy := S.filter fun w ↦
      G.extPartEdgeCost E_opt (W w) < (1 / 2 : ℝ) * G.walkCost (W w)
    (∑ w ∈ S_optHeavy, G.walkCost (W w)) ≤ 2 * G.socialCost σ_opt := by
  intro E_opt S_optHeavy
  have hpoint :
      ∀ w ∈ S_optHeavy, G.walkCost (W w) ≤ 2 * G.optPartEdgeCost E_opt (W w) := by
    intro w hw
    rcases mem_filter.mp hw with ⟨hwS, hlt⟩
    have hsplit := G.optPartEdgeCost_add_extPartEdgeCost_eq_walkCost_of_isPath E_opt (W w)
      (hW_path w hwS)
    linarith
  have hpair :
      (↑S_optHeavy : Set V).PairwiseDisjoint
        (fun w ↦ (W w).edges.toFinset.filter (· ∈ E_opt)) := by
    intro u₁ hu₁ u₂ hu₂ hne
    have h1 : u₁ ∈ S := (mem_filter.mp hu₁).1
    have h2 : u₂ ∈ S := (mem_filter.mp hu₂).1
    exact (hW_disj u₁ h1 u₂ h2 hne).mono (filter_subset _ _) (filter_subset _ _)
  have hsub_opt :
      S_optHeavy.biUnion (fun w ↦ (W w).edges.toFinset.filter (· ∈ E_opt)) ⊆ E_opt := by
    intro e he
    rcases mem_biUnion.mp he with ⟨w, _, hew⟩
    exact (mem_filter.mp hew).2
  have hopt_sum :
      (∑ w ∈ S_optHeavy, G.optPartEdgeCost E_opt (W w)) ≤ G.socialCost σ_opt := by
    unfold optPartEdgeCost socialCost
    rw [← sum_biUnion hpair]
    exact sum_le_sum_of_subset_of_nonneg hsub_opt fun e _ _ ↦ G.cost_nonneg e
  calc (∑ w ∈ S_optHeavy, G.walkCost (W w))
      ≤ ∑ w ∈ S_optHeavy, (2 * G.optPartEdgeCost E_opt (W w)) := sum_le_sum hpoint
    _ = 2 * ∑ w ∈ S_optHeavy, G.optPartEdgeCost E_opt (W w) := by rw [← mul_sum]
    _ ≤ 2 * G.socialCost σ_opt := mul_le_mul_of_nonneg_left hopt_sum (by norm_num)

/-- Total cost of low-load edges (`edgeLoad σ e ≤ 25`) traversed by player `p` in `σ`. -/
def playerLowLoadCost (σ : G.Profile) (p : Player) : ℝ :=
  ∑ e ∈ (G.pathEdgeFinset (σ p)).filter (fun e ↦ G.edgeLoad σ e ≤ 25), G.cost e

lemma playerLowLoadCost_nonneg (σ : G.Profile) (p : Player) :
    0 ≤ G.playerLowLoadCost σ p :=
  sum_nonneg fun e _ ↦ G.cost_nonneg e

/-- Monotonicity of `dyadicClass256` on `[1, ∞)`. -/
lemma dyadicClass256_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    dyadicClass256 x ≤ dyadicClass256 y := by
  have hy : 1 ≤ y := le_trans hx hxy
  have hx_lo := (dyadicClass256_spec hx).1
  have hy_hi := (dyadicClass256_spec hy).2
  by_contra hnot
  have hle_pow : (256 : ℝ) ^ (dyadicClass256 y + 1) ≤ (256 : ℝ) ^ (dyadicClass256 x) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- Geometric sum bound `∑ β ≤ M, 256^(β + 1) ≤ (65536 / 255) * 256^M`. -/
lemma sum_pow_256_succ_le (M : ℕ) :
    (∑ β ∈ range (M + 1), (256 : ℝ) ^ (β + 1)) ≤ (65536 / 255 : ℝ) * (256 : ℝ) ^ M := by
  induction M with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_one, pow_zero]
    norm_num
  | succ k ih =>
    rw [sum_range_succ, pow_succ (256 : ℝ) k]
    have hpow_nn : (0 : ℝ) ≤ (256 : ℝ) ^ k := by positivity
    have hstep : (256 : ℝ) ^ (k + 1 + 1) = (65536 : ℝ) * (256 : ℝ) ^ k := by
      rw [pow_succ, pow_succ]
      ring
    rw [hstep]
    linarith

/-- Across any pure Nash equilibrium `σ` of a multicast game `G`, the sum of `playerLowLoadCost σ p`
over all players `p` is at most `32500 * G.optSocialCost`. -/
lemma sum_playerLowLoadCost_le_mul_optSocialCost
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {σ : G.Profile} (hnash : G.IsPureNash σ) :
    (∑ p : Player, G.playerLowLoadCost σ p) ≤ 32500 * G.optSocialCost := by
  let E_low := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ 25
  have hwalk_fin :
      ∀ {x y : V} (w : G.graph.Walk x y) {e : Sym2 V},
        e ∈ w.edges → e ∈ G.graph.edgeFinset := by
    intro x y w
    induction w with
    | nil => simp
    | @cons a b c hadj rest ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact G.graph.mem_edgeFinset.mpr hadj
      · exact ih hrest
  have hset_eq :
      ∀ p : Player,
        (G.pathEdgeFinset (σ p)).filter (fun e ↦ G.edgeLoad σ e ≤ 25) =
          E_low.filter (fun e ↦ e ∈ G.pathEdgeFinset (σ p)) := by
    intro p
    ext e
    simp only [E_low, mem_filter]
    constructor
    · rintro ⟨hep, hle25⟩
      have hfin : e ∈ G.graph.edgeFinset :=
        hwalk_fin (σ p).1 ((G.mem_pathEdgeFinset (σ p) e).mp hep)
      have hpos_l : 0 < G.edgeLoad σ e :=
        card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hep⟩⟩
      exact ⟨⟨hfin, hpos_l, hle25⟩, hep⟩
    · rintro ⟨⟨_, _, hle25⟩, hep⟩
      exact ⟨hep, hle25⟩
  have hdouble :
      (∑ p : Player, G.playerLowLoadCost σ p) =
        ∑ e ∈ E_low, (G.edgeLoad σ e : ℝ) * G.cost e := by
    calc (∑ p : Player, G.playerLowLoadCost σ p)
        = ∑ p : Player, ∑ e ∈ E_low.filter (fun e ↦ e ∈ G.pathEdgeFinset (σ p)), G.cost e := by
            refine sum_congr rfl fun p _ ↦ ?_
            unfold playerLowLoadCost
            rw [hset_eq p]
      _ = ∑ p : Player, ∑ e ∈ E_low, if e ∈ G.pathEdgeFinset (σ p) then G.cost e else 0 := by
            refine sum_congr rfl fun p _ ↦ ?_
            rw [← sum_filter]
      _ = ∑ e ∈ E_low, ∑ p : Player, if e ∈ G.pathEdgeFinset (σ p) then G.cost e else 0 :=
            sum_comm
      _ = ∑ e ∈ E_low, (G.edgeLoad σ e : ℝ) * G.cost e := by
            refine sum_congr rfl fun e _ ↦ ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            rfl
  have hle25_sum :
      (∑ e ∈ E_low, (G.edgeLoad σ e : ℝ) * G.cost e) ≤ 25 * ∑ e ∈ E_low, G.cost e := by
    rw [mul_sum]
    refine sum_le_sum fun e he ↦ ?_
    have hle : (G.edgeLoad σ e : ℝ) ≤ 25 := by
      exact_mod_cast (mem_filter.mp he).2.2
    exact mul_le_mul_of_nonneg_right hle (G.cost_nonneg e)
  have h25 := G.multicast_bounded_load_cost_le r hmulticast hnash 25
  push_cast at h25
  norm_num at h25
  rw [hdouble]
  linarith

/-- **Global Elimination of Low-Load-Prefixed Super-Edges**:
For any pure Nash equilibrium `σ` of a multicast game `G`, any super-edge forest `(B, parent, W)`,
and any subset `S ⊆ B` of large (`256² ≤ walkCost (W w)`) super-edges equipped with active-tree
close witnesses `wit : V → Player` (`walkCost (takeUntil w) ≤ 2 * walkCost (W w)`), the subcollection
`S_lowPref` of super-edges satisfying `walkCost (W w) ≤ 4 * playerLowLoadCost σ (wit w)` has total
cost at most `17106212500 * G.optSocialCost`. -/
theorem lowLoadPrefix_superEdges_walkCost_sum_le
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {σ : G.Profile} (hnash : G.IsPureNash σ)
    (B : Finset V) (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hW_path : ∀ u ∈ B, (W u).IsPath)
    (hW_disj : ∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ →
      Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset)
    (hdrop_eq : ∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
      ∃ hpi : parent u ∈ (σ i).1.support,
        (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi))
    (hW_int : ∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B)
    (S : Finset V) (hSB : S ⊆ B)
    (hS_large : ∀ w ∈ S, (256 : ℝ) ^ 2 ≤ G.walkCost (W w))
    (wit : V → Player)
    (hwit_close : ∀ w ∈ S, ∃ hw : w ∈ (σ (wit w)).1.support,
      G.walkCost (((σ (wit w)).1).takeUntil w hw) ≤ 2 * G.walkCost (W w)) :
    let S_lowPref := S.filter fun w ↦ G.walkCost (W w) ≤ 4 * G.playerLowLoadCost σ (wit w)
    (∑ w ∈ S_lowPref, G.walkCost (W w)) ≤ 17106212500 * G.optSocialCost := by
  intro S_lowPref
  -- Partition `S_lowPref` by witness player `p = wit w ∈ univ`!
  have hmaps_p : ∀ w ∈ S_lowPref, wit w ∈ (univ : Finset Player) := fun _ _ ↦ mem_univ _
  rw [← sum_fiberwise_of_maps_to hmaps_p (fun w ↦ G.walkCost (W w))]
  have hper_player :
      ∀ p ∈ (univ : Finset Player),
        (∑ w ∈ S_lowPref.filter (fun w ↦ wit w = p), G.walkCost (W w)) ≤
          526345 * G.playerLowLoadCost σ p := by
    intro p _
    set F_p := S_lowPref.filter fun w ↦ wit w = p
    rcases F_p.eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
    · rw [hemp, sum_empty]
      exact mul_nonneg (by norm_num) (G.playerLowLoadCost_nonneg σ p)
    · have hw₀_low : w₀ ∈ S_lowPref := (mem_filter.mp hw₀).1
      have hw₀_eq : wit w₀ = p := (mem_filter.mp hw₀).2
      have hw₀_S : w₀ ∈ S := (mem_filter.mp hw₀_low).1
      have hw₀_le4 : G.walkCost (W w₀) ≤ 4 * G.playerLowLoadCost σ p := by
        rw [← hw₀_eq]; exact (mem_filter.mp hw₀_low).2
      have h4_ge_one : 1 ≤ 4 * G.playerLowLoadCost σ p :=
        le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2)
          (le_trans (hS_large w₀ hw₀_S) hw₀_le4)
      let M_p := dyadicClass256 (4 * G.playerLowLoadCost σ p)
      let α : V → ℕ := fun w ↦ dyadicClass256 (G.walkCost (W w))
      have hmaps_cls : ∀ w ∈ F_p, α w ∈ range (M_p + 1) := by
        intro w hw
        rcases mem_filter.mp hw with ⟨hw_lp, hw_eq⟩
        rcases mem_filter.mp hw_lp with ⟨hw_S, hw_le⟩
        rw [hw_eq] at hw_le
        have hw1 : 1 ≤ G.walkCost (W w) :=
          le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) (hS_large w hw_S)
        exact mem_range.mpr (Nat.lt_succ_of_le (dyadicClass256_mono hw1 hw_le))
      rw [← sum_fiberwise_of_maps_to hmaps_cls (fun w ↦ G.walkCost (W w))]
      have hper_cls :
          ∀ β ∈ range (M_p + 1),
            (∑ w ∈ F_p.filter (fun w ↦ α w = β), G.walkCost (W w)) ≤
              512 * (256 : ℝ) ^ (β + 1) := by
        intro β _
        let F_pβ := F_p.filter fun w ↦ α w = β
        have hsub_S : F_pβ ⊆ S :=
          (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
        have hsub_B : F_pβ ⊆ B := hsub_S.trans hSB
        have hvis_pβ : ∀ w ∈ F_pβ, w ∈ (σ p).1.support := by
          intro w hw
          have heq_p : wit w = p := (mem_filter.mp (mem_of_mem_filter _ hw)).2
          obtain ⟨hsup, _⟩ := hwit_close w (hsub_S hw)
          exact heq_p ▸ hsup
        have hcl_pβ :
            ∀ (w : V) (hw : w ∈ F_pβ),
              G.walkCost (((σ p).1).takeUntil w (hvis_pβ w hw)) ≤ 2 * G.walkCost (W w) := by
          intro w hw
          have heq_p : wit w = p := (mem_filter.mp (mem_of_mem_filter _ hw)).2
          subst heq_p
          obtain ⟨hsup, hcl⟩ := hwit_close w (hsub_S hw)
          have hprf : hvis_pβ w hw = hsup := Subsingleton.elim _ _
          rwa [hprf]
        have hcls_pβ :
            ∀ w ∈ F_pβ,
              (256 : ℝ) ^ β ≤ G.walkCost (W w) ∧ G.walkCost (W w) < (256 : ℝ) ^ (β + 1) := by
          intro w hw
          have hα_eq : α w = β := (mem_filter.mp hw).2
          have hw1 : 1 ≤ G.walkCost (W w) :=
            le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) (hS_large w (hsub_S hw))
          have hsp := dyadicClass256_spec hw1
          change (256 : ℝ) ^ (α w) ≤ _ ∧ _ < (256 : ℝ) ^ (α w + 1) at hsp
          rwa [hα_eq] at hsp
        have hcard_512 : F_pβ.card ≤ 512 :=
          G.witness_same_class_close_superEdges_card_le_512 B parent W hW_path hW_disj hW_int
            σ p β (fun u huB hui ↦ hdrop_eq u huB p hui) F_pβ hsub_B hvis_pβ hcl_pβ hcls_pβ
        have hcard_r : (F_pβ.card : ℝ) ≤ 512 := by exact_mod_cast hcard_512
        calc (∑ w ∈ F_pβ, G.walkCost (W w))
            ≤ ∑ _w ∈ F_pβ, (256 : ℝ) ^ (β + 1) :=
              sum_le_sum fun w hw ↦ le_of_lt (hcls_pβ w hw).2
          _ = (F_pβ.card : ℝ) * (256 : ℝ) ^ (β + 1) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 512 * (256 : ℝ) ^ (β + 1) :=
              mul_le_mul_of_nonneg_right hcard_r (by positivity)
      have hgeom := sum_pow_256_succ_le M_p
      have hMp_le : (256 : ℝ) ^ M_p ≤ 4 * G.playerLowLoadCost σ p :=
        (dyadicClass256_spec h4_ge_one).1
      calc (∑ β ∈ range (M_p + 1), ∑ w ∈ F_p.filter (fun w ↦ α w = β), G.walkCost (W w))
          ≤ ∑ β ∈ range (M_p + 1), (512 * (256 : ℝ) ^ (β + 1)) := sum_le_sum hper_cls
        _ = 512 * ∑ β ∈ range (M_p + 1), (256 : ℝ) ^ (β + 1) := by rw [← mul_sum]
        _ ≤ 512 * ((65536 / 255 : ℝ) * (256 : ℝ) ^ M_p) :=
            mul_le_mul_of_nonneg_left hgeom (by norm_num)
        _ ≤ 512 * ((65536 / 255 : ℝ) * (4 * G.playerLowLoadCost σ p)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hMp_le (by norm_num)) (by norm_num)
        _ ≤ 526345 * G.playerLowLoadCost σ p := by
            have hnn := G.playerLowLoadCost_nonneg σ p
            linarith
  have hsum_all := G.sum_playerLowLoadCost_le_mul_optSocialCost hmulticast hnash
  calc (∑ p ∈ (univ : Finset Player),
          ∑ w ∈ S_lowPref.filter (fun w ↦ wit w = p), G.walkCost (W w))
      ≤ ∑ p ∈ (univ : Finset Player), (526345 * G.playerLowLoadCost σ p) :=
        sum_le_sum hper_player
    _ = 526345 * ∑ p : Player, G.playerLowLoadCost σ p := by rw [← mul_sum]
    _ ≤ 526345 * (32500 * G.optSocialCost) :=
        mul_le_mul_of_nonneg_left hsum_all (by norm_num)
    _ = 17106212500 * G.optSocialCost := by ring

end ExternalAndLowLoadPrefixPruning

section RefinedMasterReduction

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- **Refined Master Social-Cost Bound for Normalized Positive-Cost Multicast Equilibria**:
Prunes `B \ C` to genuinely external-heavy (`extPartEdgeCost E_opt (W w) ≥ (1 / 2) * walkCost (W w)`),
high-load-prefixed (`4 * playerLowLoadCost σ (wit w) < walkCost (W w)`), high-load (`26 ≤ load < n`),
large (`256² ≤ walkCost`), active-tree-close super-edges `E_core`, allowing an explicit
`C_wrap * optSocialCost` bound on wrap-around items (`rightHarmonicEnd = m`) and witness-player
crowding `≤ M₀` on proper harmonic balls (`rightHarmonicEnd < m`). -/
theorem multicast_posCost_socialCost_le_of_external_highLoad_crowding
    (G : ShapleyNetworkGame V Player)
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    (r : V) (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard : 0 < Fintype.card Player)
    (hnorm : (G.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2 ≤ G.optSocialCost)
    {σ_opt σ : G.Profile}
    (hopt : G.socialCost σ_opt = G.optSocialCost)
    (hnash : G.IsPureNash σ)
    (hpot : G.rosenthalPotential σ ≤ G.rosenthalPotential σ_opt)
    (m : ℕ) (Ref : Finset ℕ) (c_ref : ℕ → ℝ)
    (href_ge_one : ∀ s ∈ Ref, 1 ≤ c_ref s)
    (htour_le : (∑ s ∈ Ref, c_ref s) ≤ 4 * G.optSocialCost)
    (pos : Player → ℕ) (hpos_le : ∀ i : Player, pos i ≤ m)
    (C_wrap : ℝ) (hC_wrap_nn : 0 ≤ C_wrap) (M₀ : ℕ)
    (hball_witness :
      ∀ (d_tree : V → ℝ) (B : Finset V) (parent : V → V)
        (W : ∀ u : V, G.graph.Walk u (parent u)),
        (∀ u ∈ B, (W u).IsPath) →
        (∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ → Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset) →
        (∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
          ∃ hpi : parent u ∈ (σ i).1.support,
            (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi)) →
        (∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B) →
        (∀ u ∈ B, ∃ (i : Player) (hu : u ∈ (σ i).1.support),
          d_tree u = G.walkCost (((σ i).1).takeUntil u hu)) →
        let E_opt := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ_opt e
        let C := B.filter fun v ↦ G.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
        let visitors : V → Finset Player := fun u ↦ univ.filter fun i ↦ u ∈ (σ i).1.support
        let E_ext_cand := (B \ C).filter fun w ↦
          (1 / 2 : ℝ) * G.walkCost (W w) ≤ G.extPartEdgeCost E_opt (W w) ∧
          (256 : ℝ) ^ 2 ≤ G.walkCost (W w) ∧
          26 ≤ (visitors w).card ∧ (visitors w).card < Fintype.card Player
        let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_ref s)
        let α : V → ℕ := fun w ↦ dyadicClass256 (G.walkCost (W w))
        ∃ wit : V → Player,
          (∀ w ∈ E_ext_cand, ∃ hw : w ∈ (σ (wit w)).1.support,
            G.walkCost (((σ (wit w)).1).takeUntil w hw) ≤ 2 * G.walkCost (W w)) ∧
          let E_core := E_ext_cand.filter fun w ↦
            4 * G.playerLowLoadCost σ (wit w) < G.walkCost (W w)
          let E_wrap := E_core.filter fun w ↦
            ¬ (rightHarmonicEnd m Ref cls (α w) (pos (wit w)) < m)
          let E_proper := E_core.filter fun w ↦
            rightHarmonicEnd m Ref cls (α w) (pos (wit w)) < m
          (∑ w ∈ E_wrap, G.walkCost (W w)) ≤ C_wrap * G.optSocialCost ∧
          (∀ w₀ ∈ E_proper,
            ((E_proper.filter fun w ↦
              α w = α w₀ ∧
              pos (wit w₀) ≤ pos (wit w) ∧
              pos (wit w) ≤ rightHarmonicEnd m Ref cls (α w₀) (pos (wit w₀))).image wit).card ≤
                M₀)) :
    G.socialCost σ ≤
      (171062138040 + 10 * C_wrap + 20480 * (M₀ : ℝ) * multiScaleChargingConst) *
        G.optSocialCost := by
  obtain ⟨d_tree, B, parent, W, hd_nn, hd_src, hd_step, hcover, hbranch,
      hW_path_ne, hW_disj, hW_load, hdrop_eq, hW_int, hwit_ex⟩ :=
    G.exists_multicast_posCost_enriched_superEdge_forest hpos r hmulticast hnash
  have hW_path : ∀ u ∈ B, (W u).IsPath := fun u hu ↦ (hW_path_ne u hu).1
  have hW_ne : ∀ u ∈ B, ∃ e ∈ G.graph.edgeFinset, e ∈ (W u).edges.toFinset :=
    fun u hu ↦ (hW_path_ne u hu).2
  set E_opt := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ_opt e
  set C := B.filter fun v ↦ G.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
  set visitors : V → Finset Player := fun u ↦ univ.filter fun i ↦ u ∈ (σ i).1.support
  set n := Fintype.card Player
  set E_ext_cand := (B \ C).filter fun w ↦
    (1 / 2 : ℝ) * G.walkCost (W w) ≤ G.extPartEdgeCost E_opt (W w) ∧
    (256 : ℝ) ^ 2 ≤ G.walkCost (W w) ∧ 26 ≤ (visitors w).card ∧ (visitors w).card < n
  set cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_ref s)
  set α : V → ℕ := fun w ↦ dyadicClass256 (G.walkCost (W w))
  obtain ⟨wit, hwit_close, hwrap_le, hwit_crowd⟩ :=
    hball_witness d_tree B parent W hW_path hW_disj hdrop_eq hW_int hwit_ex
  set E_core := E_ext_cand.filter fun w ↦ 4 * G.playerLowLoadCost σ (wit w) < G.walkCost (W w)
  set E_wrap := E_core.filter fun w ↦ ¬ (rightHarmonicEnd m Ref cls (α w) (pos (wit w)) < m)
  set E_proper := E_core.filter fun w ↦ rightHarmonicEnd m Ref cls (α w) (pos (wit w)) < m
  -- 1. Amplify witness crowding `≤ M₀` on `E_proper` to super-edge crowding `≤ 512 * M₀`!
  have hproper_sub_cand : E_proper ⊆ E_ext_cand :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hcand_sub_B : E_ext_cand ⊆ B :=
    fun w hw ↦ (mem_sdiff.mp (mem_of_mem_filter _ hw)).1
  have hsuper_crowd :
      ∀ w₀ ∈ E_proper,
        (E_proper.filter fun w ↦
          α w = α w₀ ∧
          pos (wit w₀) ≤ pos (wit w) ∧
          pos (wit w) ≤ rightHarmonicEnd m Ref cls (α w₀) (pos (wit w₀))).card ≤ 512 * M₀ := by
    intro w₀ hw₀
    let Ball := E_proper.filter fun w ↦
      α w = α w₀ ∧
      pos (wit w₀) ≤ pos (wit w) ∧
      pos (wit w) ≤ rightHarmonicEnd m Ref cls (α w₀) (pos (wit w₀))
    have hfiber_le :
        ∀ p ∈ Ball.image wit, (Ball.filter fun w ↦ wit w = p).card ≤ 512 := by
      intro p _
      let Sp := Ball.filter fun w ↦ wit w = p
      have hSp_sub_cand : Sp ⊆ E_ext_cand :=
        fun w hw ↦ hproper_sub_cand (mem_of_mem_filter _ (mem_of_mem_filter _ hw))
      have hSp_sub_B : Sp ⊆ B := hSp_sub_cand.trans hcand_sub_B
      have hSp_vis : ∀ w ∈ Sp, w ∈ (σ p).1.support := by
        intro w hw
        have heq_p : wit w = p := (mem_filter.mp hw).2
        obtain ⟨hw_sup, _⟩ := hwit_close w (hSp_sub_cand hw)
        exact heq_p ▸ hw_sup
      have hSp_close :
          ∀ (w : V) (hw : w ∈ Sp),
            G.walkCost (((σ p).1).takeUntil w (hSp_vis w hw)) ≤ 2 * G.walkCost (W w) := by
        intro w hw
        have heq_p : wit w = p := (mem_filter.mp hw).2
        subst heq_p
        obtain ⟨hw_sup, hcl⟩ := hwit_close w (hSp_sub_cand hw)
        have hprf : hSp_vis w hw = hw_sup := Subsingleton.elim _ _
        rwa [hprf]
      have hSp_cls :
          ∀ w ∈ Sp,
            (256 : ℝ) ^ (α w₀) ≤ G.walkCost (W w) ∧
              G.walkCost (W w) < (256 : ℝ) ^ (α w₀ + 1) := by
        intro w hw
        have hα_eq : α w = α w₀ := (mem_filter.mp (mem_of_mem_filter _ hw)).2.1
        have hw_ge : (256 : ℝ) ^ 2 ≤ G.walkCost (W w) := (mem_filter.mp (hSp_sub_cand hw)).2.2.1
        have hw1 : 1 ≤ G.walkCost (W w) :=
          le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) hw_ge
        have hsp := dyadicClass256_spec hw1
        change (256 : ℝ) ^ (α w) ≤ _ ∧ _ < (256 : ℝ) ^ (α w + 1) at hsp
        rwa [hα_eq] at hsp
      exact G.witness_same_class_close_superEdges_card_le_512 B parent W hW_path hW_disj hW_int
        σ p (α w₀) (fun u huB hui ↦ hdrop_eq u huB p hui) Sp hSp_sub_B hSp_vis hSp_close hSp_cls
    calc Ball.card
        ≤ 512 * (Ball.image wit).card := Finset.card_le_mul_card_image Ball 512 hfiber_le
      _ ≤ 512 * M₀ := Nat.mul_le_mul_left 512 (hwit_crowd w₀ hw₀)
  -- 2. Apply `multiscale_crowded_harmonic_tour_charging_bound` on `E_proper`!
  have href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s :=
    fun s hs ↦ (dyadicClass256_spec (href_ge_one s hs)).1
  have hE_proper_le :
      (∑ w ∈ E_proper, G.walkCost (W w)) ≤
        ((512 * M₀ : ℕ) : ℝ) * multiScaleChargingConst * (4 * G.optSocialCost) := by
    have h1 :=
      multiscale_crowded_harmonic_tour_charging_bound m Ref c_ref cls href_cls E_proper
        (fun w ↦ G.walkCost (W w)) (fun w _ ↦ G.walkCost_nonneg (W w))
        α (fun w ↦ pos (wit w)) (512 * M₀)
        (fun w _ ↦ hpos_le (wit w))
        (fun w hw ↦ two_le_dyadicClass256 (mem_filter.mp (hproper_sub_cand hw)).2.2.1)
        (fun w hw ↦ le_of_lt (dyadicClass256_spec
          (le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2)
            (mem_filter.mp (hproper_sub_cand hw)).2.2.1)).2)
        (fun w hw ↦ (mem_filter.mp hw).2) hsuper_crowd
    have hC_nn : 0 ≤ ((512 * M₀ : ℕ) : ℝ) * multiScaleChargingConst :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt multiScaleChargingConst_pos)
    exact h1.trans (mul_le_mul_of_nonneg_left htour_le hC_nn)
  -- 3. Bound `E_lowPref := E_ext_cand.filter (walkCost ≤ 4 * playerLowLoadCost)`!
  let E_lowPref := E_ext_cand.filter fun w ↦
    G.walkCost (W w) ≤ 4 * G.playerLowLoadCost σ (wit w)
  have hE_lowPref_le :
      (∑ w ∈ E_lowPref, G.walkCost (W w)) ≤ 17106212500 * G.optSocialCost :=
    G.lowLoadPrefix_superEdges_walkCost_sum_le hmulticast hnash B parent W hW_path hW_disj
      hdrop_eq hW_int E_ext_cand hcand_sub_B
      (fun w hw ↦ (mem_filter.mp hw).2.2.1) wit hwit_close
  -- 4. Bound `E_optHeavy`, `E_small_B`, `E_low_B`, `E_full_B`!
  let E_optHeavy := (B \ C).filter fun w ↦
    G.extPartEdgeCost E_opt (W w) < (1 / 2 : ℝ) * G.walkCost (W w)
  have hE_optHeavy_le : (∑ w ∈ E_optHeavy, G.walkCost (W w)) ≤ 2 * G.optSocialCost := by
    have hBC_B : B \ C ⊆ B := sdiff_subset
    have h1 := G.optHeavy_superEdges_walkCost_sum_le_two_mul_socialCost σ_opt (B \ C) parent W
      (fun u hu ↦ hW_path u (hBC_B hu))
      (fun u₁ hu₁ u₂ hu₂ hne ↦ hW_disj u₁ (hBC_B hu₁) u₂ (hBC_B hu₂) hne)
    rwa [hopt] at h1
  let E_small_B := (B \ C).filter fun w ↦ G.walkCost (W w) < (256 : ℝ) ^ 2
  have hE_small_B_le : (∑ w ∈ E_small_B, G.walkCost (W w)) ≤ G.optSocialCost := by
    have hB_card := G.superEdge_base_card_le_edgeFinset_card B parent W hW_ne hW_disj
    have hsub : E_small_B ⊆ B := fun w hw ↦ (mem_sdiff.mp (mem_of_mem_filter _ hw)).1
    have hcard_le : (E_small_B.card : ℝ) ≤ (G.graph.edgeFinset.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans hB_card
    calc (∑ w ∈ E_small_B, G.walkCost (W w))
        ≤ ∑ _w ∈ E_small_B, (256 : ℝ) ^ 2 :=
          sum_le_sum fun w hw ↦ le_of_lt (mem_filter.mp hw).2
      _ = (E_small_B.card : ℝ) * (256 : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (G.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (by norm_num)
      _ ≤ G.optSocialCost := hnorm
  have hW_mem_edgeFinset :
      ∀ w : V, ∀ e ∈ (W w).edges.toFinset, e ∈ G.graph.edgeFinset := by
    have hwalk_edges :
        ∀ {x y : V} (p : G.graph.Walk x y) {e : Sym2 V},
          e ∈ p.edges → e ∈ G.graph.edgeFinset := by
      intro x y p
      induction p with
      | nil => simp
      | @cons a b c hadj q ih =>
        intro e he
        rcases List.mem_cons.mp he with rfl | hq
        · exact G.graph.mem_edgeFinset.mpr hadj
        · exact ih hq
    intro w e he
    exact hwalk_edges (W w) (List.mem_toFinset.mp he)
  have hdisj_sub_sum_le :
      ∀ (S_sub : Finset V) (P_edge : Sym2 V → Prop) [DecidablePred P_edge],
        S_sub ⊆ B →
        (∀ w ∈ S_sub, ∀ e ∈ (W w).edges.toFinset, e ∈ G.graph.edgeFinset.filter P_edge) →
        (∑ w ∈ S_sub, G.walkCost (W w)) ≤
          ∑ e ∈ G.graph.edgeFinset.filter P_edge, G.cost e := by
    intro S_sub P_edge _ hS_sub hmem_P
    have hpair : (↑S_sub : Set V).PairwiseDisjoint (fun w ↦ (W w).edges.toFinset) :=
      fun u₁ hu₁ u₂ hu₂ hne ↦ hW_disj u₁ (hS_sub hu₁) u₂ (hS_sub hu₂) hne
    have h1 :
        (∑ w ∈ S_sub, G.walkCost (W w)) =
          ∑ w ∈ S_sub, ∑ e ∈ (W w).edges.toFinset, G.cost e := by
      refine sum_congr rfl fun w hw ↦ ?_
      rw [← G.walkEdgeCost_eq_walkCost_of_isPath (W w) (hW_path w (hS_sub hw))]
      rfl
    rw [h1, ← sum_biUnion hpair]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ ↦ G.cost_nonneg e)
    intro e he
    rcases mem_biUnion.mp he with ⟨w, hw, hew⟩
    exact hmem_P w hw e hew
  let E_low_B := (B \ C).filter fun w ↦ (visitors w).card ≤ 25
  have hE_low_B_le : (∑ w ∈ E_low_B, G.walkCost (W w)) ≤ 1300 * G.optSocialCost := by
    have hsub_B : E_low_B ⊆ B := fun w hw ↦ (mem_sdiff.mp (mem_of_mem_filter _ hw)).1
    have hle_filt :=
      hdisj_sub_sum_le E_low_B (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ 25) hsub_B
        (fun w hw e he ↦ by
          have hwB := hsub_B hw
          have he_list := List.mem_toFinset.mp he
          have hload_eq := hW_load w hwB e he_list
          have hvis_pos : 0 < (visitors w).card := by
            obtain ⟨i₀, hu₀, _⟩ := hwit_ex w hwB
            exact card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hu₀⟩⟩
          exact mem_filter.mpr
            ⟨hW_mem_edgeFinset w e he, hload_eq ▸ hvis_pos, hload_eq ▸ (mem_filter.mp hw).2⟩)
    have h25 := G.multicast_bounded_load_cost_le r hmulticast hnash 25
    push_cast at h25
    norm_num at h25
    exact hle_filt.trans h25
  let E_full_B := (B \ C).filter fun w ↦ (visitors w).card = n
  have hE_full_B_le : (∑ w ∈ E_full_B, G.walkCost (W w)) ≤ G.optSocialCost := by
    have hsub_B : E_full_B ⊆ B := fun w hw ↦ (mem_sdiff.mp (mem_of_mem_filter _ hw)).1
    have hle_filt :=
      hdisj_sub_sum_le E_full_B (fun e ↦ G.edgeLoad σ e = n) hsub_B
        (fun w hw e he ↦ by
          have hwB := hsub_B hw
          have hload_eq := hW_load w hwB e (List.mem_toFinset.mp he)
          exact mem_filter.mpr ⟨hW_mem_edgeFinset w e he, hload_eq.trans (mem_filter.mp hw).2⟩)
    exact hle_filt.trans (G.multicast_full_load_cost_le hcard hopt hpot)
  -- Cover `B \ C` by the 7 buckets!
  have hBC_sub :
      B \ C ⊆
        (((((E_optHeavy ∪ E_small_B) ∪ E_low_B) ∪ E_full_B) ∪ E_lowPref) ∪ E_wrap) ∪ E_proper := by
    intro w hw
    by_cases hoptH : G.extPartEdgeCost E_opt (W w) < (1 / 2 : ℝ) * G.walkCost (W w)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, hoptH⟩))))))
    · push Not at hoptH
      by_cases hsm : G.walkCost (W w) < (256 : ℝ) ^ 2
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hsm⟩))))))
      · push Not at hsm
        by_cases hlow : (visitors w).card ≤ 25
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hlow⟩)))))
        · have h26 : 26 ≤ (visitors w).card := by omega
          have hle_n : (visitors w).card ≤ n := card_le_univ _
          by_cases hfull : (visitors w).card = n
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_union_right _ (mem_filter.mpr ⟨hw, hfull⟩))))
          · have hlt_n : (visitors w).card < n := lt_of_le_of_ne hle_n hfull
            have hcand : w ∈ E_ext_cand := mem_filter.mpr ⟨hw, hoptH, hsm, h26, hlt_n⟩
            by_cases hlp : G.walkCost (W w) ≤ 4 * G.playerLowLoadCost σ (wit w)
            · exact mem_union_left _ (mem_union_left _
                (mem_union_right _ (mem_filter.mpr ⟨hcand, hlp⟩)))
            · push Not at hlp
              have hcore : w ∈ E_core := mem_filter.mpr ⟨hcand, hlp⟩
              by_cases hpr : rightHarmonicEnd m Ref cls (α w) (pos (wit w)) < m
              · exact mem_union_right _ (mem_filter.mpr ⟨hcore, hpr⟩)
              · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hcore, hpr⟩))
  have hsum_union :
      ∀ X Y : Finset V,
        (∑ w ∈ X ∪ Y, G.walkCost (W w)) ≤
          (∑ w ∈ X, G.walkCost (W w)) + ∑ w ∈ Y, G.walkCost (W w) := by
    intro X Y
    rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
    have hs : (∑ w ∈ Y \ X, G.walkCost (W w)) ≤ ∑ w ∈ Y, G.walkCost (W w) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun w _ _ ↦ G.walkCost_nonneg (W w))
    linarith
  have hBC_sum_le :
      (∑ w ∈ B \ C, G.walkCost (W w)) ≤
        (17106213804 + C_wrap + 2048 * (M₀ : ℝ) * multiScaleChargingConst) * G.optSocialCost := by
    have h1 := sum_le_sum_of_subset_of_nonneg hBC_sub (fun w _ _ ↦ G.walkCost_nonneg (W w))
    have hu1 := hsum_union
      (((((E_optHeavy ∪ E_small_B) ∪ E_low_B) ∪ E_full_B) ∪ E_lowPref) ∪ E_wrap) E_proper
    have hu2 := hsum_union
      ((((E_optHeavy ∪ E_small_B) ∪ E_low_B) ∪ E_full_B) ∪ E_lowPref) E_wrap
    have hu3 := hsum_union (((E_optHeavy ∪ E_small_B) ∪ E_low_B) ∪ E_full_B) E_lowPref
    have hu4 := hsum_union ((E_optHeavy ∪ E_small_B) ∪ E_low_B) E_full_B
    have hu5 := hsum_union (E_optHeavy ∪ E_small_B) E_low_B
    have hu6 := hsum_union E_optHeavy E_small_B
    push_cast at hE_proper_le
    linarith
  have hCB : C ⊆ B := filter_subset _ B
  have hbranch_C : ∀ v ∈ C, 2 ≤ (B.filter fun u ↦ parent u = v).card := by
    intro v hvC
    rcases mem_filter.mp hvC with ⟨hvB, hlt_d⟩
    have hnot_src : ∀ i : Player, G.src i ≠ v := by
      intro i hsrc
      rw [← hsrc, hd_src i] at hlt_d
      linarith [G.walkCost_nonneg (W (G.src i))]
    exact hbranch v hvB hnot_src
  have hfar : ∀ v ∈ C, G.walkCost (W v) ≤ (1 / 2 : ℝ) * d_tree v :=
    fun v hvC ↦ le_of_lt (mem_filter.mp hvC).2
  have hclose : ∀ w ∈ B \ C, (1 / 2 : ℝ) * d_tree w ≤ G.walkCost (W w) := by
    intro w hw
    rcases mem_sdiff.mp hw with ⟨hwB, hnotC⟩
    by_contra hlt
    push Not at hlt
    exact hnotC (mem_filter.mpr ⟨hwB, hlt⟩)
  have hC_sum_le :=
    G.tree_distance_far_superEdges_le_nine_mul_close d_tree hd_nn B C hCB parent W
      hd_step hbranch_C hfar hclose
  have hB_split :
      (∑ u ∈ B, G.walkCost (W u)) =
        (∑ v ∈ C, G.walkCost (W v)) + ∑ w ∈ B \ C, G.walkCost (W w) := by
    have hun : C ∪ (B \ C) = B := union_sdiff_of_subset hCB
    conv_lhs => rw [← hun]
    exact sum_union disjoint_sdiff_self_right
  have hsc_le_B : G.socialCost σ ≤ ∑ u ∈ B, G.walkCost (W u) := by
    let E_act := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ e
    have hsub_act : E_act ⊆ B.biUnion (fun u ↦ (W u).edges.toFinset) := by
      intro e he
      rcases mem_filter.mp he with ⟨hedge, hload_pos⟩
      obtain ⟨u, huB, heW⟩ := hcover e hedge hload_pos
      exact mem_biUnion.mpr ⟨u, huB, heW⟩
    have hpair_B : (↑B : Set V).PairwiseDisjoint (fun u ↦ (W u).edges.toFinset) :=
      fun u₁ hu₁ u₂ hu₂ hne ↦ hW_disj u₁ hu₁ u₂ hu₂ hne
    calc G.socialCost σ
        = ∑ e ∈ E_act, G.cost e := rfl
      _ ≤ ∑ e ∈ B.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e :=
          sum_le_sum_of_subset_of_nonneg hsub_act (fun e _ _ ↦ G.cost_nonneg e)
      _ = ∑ u ∈ B, ∑ e ∈ (W u).edges.toFinset, G.cost e := sum_biUnion hpair_B
      _ = ∑ u ∈ B, G.walkEdgeCost (W u) := rfl
      _ ≤ ∑ u ∈ B, G.walkCost (W u) := sum_le_sum fun u _ ↦ G.walkEdgeCost_le_walkCost (W u)
  have _ := hC_wrap_nn
  linarith

/-- **End-to-End General Multicast `priceOfStability` Reduction to External-Heavy High-Load-Prefix
Super-Edge Crowding**:
Reduces an unconditional constant upper bound
`G.priceOfStability ≤ 171062138040 + 10 * C_wrap + 20480 * (M₀ : ℝ) * multiScaleChargingConst`
for **every** nonnegative-cost undirected multicast game `G` to the existence, on normalized
strictly positive-cost multicast games, of a potential-nonincreasing pure Nash equilibrium `σ`
whose external-heavy (`extPartEdgeCost ≥ (1 / 2) * walkCost`), high-load-prefixed
(`4 * playerLowLoadCost < walkCost`), high-load (`26 ≤ load < n`), large (`≥ 256²`), close
super-edges satisfy `∑_{w ∈ E_wrap} walkCost (W w) ≤ C_wrap * optSocialCost` and proper-ball
witness crowding `≤ M₀`. -/
theorem multicast_priceOfStability_le_of_external_highLoad_crowding
    (C_wrap : ℝ) (hC_wrap_nn : 0 ≤ C_wrap) (M₀ : ℕ)
    (hsched :
      ∀ (G' : ShapleyNetworkGame V Player) (r' : V),
        (∀ i : Player, G'.dst i = r') →
        0 < Fintype.card Player →
        (∀ e ∈ G'.graph.edgeSet, 0 < G'.cost e) →
        (∀ e ∈ G'.graph.edgeFinset, 1 ≤ G'.cost e) →
        (G'.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2 ≤ G'.optSocialCost →
        ∀ (σ_opt : G'.Profile), G'.socialCost σ_opt = G'.optSocialCost →
        ∀ (a : ℕ → Player),
          (∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j) →
          (∀ p : Player, ∃ j < Fintype.card Player, a j = p) →
        ∀ (c_step : ℕ → ℝ),
          (∀ s < 2 * Fintype.card Player, 0 ≤ c_step s) →
          (∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s) →
          (∑ s ∈ range (2 * Fintype.card Player), c_step s) ≤ 4 * G'.optSocialCost →
        let n := Fintype.card Player
        let m := 2 * n
        let Ref := (range m).filter fun s ↦ 0 < c_step s
        let pos : Player → ℕ := fun p ↦
          if hp : ∃ j < n, a j = p then hp.choose else 0
        ∃ σ : G'.Profile,
          G'.IsPureNash σ ∧
          G'.rosenthalPotential σ ≤ G'.rosenthalPotential σ_opt ∧
          ∀ (d_tree : V → ℝ) (B : Finset V) (parent : V → V)
            (W : ∀ u : V, G'.graph.Walk u (parent u)),
            (∀ u ∈ B, (W u).IsPath) →
            (∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ →
              Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset) →
            (∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
              ∃ hpi : parent u ∈ (σ i).1.support,
                (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi)) →
            (∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B) →
            (∀ u ∈ B, ∃ (i : Player) (hu : u ∈ (σ i).1.support),
              d_tree u = G'.walkCost (((σ i).1).takeUntil u hu)) →
            let E_opt := G'.graph.edgeFinset.filter fun e ↦ 0 < G'.edgeLoad σ_opt e
            let C := B.filter fun v ↦ G'.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
            let visitors : V → Finset Player := fun u ↦ univ.filter fun i ↦ u ∈ (σ i).1.support
            let E_ext_cand := (B \ C).filter fun w ↦
              (1 / 2 : ℝ) * G'.walkCost (W w) ≤ G'.extPartEdgeCost E_opt (W w) ∧
              (256 : ℝ) ^ 2 ≤ G'.walkCost (W w) ∧
              26 ≤ (visitors w).card ∧ (visitors w).card < n
            let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
            let α : V → ℕ := fun w ↦ dyadicClass256 (G'.walkCost (W w))
            ∃ wit : V → Player,
              (∀ w ∈ E_ext_cand, ∃ hw : w ∈ (σ (wit w)).1.support,
                G'.walkCost (((σ (wit w)).1).takeUntil w hw) ≤ 2 * G'.walkCost (W w)) ∧
              let E_core := E_ext_cand.filter fun w ↦
                4 * G'.playerLowLoadCost σ (wit w) < G'.walkCost (W w)
              let E_wrap := E_core.filter fun w ↦
                ¬ (rightHarmonicEnd m Ref cls (α w) (pos (wit w)) < m)
              let E_proper := E_core.filter fun w ↦
                rightHarmonicEnd m Ref cls (α w) (pos (wit w)) < m
              (∑ w ∈ E_wrap, G'.walkCost (W w)) ≤ C_wrap * G'.optSocialCost ∧
              (∀ w₀ ∈ E_proper,
                ((E_proper.filter fun w ↦
                  α w = α w₀ ∧
                  pos (wit w₀) ≤ pos (wit w) ∧
                  pos (wit w) ≤
                    rightHarmonicEnd m Ref cls (α w₀) (pos (wit w₀))).image wit).card ≤ M₀))
    (G : ShapleyNetworkGame V Player) (r : V)
    (hmulticast : ∀ i : Player, G.dst i = r) :
    G.priceOfStability ≤
      171062138040 + 10 * C_wrap + 20480 * (M₀ : ℝ) * multiScaleChargingConst := by
  let C_bound : ℝ := 171062138040 + 10 * C_wrap + 20480 * (M₀ : ℝ) * multiScaleChargingConst
  have hC_nn : 0 ≤ C_bound := by
    dsimp only [C_bound]
    have hm := le_of_lt multiScaleChargingConst_pos
    positivity
  refine G.priceOfStability_le_of_posCost_games hC_nn fun ε hε ↦ ?_
  let G₁ := G.posCostPerturbGame ε (le_of_lt hε)
  have hpos₁ : ∀ e ∈ G₁.graph.edgeSet, 0 < G₁.cost e := fun e _ ↦
    G.posCostPerturbGame_cost_pos hε e
  have hmult₁ : ∀ i : Player, G₁.dst i = r := hmulticast
  have hne_prof₁ : (univ : Finset G₁.Profile).Nonempty := by
    have hreach : ∀ i : Player, Nonempty (G₁.graph.Path (G₁.src i) (G₁.dst i)) := fun i ↦ by
      obtain ⟨w⟩ := G₁.reachable i; exact ⟨w.toPath⟩
    exact ⟨fun i ↦ (hreach i).some, mem_univ _⟩
  obtain ⟨σ_opt₁, _, hmin₁⟩ := exists_min_image univ G₁.socialCost hne_prof₁
  have hopt₁ : G₁.socialCost σ_opt₁ = G₁.optSocialCost := by
    apply le_antisymm _ (G₁.optSocialCost_le σ_opt₁)
    unfold optSocialCost
    have hne_set₁ : (Set.range G₁.socialCost).Nonempty := ⟨G₁.socialCost σ_opt₁, σ_opt₁, rfl⟩
    apply le_csInf hne_set₁
    rintro _ ⟨τ, rfl⟩
    exact hmin₁ τ (mem_univ τ)
  have hopt₁_nn : 0 ≤ G₁.optSocialCost := by
    rw [← hopt₁]; unfold socialCost; exact sum_nonneg fun e _ ↦ G₁.cost_nonneg e
  rcases eq_or_lt_of_le hopt₁_nn with hopt_zero | hopt_pos
  · have hsc_zero : G₁.socialCost σ_opt₁ = 0 := hopt₁.trans hopt_zero.symm
    have hno_act : ∀ e ∈ G₁.graph.edgeFinset, G₁.edgeLoad σ_opt₁ e = 0 := by
      intro e he
      by_contra hne0
      have hpos_l : 0 < G₁.edgeLoad σ_opt₁ e := Nat.pos_of_ne_zero hne0
      have he_act : e ∈ G₁.graph.edgeFinset.filter (fun e' ↦ 0 < G₁.edgeLoad σ_opt₁ e') :=
        mem_filter.mpr ⟨he, hpos_l⟩
      have hle_sc : G₁.cost e ≤ G₁.socialCost σ_opt₁ :=
        single_le_sum (fun e' _ ↦ G₁.cost_nonneg e') he_act
      have hc_pos : 0 < G₁.cost e := hpos₁ e (G₁.graph.mem_edgeFinset.mp he)
      linarith
    have hnash_zero : G₁.IsPureNash σ_opt₁ := by
      intro i p'
      have hpc_zero : G₁.playerCost σ_opt₁ i = 0 := by
        unfold playerCost
        apply sum_eq_zero
        intro e he
        have he_fin : e ∈ G₁.graph.edgeFinset := by
          have hedg := (G₁.mem_pathEdgeFinset (σ_opt₁ i) e).mp he
          have hwalk_e :
              ∀ {x y : V} (p : G₁.graph.Walk x y) {e₀ : Sym2 V},
                e₀ ∈ p.edges → e₀ ∈ G₁.graph.edgeFinset := by
            intro x y p; induction p with
            | nil => simp
            | @cons a b c hadj q ih =>
              intro e₀ he₀
              rcases List.mem_cons.mp he₀ with rfl | hq
              · exact G₁.graph.mem_edgeFinset.mpr hadj
              · exact ih hq
          exact hwalk_e (σ_opt₁ i).1 hedg
        have hpos_l := G₁.edgeLoad_pos_of_mem he
        have hz := hno_act e he_fin
        omega
      rw [hpc_zero]
      exact G₁.playerCost_nonneg _ i
    refine G₁.priceOfStability_le_of_isPureNash hnash_zero hC_nn ?_
    rw [hsc_zero, ← hopt_zero, mul_zero]
  · have hcard_pos : 0 < Fintype.card Player := by
      by_contra hnot
      have hemp :
          G₁.graph.edgeFinset.filter (fun e ↦ 0 < G₁.edgeLoad σ_opt₁ e) = ∅ := by
        rw [filter_eq_empty_iff]
        intro e _ hpos_l
        have hle_c : G₁.edgeLoad σ_opt₁ e ≤ Fintype.card Player := card_le_univ _
        omega
      have hsc0 : G₁.socialCost σ_opt₁ = 0 := by unfold socialCost; rw [hemp, sum_empty]
      linarith
    have hE_ne : G₁.graph.edgeFinset.Nonempty := by
      by_contra hnot
      have hemp : G₁.graph.edgeFinset = ∅ := not_nonempty_iff_eq_empty.mp hnot
      have hsc0 : G₁.socialCost σ_opt₁ = 0 := by unfold socialCost; simp [hemp]
      linarith
    let c_min : ℝ := G₁.graph.edgeFinset.inf' hE_ne G₁.cost
    have hc_min_pos : 0 < c_min := by
      obtain ⟨e_min, he_min_mem, he_min_eq⟩ := exists_mem_eq_inf' hE_ne G₁.cost
      change 0 < G₁.graph.edgeFinset.inf' hE_ne G₁.cost
      rw [he_min_eq]
      exact hpos₁ e_min (G₁.graph.mem_edgeFinset.mp he_min_mem)
    let c_scale : ℝ :=
      max (((G₁.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2) / G₁.optSocialCost) (1 / c_min)
    have hc_scale_pos : 0 < c_scale :=
      lt_of_lt_of_le (div_pos zero_lt_one hc_min_pos) (le_max_right _ _)
    let G₂ := G₁.scaleGame c_scale (le_of_lt hc_scale_pos)
    rw [← G₁.priceOfStability_scaleGame_eq hc_scale_pos]
    have hpos₂ : ∀ e ∈ G₂.graph.edgeSet, 0 < G₂.cost e :=
      fun e he ↦ mul_pos hc_scale_pos (hpos₁ e he)
    have hge_one₂ : ∀ e ∈ G₂.graph.edgeFinset, 1 ≤ G₂.cost e := by
      intro e he
      have hc_le : c_min ≤ G₁.cost e := inf'_le G₁.cost he
      have hinv_le : 1 / c_min ≤ c_scale := le_max_right _ _
      calc (1 : ℝ)
          = (1 / c_min) * c_min := by field_simp [ne_of_gt hc_min_pos]
        _ ≤ c_scale * G₁.cost e :=
            mul_le_mul hinv_le hc_le (le_of_lt hc_min_pos) (le_of_lt hc_scale_pos)
        _ = G₂.cost e := rfl
    have hnorm₂ : (G₂.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2 ≤ G₂.optSocialCost := by
      rw [G₁.optSocialCost_scaleGame c_scale (le_of_lt hc_scale_pos)]
      have hmax₁ :
          ((G₁.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2) / G₁.optSocialCost ≤ c_scale :=
        le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_right hmax₁ (le_of_lt hopt_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hopt_pos)] at hmul
      exact hmul
    let σ_opt₂ : G₂.Profile := σ_opt₁
    have hopt₂ : G₂.socialCost σ_opt₂ = G₂.optSocialCost := by
      calc G₂.socialCost σ_opt₂
          = c_scale * G₁.socialCost σ_opt₁ :=
            G₁.socialCost_scaleGame c_scale (le_of_lt hc_scale_pos) σ_opt₂
        _ = c_scale * G₁.optSocialCost := by rw [hopt₁]
        _ = G₂.optSocialCost :=
            (G₁.optSocialCost_scaleGame c_scale (le_of_lt hc_scale_pos)).symm
    obtain ⟨a, Q_left, Q, Q_right, hinj, hsurj, _, _, _, htour₂⟩ :=
      G₂.exists_multicast_terminal_shortcut_tour σ_opt₂ r hopt₂ hmult₁ hcard_pos
    let n := Fintype.card Player
    let c_cyc : ℕ → ℝ := fun j ↦
      if j < n - 1 then G₂.walkCost (Q j)
      else if j = n - 1 then G₂.walkCost Q_right + G₂.walkCost Q_left
      else 0
    let c_step : ℕ → ℝ := fun s ↦ if s < n then c_cyc s else c_cyc (s - n)
    have hwalk_one_of_pos :
        ∀ {x y : V} (w : G₂.graph.Walk x y), 0 < G₂.walkCost w → 1 ≤ G₂.walkCost w := by
      intro x y w hw_pos
      cases w with
      | nil => rw [G₂.walkCost_nil] at hw_pos; exact False.elim (lt_irrefl 0 hw_pos)
      | cons hadj rest =>
        have hc : Walk.cons hadj rest = (Walk.cons hadj Walk.nil).append rest := rfl
        rw [hc, G₂.walkCost_append]
        have h1 : 1 ≤ G₂.walkCost (Walk.cons hadj Walk.nil) := by
          unfold walkCost
          simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          exact hge_one₂ _ (G₂.graph.mem_edgeFinset.mpr hadj)
        linarith [G₂.walkCost_nonneg rest]
    have hc_cyc_nn : ∀ j : ℕ, 0 ≤ c_cyc j := by
      intro j; dsimp only [c_cyc]
      split_ifs
      · exact G₂.walkCost_nonneg _
      · exact add_nonneg (G₂.walkCost_nonneg _) (G₂.walkCost_nonneg _)
      · exact le_rfl
    have hc_cyc_one : ∀ j : ℕ, 0 < c_cyc j → 1 ≤ c_cyc j := by
      intro j hpos_j; dsimp only [c_cyc] at hpos_j ⊢
      split_ifs at hpos_j ⊢
      · exact hwalk_one_of_pos (Q j) hpos_j
      · have hQr_nn := G₂.walkCost_nonneg Q_right
        have hQl_nn := G₂.walkCost_nonneg Q_left
        by_cases hr_pos : 0 < G₂.walkCost Q_right
        · linarith [hwalk_one_of_pos Q_right hr_pos]
        · linarith [hwalk_one_of_pos Q_left (by linarith)]
      · exact False.elim (lt_irrefl 0 hpos_j)
    have hc_step_nn : ∀ s < 2 * n, 0 ≤ c_step s := by
      intro s _; dsimp only [c_step]; split_ifs <;> exact hc_cyc_nn _
    have hc_step_one : ∀ s < 2 * n, 0 < c_step s → 1 ≤ c_step s := by
      intro s _ hps; dsimp only [c_step] at hps ⊢
      split_ifs at hps ⊢ <;> exact hc_cyc_one _ hps
    have hcyc_sum : (∑ j ∈ range n, c_cyc j) ≤ 2 * G₂.optSocialCost := by
      have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hcard_pos
      rw [← hn_eq, sum_range_succ]
      have h1 :
          (∑ j ∈ range (n - 1), c_cyc j) = ∑ j ∈ range (n - 1), G₂.walkCost (Q j) := by
        refine sum_congr rfl fun j hj ↦ ?_
        have hlt := mem_range.mp hj
        dsimp only [c_cyc]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]
      have h2 : c_cyc (n - 1) = G₂.walkCost Q_right + G₂.walkCost Q_left := by
        dsimp only [c_cyc]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((lt_irrefl _) h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
      rw [h1, h2]
      linarith
    have hstep_sum : (∑ s ∈ range (2 * n), c_step s) ≤ 4 * G₂.optSocialCost := by
      rw [two_mul n, sum_range_add]
      have hfirst : (∑ s ∈ range n, c_step s) = ∑ j ∈ range n, c_cyc j := by
        refine sum_congr rfl fun s hs ↦ ?_
        have hlt := mem_range.mp hs
        dsimp only [c_step]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]
      have hsecond : (∑ x ∈ range n, c_step (n + x)) = ∑ j ∈ range n, c_cyc j := by
        refine sum_congr rfl fun x _ ↦ ?_
        have hnot : ¬ (n + x < n) := by omega
        dsimp only [c_step]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), Nat.add_sub_cancel_left]
      rw [hfirst, hsecond]
      linarith
    obtain ⟨σ_star, hnash₂, hpot₂, hball₂⟩ :=
      hsched G₂ r hmult₁ hcard_pos hpos₂ hge_one₂ hnorm₂ σ_opt₂ hopt₂ a hinj hsurj
        c_step hc_step_nn hc_step_one hstep_sum
    let m := 2 * n
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    let pos : Player → ℕ := fun p ↦ if hp : ∃ j < n, a j = p then hp.choose else 0
    have hpos_le₂ : ∀ i : Player, pos i ≤ m := by
      intro i; dsimp only [pos]
      split_ifs with hp
      · have hlt := hp.choose_spec.1; omega
      · omega
    have href_one₂ : ∀ s ∈ Ref, 1 ≤ c_step s := by
      intro s hs
      rcases mem_filter.mp hs with ⟨hr, hps⟩
      exact hc_step_one s (mem_range.mp hr) hps
    have href_sum₂ : (∑ s ∈ Ref, c_step s) ≤ 4 * G₂.optSocialCost := by
      have hle_all : (∑ s ∈ Ref, c_step s) ≤ ∑ s ∈ range m, c_step s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun s hs _ ↦ hc_step_nn s (mem_range.mp hs))
      exact hle_all.trans hstep_sum
    have hsc₂ :=
      G₂.multicast_posCost_socialCost_le_of_external_highLoad_crowding hpos₂ r hmult₁ hcard_pos
        hnorm₂ hopt₂ hnash₂ hpot₂ m Ref c_step href_one₂ href_sum₂ pos hpos_le₂
        C_wrap hC_wrap_nn M₀ hball₂
    exact G₂.priceOfStability_le_of_isPureNash hnash₂ hC_nn hsc₂

end RefinedMasterReduction

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
