import TruthMines.ShapleyNetworkDesignPoS.Defs

/-!
# Payment Conservation and Optimal-Forest Cost-Cutoff Subgame Pruning

Structural reductions for non-global equilibrium selection in general multi-source undirected
Shapley network design games (`ShapleyNetworkGame`), building directly on
`TruthMines.ShapleyNetworkDesignPoS.Defs`:

1. **Exact Payment Conservation (`sum_playerCost_eq_socialCost`)**: In every strategy profile `σ`,
   the sum of all players' Shapley payments equals `G.socialCost σ`, and each player's solo path
   cost along `σ i` is bounded by `G.socialCost σ`.
2. **Multi-Source Cost-Cutoff Subgame Lifting (`isPureNash_liftProfile_of_cost_cutoff`)**: Let
   `H ≤ G.graph` contain all edges of a reference profile `σ₀` (such as an optimal Steiner forest
   or Steiner tree) and assume every deleted edge `e ∈ E(G) \ E(H)` has cost at least
   `∑_{e' ∈ σ₀(i)} cost(e')` for all `i` (in particular, `≥ G.socialCost σ₀`). Then *every* pure
   Nash equilibrium of the restricted game on `H` lifts directly to a pure Nash equilibrium of the
   full game `G` with identical player payments and identical social cost.
3. **Canonical `OPT`-Pruned Subgame (`optCutoffGame`, `priceOfStability_le_optCutoffGame`)**:
   Deleting all edges outside `supp(σ_opt)` of cost `≥ G.optSocialCost` preserves `optSocialCost`
   and cannot decrease `priceOfStability`, confining every pure Nash equilibrium of the pruned game
   to `supp(σ_opt) ∪ {e ∈ E(G) | cost(e) < OPT}`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-! ## 1. Payment Conservation and Solo Path Cost Bounds -/

/-- Exact payment conservation under Shapley fair cost sharing: the sum of individual player
payments equals total social cost. -/
theorem sum_playerCost_eq_socialCost (σ : G.Profile) :
    ∑ i : Player, G.playerCost σ i = G.socialCost σ := by
  classical
  unfold ShapleyNetworkGame.playerCost ShapleyNetworkGame.socialCost
  have hrewrite :
      ∀ i : Player,
        (∑ e ∈ G.pathEdgeFinset (σ i), G.cost e / (G.edgeLoad σ e : ℝ)) =
          ∑ e ∈ G.graph.edgeFinset,
            if e ∈ G.pathEdgeFinset (σ i) then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro i
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ i))]
  simp_rw [hrewrite]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  have hcard :
      (∑ _i ∈ univ.filter (fun i : Player ↦ e ∈ G.pathEdgeFinset (σ i)),
          G.cost e / (G.edgeLoad σ e : ℝ)) =
        (G.edgeLoad σ e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ)) := by
    rw [sum_const, nsmul_eq_mul]
    rfl
  rw [hcard]
  by_cases hpos : 0 < G.edgeLoad σ e
  · simp only [hpos, ↓reduceIte]
    have hne : (G.edgeLoad σ e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    exact mul_div_cancel₀ (G.cost e) hne
  · simp only [hpos, ↓reduceIte]
    have hzero : G.edgeLoad σ e = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hzero]

/-- Each player's Shapley payment is at most the unshared solo cost of their own path. -/
lemma playerCost_le_sum_cost (σ : G.Profile) (i : Player) :
    G.playerCost σ i ≤ ∑ e ∈ G.pathEdgeFinset (σ i), G.cost e := by
  unfold ShapleyNetworkGame.playerCost
  apply sum_le_sum
  intro e he
  have h1 : (1 : ℝ) ≤ (G.edgeLoad σ e : ℝ) :=
    Nat.one_le_cast.mpr (G.edgeLoad_pos_of_mem he)
  exact div_le_self (G.cost_nonneg e) h1

/-- The solo cost of any player's path under `σ` is at most `G.socialCost σ`. -/
lemma sum_path_cost_le_socialCost (σ : G.Profile) (i : Player) :
    ∑ e ∈ G.pathEdgeFinset (σ i), G.cost e ≤ G.socialCost σ := by
  classical
  unfold ShapleyNetworkGame.socialCost
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact mem_filter.mpr
      ⟨G.pathEdgeFinset_subset_edgeFinset (σ i) he, G.edgeLoad_pos_of_mem he⟩
  · intro e _ _
    exact G.cost_nonneg e

/-- Every player's payment under `σ` is at most `G.socialCost σ`. -/
lemma playerCost_le_socialCost (σ : G.Profile) (i : Player) :
    G.playerCost σ i ≤ G.socialCost σ :=
  (G.playerCost_le_sum_cost σ i).trans (G.sum_path_cost_le_socialCost σ i)

/-! ## 2. Subgame Restriction and Cost-Cutoff Pure Nash Equilibrium Lifting -/

/-- Restrict a `ShapleyNetworkGame` to a subgraph `H` in which every player's terminal pair remains
reachable. -/
abbrev restrictGame (H : SimpleGraph V) (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i)) :
    ShapleyNetworkGame V Player where
  graph := H
  cost := G.cost
  cost_nonneg := G.cost_nonneg
  src := G.src
  dst := G.dst
  reachable := hreach

private lemma walk_mapLe_edges {H : SimpleGraph V} (hH : H ≤ G.graph) {u v : V} (w : H.Walk u v) :
    (w.mapLe hH).edges = w.edges := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [Walk.mapLe, Walk.map, Walk.edges_cons]
    exact congrArg _ ih

private lemma walk_transfer_edges (H : SimpleGraph V) {u v : V} (w : G.graph.Walk u v)
    (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet) :
    (w.transfer H hw).edges = w.edges := by
  induction w with
  | nil => rfl
  | cons _ rest ih =>
    dsimp only [Walk.transfer, Walk.edges_cons]
    exact congrArg _ (ih fun e he ↦ hw e (List.mem_cons_of_mem _ he))

private lemma walk_mapLe_transfer {H : SimpleGraph V} (hH : H ≤ G.graph) {u v : V}
    (w : G.graph.Walk u v) (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet) :
    (w.transfer H hw).mapLe hH = w := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [Walk.transfer, Walk.mapLe, Walk.map]
    exact congrArg _ (ih _)

/-- Lift a simple path from `H ≤ G.graph` into `G.graph`. -/
def liftPath {H : SimpleGraph V} (hH : H ≤ G.graph) {u v : V} (p : H.Path u v) :
    G.graph.Path u v :=
  ⟨p.1.mapLe hH, p.2.mapLe hH⟩

/-- Lift a strategy profile from `G.restrictGame H hreach` to `G`. -/
def liftProfile {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ : (G.restrictGame H hreach).Profile) : G.Profile :=
  fun i ↦ G.liftPath hH (σ i)

/-- Restrict a simple path whose edges all lie in `H.edgeSet` to `H`. -/
def restrictPath (H : SimpleGraph V) {u v : V} (p : G.graph.Path u v)
    (hp : ∀ e ∈ p.1.edges, e ∈ H.edgeSet) : H.Path u v :=
  ⟨p.1.transfer H hp, p.2.transfer hp⟩

/-- Restrict a strategy profile whose edges all lie in `H.edgeSet` to `G.restrictGame H hreach`. -/
def restrictProfile (H : SimpleGraph V) (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ : G.Profile) (hσ : ∀ i : Player, ∀ e ∈ (σ i).1.edges, e ∈ H.edgeSet) :
    (G.restrictGame H hreach).Profile :=
  fun i ↦ G.restrictPath H (σ i) (hσ i)

lemma liftPath_restrictPath {H : SimpleGraph V} (hH : H ≤ G.graph) {u v : V}
    (p : G.graph.Path u v) (hp : ∀ e ∈ p.1.edges, e ∈ H.edgeSet) :
    G.liftPath hH (G.restrictPath H p hp) = p :=
  Subtype.ext (G.walk_mapLe_transfer hH p.1 hp)

lemma pathEdgeFinset_liftPath {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i)) {u v : V} (p : H.Path u v) :
    G.pathEdgeFinset (G.liftPath hH p) = (G.restrictGame H hreach).pathEdgeFinset p := by
  unfold ShapleyNetworkGame.pathEdgeFinset liftPath
  dsimp only
  rw [G.walk_mapLe_edges hH p.1]

lemma pathEdgeFinset_restrictPath (H : SimpleGraph V)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i)) {u v : V}
    (p : G.graph.Path u v) (hp : ∀ e ∈ p.1.edges, e ∈ H.edgeSet) :
    (G.restrictGame H hreach).pathEdgeFinset (G.restrictPath H p hp) = G.pathEdgeFinset p := by
  unfold ShapleyNetworkGame.pathEdgeFinset restrictPath
  dsimp only
  rw [G.walk_transfer_edges H p.1 hp]

lemma edgeLoad_liftProfile {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ : (G.restrictGame H hreach).Profile) (e : Sym2 V) :
    G.edgeLoad (G.liftProfile hH hreach σ) e = (G.restrictGame H hreach).edgeLoad σ e := by
  unfold ShapleyNetworkGame.edgeLoad liftProfile
  congr 1
  apply filter_congr
  intro i _
  rw [G.pathEdgeFinset_liftPath hH hreach (σ i)]

lemma playerCost_liftProfile {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ : (G.restrictGame H hreach).Profile) (i : Player) :
    G.playerCost (G.liftProfile hH hreach σ) i = (G.restrictGame H hreach).playerCost σ i := by
  unfold ShapleyNetworkGame.playerCost
  have hpath : G.pathEdgeFinset (G.liftProfile hH hreach σ i) =
      (G.restrictGame H hreach).pathEdgeFinset (σ i) :=
    G.pathEdgeFinset_liftPath hH hreach (σ i)
  rw [hpath]
  apply sum_congr rfl
  intro e _
  rw [G.edgeLoad_liftProfile hH hreach σ e]

lemma socialCost_liftProfile {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ : (G.restrictGame H hreach).Profile) :
    G.socialCost (G.liftProfile hH hreach σ) = (G.restrictGame H hreach).socialCost σ := by
  rw [← G.sum_playerCost_eq_socialCost, ← (G.restrictGame H hreach).sum_playerCost_eq_socialCost]
  apply sum_congr rfl
  intro i _
  exact G.playerCost_liftProfile hH hreach σ i

lemma liftProfile_restrictProfile {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ : G.Profile) (hσ : ∀ i : Player, ∀ e ∈ (σ i).1.edges, e ∈ H.edgeSet) :
    G.liftProfile hH hreach (G.restrictProfile H hreach σ hσ) = σ := by
  funext i
  exact G.liftPath_restrictPath hH (σ i) (hσ i)

lemma socialCost_restrictProfile {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ : G.Profile) (hσ : ∀ i : Player, ∀ e ∈ (σ i).1.edges, e ∈ H.edgeSet) :
    (G.restrictGame H hreach).socialCost (G.restrictProfile H hreach σ hσ) = G.socialCost σ := by
  rw [← G.socialCost_liftProfile hH hreach, G.liftProfile_restrictProfile hH hreach σ hσ]

/-- **Multi-Source Cost-Cutoff Subgame Equilibrium Lifting**:
If `H ≤ G.graph` contains all edges of a reference profile `σ₀` and every edge `e ∈ E(G) \ E(H)`
costs at least `∑_{e' ∈ σ₀(i)} cost(e')` for every player `i`, then every pure Nash equilibrium `σ`
of `G.restrictGame H hreach` lifts to a pure Nash equilibrium of `G` in which each player `i` pays
at most `∑_{e' ∈ σ₀(i)} cost(e')`. -/
theorem isPureNash_liftProfile_of_cost_cutoff
    {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ₀ : G.Profile)
    (hσ₀ : ∀ i : Player, ∀ e ∈ (σ₀ i).1.edges, e ∈ H.edgeSet)
    (hcut : ∀ e ∈ G.graph.edgeSet, e ∉ H.edgeSet →
      ∀ i : Player, (∑ e' ∈ G.pathEdgeFinset (σ₀ i), G.cost e') ≤ G.cost e)
    {σ : (G.restrictGame H hreach).Profile}
    (hNash : (G.restrictGame H hreach).IsPureNash σ) :
    G.IsPureNash (G.liftProfile hH hreach σ) ∧
      ∀ i : Player,
        G.playerCost (G.liftProfile hH hreach σ) i ≤
          ∑ e' ∈ G.pathEdgeFinset (σ₀ i), G.cost e' := by
  let GH := G.restrictGame H hreach
  let σG := G.liftProfile hH hreach σ
  have hpay_le : ∀ i : Player,
      G.playerCost σG i ≤ ∑ e' ∈ G.pathEdgeFinset (σ₀ i), G.cost e' := by
    intro i
    let p₀_i : H.Path (G.src i) (G.dst i) := G.restrictPath H (σ₀ i) (hσ₀ i)
    calc G.playerCost σG i
        = GH.playerCost σ i := G.playerCost_liftProfile hH hreach σ i
      _ ≤ GH.playerCost (Function.update σ i p₀_i) i := hNash i p₀_i
      _ ≤ ∑ e' ∈ GH.pathEdgeFinset (Function.update σ i p₀_i i), GH.cost e' :=
          GH.playerCost_le_sum_cost (Function.update σ i p₀_i) i
      _ = ∑ e' ∈ G.pathEdgeFinset (σ₀ i), G.cost e' := by
          rw [Function.update_self, G.pathEdgeFinset_restrictPath H hreach (σ₀ i) (hσ₀ i)]
  refine ⟨fun i p' ↦ ?_, hpay_le⟩
  by_cases hp'H : ∀ e ∈ p'.1.edges, e ∈ H.edgeSet
  · let p'_H : H.Path (G.src i) (G.dst i) := G.restrictPath H p' hp'H
    have hupd_eq : Function.update σG i p' = G.liftProfile hH hreach (Function.update σ i p'_H) := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp only [liftProfile, Function.update_self]
        exact (G.liftPath_restrictPath hH p' hp'H).symm
      · simp [σG, liftProfile, Function.update, hji]
    rw [hupd_eq, G.playerCost_liftProfile hH hreach, G.playerCost_liftProfile hH hreach]
    exact hNash i p'_H
  · push Not at hp'H
    rcases hp'H with ⟨e₀, he₀_edges, he₀_notH⟩
    have he₀_G : e₀ ∈ G.graph.edgeSet := Walk.edges_subset_edgeSet p'.1 he₀_edges
    have he₀_p' : e₀ ∈ G.pathEdgeFinset p' := (G.mem_pathEdgeFinset p' e₀).mpr he₀_edges
    let σ' := Function.update σG i p'
    have hσ'i : σ' i = p' := Function.update_self i p' σG
    have hnot_σG : ∀ j : Player, e₀ ∉ G.pathEdgeFinset (σG j) := by
      intro j hj
      dsimp only [σG, liftProfile] at hj
      rw [G.pathEdgeFinset_liftPath hH hreach (σ j)] at hj
      have heH : e₀ ∈ H.edgeSet :=
        Walk.edges_subset_edgeSet (σ j).1 ((GH.mem_pathEdgeFinset (σ j) e₀).mp hj)
      exact he₀_notH heH
    have hoth_zero : G.edgeLoadOther σG i e₀ = 0 := by
      unfold ShapleyNetworkGame.edgeLoadOther
      rw [card_eq_zero, filter_eq_empty_iff]
      intro j _
      exact hnot_σG j
    have hload_one : G.edgeLoad σ' e₀ = 1 := by
      have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e₀
      rw [G.edgeLoadOther_update σG i p' e₀, hoth_zero, hσ'i] at h1
      simp [he₀_p'] at h1
      exact h1
    have hcost_le_σ' : G.cost e₀ ≤ G.playerCost σ' i := by
      unfold ShapleyNetworkGame.playerCost
      rw [hσ'i]
      have hsingle :
          G.cost e₀ / (G.edgeLoad σ' e₀ : ℝ) ≤
            ∑ e ∈ G.pathEdgeFinset p', G.cost e / (G.edgeLoad σ' e : ℝ) := by
        apply single_le_sum (fun e _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)) he₀_p'
      rw [hload_one] at hsingle
      simpa using hsingle
    exact (hpay_le i).trans ((hcut e₀ he₀_G he₀_notH i).trans hcost_le_σ')

/-- If `H ≤ G.graph` contains `supp(σ₀)` and every deleted edge `e ∈ E(G) \ E(H)` has cost at least
`G.socialCost σ₀`, then `G.bestNashSocialCost ≤ (G.restrictGame H hreach).bestNashSocialCost`. -/
theorem bestNashSocialCost_le_of_socialCost_cutoff
    {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ₀ : G.Profile)
    (hσ₀ : ∀ i : Player, ∀ e ∈ (σ₀ i).1.edges, e ∈ H.edgeSet)
    (hcut : ∀ e ∈ G.graph.edgeSet, e ∉ H.edgeSet → G.socialCost σ₀ ≤ G.cost e) :
    G.bestNashSocialCost ≤ (G.restrictGame H hreach).bestNashSocialCost := by
  let GH := G.restrictGame H hreach
  apply GH.le_bestNashSocialCost
  intro σ hNash
  have hNashG : G.IsPureNash (G.liftProfile hH hreach σ) :=
    (G.isPureNash_liftProfile_of_cost_cutoff hH hreach σ₀ hσ₀
      (fun e heG heH i ↦ (G.sum_path_cost_le_socialCost σ₀ i).trans (hcut e heG heH)) hNash).1
  rw [← G.socialCost_liftProfile hH hreach σ]
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact G.socialCost_nonneg τ⟩
  · exact ⟨G.liftProfile hH hreach σ, hNashG, rfl⟩

/-- When `σ₀` attains `G.optSocialCost` and `H ≤ G.graph` contains `supp(σ₀)`, the restricted game
on `H` has the exact same optimal social cost as `G`. -/
theorem optSocialCost_restrictGame_eq
    {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ₀ : G.Profile)
    (hσ₀ : ∀ i : Player, ∀ e ∈ (σ₀ i).1.edges, e ∈ H.edgeSet)
    (hopt : G.socialCost σ₀ = G.optSocialCost) :
    (G.restrictGame H hreach).optSocialCost = G.optSocialCost := by
  let GH := G.restrictGame H hreach
  apply le_antisymm
  · calc GH.optSocialCost
        ≤ GH.socialCost (G.restrictProfile H hreach σ₀ hσ₀) := GH.optSocialCost_le _
      _ = G.socialCost σ₀ := G.socialCost_restrictProfile hH hreach σ₀ hσ₀
      _ = G.optSocialCost := hopt
  · obtain ⟨τ, hτ⟩ := GH.exists_optSocialCost_eq
    rw [← hτ, ← G.socialCost_liftProfile hH hreach τ]
    exact G.optSocialCost_le (G.liftProfile hH hreach τ)

/-- Pruning all edges outside an optimal profile `σ₀` of cost `≥ G.optSocialCost` preserves
`optSocialCost` and never decreases `priceOfStability`. -/
theorem priceOfStability_le_of_opt_cutoff
    {H : SimpleGraph V} (hH : H ≤ G.graph)
    (hreach : ∀ i : Player, H.Reachable (G.src i) (G.dst i))
    (σ₀ : G.Profile)
    (hσ₀ : ∀ i : Player, ∀ e ∈ (σ₀ i).1.edges, e ∈ H.edgeSet)
    (hopt : G.socialCost σ₀ = G.optSocialCost)
    (hcut : ∀ e ∈ G.graph.edgeSet, e ∉ H.edgeSet → G.optSocialCost ≤ G.cost e) :
    G.priceOfStability ≤ (G.restrictGame H hreach).priceOfStability := by
  let GH := G.restrictGame H hreach
  have hbest : G.bestNashSocialCost ≤ GH.bestNashSocialCost :=
    G.bestNashSocialCost_le_of_socialCost_cutoff hH hreach σ₀ hσ₀
      (fun e heG heH ↦ hopt.trans_le (hcut e heG heH))
  have hopt_eq : GH.optSocialCost = G.optSocialCost :=
    G.optSocialCost_restrictGame_eq hH hreach σ₀ hσ₀ hopt
  have hopt_nn : 0 ≤ G.optSocialCost := by
    rw [← hopt]
    exact G.socialCost_nonneg σ₀
  unfold ShapleyNetworkGame.priceOfStability
  rw [hopt_eq]
  exact div_le_div_of_nonneg_right hbest hopt_nn

/-! ## 3. Canonical `OPT`-Pruned Subgame -/

/-- Edge set retaining only edges used by `σ₀` together with graph edges of cost strictly below
`G.socialCost σ₀`. -/
def optCutoffEdgeSet (σ₀ : G.Profile) : Set (Sym2 V) :=
  {e ∈ G.graph.edgeSet | (∃ i : Player, e ∈ (σ₀ i).1.edges) ∨ G.cost e < G.socialCost σ₀}

/-- Canonical cost-cutoff subgraph `H(σ₀) ≤ G.graph`. -/
def optCutoffSubgraph (σ₀ : G.Profile) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (G.optCutoffEdgeSet σ₀)

lemma optCutoffSubgraph_le (σ₀ : G.Profile) : G.optCutoffSubgraph σ₀ ≤ G.graph := by
  intro u v hadj
  rw [optCutoffSubgraph, fromEdgeSet_adj] at hadj
  exact (G.graph.mem_edgeSet).mp hadj.1.1

lemma mem_optCutoffSubgraph_of_mem_profile (σ₀ : G.Profile) (i : Player)
    {e : Sym2 V} (he : e ∈ (σ₀ i).1.edges) :
    e ∈ (G.optCutoffSubgraph σ₀).edgeSet := by
  have heG : e ∈ G.graph.edgeSet := Walk.edges_subset_edgeSet (σ₀ i).1 he
  rw [optCutoffSubgraph, edgeSet_fromEdgeSet]
  exact ⟨⟨heG, Or.inl ⟨i, he⟩⟩, G.graph.not_isDiag_of_mem_edgeSet heG⟩

lemma optCutoffSubgraph_reachable (σ₀ : G.Profile) (i : Player) :
    (G.optCutoffSubgraph σ₀).Reachable (G.src i) (G.dst i) :=
  ⟨(σ₀ i).1.transfer (G.optCutoffSubgraph σ₀)
    (fun _ he ↦ G.mem_optCutoffSubgraph_of_mem_profile σ₀ i he)⟩

/-- Canonical pruned game deleting all unused edges of cost `≥ G.socialCost σ₀`. -/
abbrev optCutoffGame (σ₀ : G.Profile) : ShapleyNetworkGame V Player :=
  G.restrictGame (G.optCutoffSubgraph σ₀) (G.optCutoffSubgraph_reachable σ₀)

/-- Every edge of `G.optCutoffGame σ₀` has cost at most `G.socialCost σ₀`, and strictly less than
`G.socialCost σ₀` whenever it is outside `supp(σ₀)`. -/
lemma optCutoffGame_edge_cost_le (σ₀ : G.Profile) {e : Sym2 V}
    (he : e ∈ (G.optCutoffGame σ₀).graph.edgeSet) :
    G.cost e ≤ G.socialCost σ₀ := by
  change e ∈ (G.optCutoffSubgraph σ₀).edgeSet at he
  rw [optCutoffSubgraph, edgeSet_fromEdgeSet] at he
  rcases he.1.2 with ⟨i, hi⟩ | hlt
  · have hfin : e ∈ G.pathEdgeFinset (σ₀ i) := (G.mem_pathEdgeFinset (σ₀ i) e).mpr hi
    have hsingle : G.cost e ≤ ∑ e' ∈ G.pathEdgeFinset (σ₀ i), G.cost e' :=
      single_le_sum (fun e' _ ↦ G.cost_nonneg e') hfin
    exact hsingle.trans (G.sum_path_cost_le_socialCost σ₀ i)
  · exact hlt.le

/-- `G.priceOfStability ≤ (G.optCutoffGame σ₀).priceOfStability` for every optimal profile `σ₀`. -/
theorem priceOfStability_le_optCutoffGame (σ₀ : G.Profile)
    (hopt : G.socialCost σ₀ = G.optSocialCost) :
    G.priceOfStability ≤ (G.optCutoffGame σ₀).priceOfStability := by
  apply G.priceOfStability_le_of_opt_cutoff
    (G.optCutoffSubgraph_le σ₀) (G.optCutoffSubgraph_reachable σ₀) σ₀
    (fun i _ he ↦ G.mem_optCutoffSubgraph_of_mem_profile σ₀ i he) hopt
  intro e heG henotH
  by_contra hlt
  push Not at hlt
  rw [← hopt] at hlt
  apply henotH
  rw [optCutoffSubgraph, edgeSet_fromEdgeSet]
  exact ⟨⟨heG, Or.inr hlt⟩, G.graph.not_isDiag_of_mem_edgeSet heG⟩

/-- Every game `G` admits a pure Nash equilibrium supported entirely inside `G.optCutoffSubgraph σ₀`
(so every used edge outside `supp(σ₀)` has cost strictly below `G.optSocialCost` and every player
pays at most `G.optSocialCost`). -/
theorem exists_isPureNash_supported_in_optCutoff (σ₀ : G.Profile)
    (hopt : G.socialCost σ₀ = G.optSocialCost) :
    ∃ σ_ne : G.Profile,
      G.IsPureNash σ_ne ∧
      (∀ i : Player, G.playerCost σ_ne i ≤ G.optSocialCost) ∧
      (∀ i : Player, ∀ e ∈ G.pathEdgeFinset (σ_ne i),
        (∃ j : Player, e ∈ G.pathEdgeFinset (σ₀ j)) ∨ G.cost e < G.optSocialCost) := by
  obtain ⟨σH, hNashH⟩ := (G.optCutoffGame σ₀).exists_isPureNash
  let hH := G.optCutoffSubgraph_le σ₀
  let hreach := G.optCutoffSubgraph_reachable σ₀
  have hcut : ∀ e ∈ G.graph.edgeSet, e ∉ (G.optCutoffSubgraph σ₀).edgeSet →
      ∀ i : Player, (∑ e' ∈ G.pathEdgeFinset (σ₀ i), G.cost e') ≤ G.cost e := by
    intro e heG henotH i
    have hsoc : G.socialCost σ₀ ≤ G.cost e := by
      by_contra hlt
      push Not at hlt
      apply henotH
      rw [optCutoffSubgraph, edgeSet_fromEdgeSet]
      exact ⟨⟨heG, Or.inr hlt⟩, G.graph.not_isDiag_of_mem_edgeSet heG⟩
    exact (G.sum_path_cost_le_socialCost σ₀ i).trans hsoc
  obtain ⟨hNashG, hpay⟩ :=
    G.isPureNash_liftProfile_of_cost_cutoff hH hreach σ₀
      (fun i _ he ↦ G.mem_optCutoffSubgraph_of_mem_profile σ₀ i he) hcut hNashH
  refine ⟨G.liftProfile hH hreach σH, hNashG, ?_, ?_⟩
  · intro i
    exact (hpay i).trans ((G.sum_path_cost_le_socialCost σ₀ i).trans hopt.le)
  · intro i e he
    dsimp only [liftProfile] at he
    rw [G.pathEdgeFinset_liftPath hH hreach (σH i)] at he
    have heH : e ∈ (G.optCutoffSubgraph σ₀).edgeSet :=
      Walk.edges_subset_edgeSet (σH i).1
        (((G.optCutoffGame σ₀).mem_pathEdgeFinset (σH i) e).mp he)
    rw [optCutoffSubgraph, edgeSet_fromEdgeSet] at heH
    rcases heH.1.2 with ⟨j, hj⟩ | hlt
    · exact Or.inl ⟨j, (G.mem_pathEdgeFinset (σ₀ j) e).mpr hj⟩
    · exact Or.inr (hlt.trans_eq hopt)

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
