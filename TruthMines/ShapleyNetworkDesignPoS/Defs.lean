import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Undirected Shapley Network Design Games and Rosenthal's Potential

Standard game-theoretic formulation of undirected Shapley network design games
(Anshelevich, Dasgupta, Kleinberg, Tardos, Wexler, and Roughgarden, *FOCS* 2004 /
*SIAM J. Comput.* 38(4):1602–1623, 2008; Bilò, Caragiannis, Fanelli, and Monaco,
*Theory of Computing Systems* 52(4):668–686, 2013):

* `ShapleyNetworkGame V Player`: finite undirected simple graph `graph : SimpleGraph V` with
  nonnegative edge costs `cost : Sym2 V → ℝ` and finite player set `Player` with reachable
  terminal pairs `(src i, dst i)`.
* `Profile`: each player `i` chooses a simple path `graph.Path (src i) (dst i)`.
* `edgeLoad`, `playerCost`, `socialCost`, `IsPureNash`: Shapley fair cost sharing where the cost
  of each used edge is split equally among the players whose paths contain it.
* `exists_isPureNash`: existence of pure Nash equilibria via Rosenthal's exact potential function.
* `optSocialCost`, `bestNashSocialCost`, `priceOfStability`: the ratio between the minimum social
  cost over all pure Nash equilibria and the minimum social cost over all strategy profiles.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph

/-- Every simple path in a finite simple graph is uniquely determined by its bounded-length
duplicate-free `support` list, so `G.Path u v` is finite. -/
lemma path_finite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) := by
  have hinj : Function.Injective
      (fun (p : G.Path u v) (k : Fin (Fintype.card V + 1)) ↦ p.1.support[k.1]?) := by
    intro p q hpq
    have hsup : p.1.support = q.1.support := by
      apply List.ext_getElem?
      intro n
      by_cases hn : n < Fintype.card V + 1
      · exact congrFun hpq ⟨n, hn⟩
      · have hplen : p.1.support.length ≤ Fintype.card V := by
          have hlt := p.2.length_lt
          rw [Walk.length_support]
          omega
        have hqlen : q.1.support.length ≤ Fintype.card V := by
          have hlt := q.2.length_lt
          rw [Walk.length_support]
          omega
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact Subtype.ext (Walk.ext_support hsup)
  exact Finite.of_injective _ hinj

/-- An undirected Shapley network design game on a finite simple graph `graph : SimpleGraph V`
with nonnegative edge costs and reachable terminal pairs `(src i, dst i)` for each player `i`. -/
structure ShapleyNetworkGame (V Player : Type*) [Fintype V] [DecidableEq V]
    [Fintype Player] [DecidableEq Player] where
  graph : SimpleGraph V
  cost : Sym2 V → ℝ
  cost_nonneg : ∀ e, 0 ≤ cost e
  src : Player → V
  dst : Player → V
  reachable : ∀ i, graph.Reachable (src i) (dst i)

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- A pure strategy profile assigns to each player `i` a simple path from `src i` to `dst i`. -/
abbrev Profile : Type _ := ∀ i : Player, G.graph.Path (G.src i) (G.dst i)

instance profile_nonempty : Nonempty G.Profile := by
  classical
  exact ⟨fun i ↦ ⟨(G.reachable i).exists_isPath.choose, (G.reachable i).exists_isPath.choose_spec⟩⟩

instance profile_finite : Finite G.Profile := by
  have : ∀ i : Player, Finite (G.graph.Path (G.src i) (G.dst i)) :=
    fun i ↦ path_finite G.graph (G.src i) (G.dst i)
  exact Pi.finite

/-- Set of edges traversed by a path `p`, as a `Finset`. -/
def pathEdgeFinset {u v : V} (p : G.graph.Path u v) : Finset (Sym2 V) :=
  p.1.edges.toFinset

lemma mem_pathEdgeFinset {u v : V} (p : G.graph.Path u v) (e : Sym2 V) :
    e ∈ G.pathEdgeFinset p ↔ e ∈ p.1.edges :=
  List.mem_toFinset

lemma pathEdgeFinset_subset_edgeFinset [DecidableRel G.graph.Adj]
    {u v : V} (p : G.graph.Path u v) :
    G.pathEdgeFinset p ⊆ G.graph.edgeFinset := by
  intro e he
  rw [mem_edgeFinset]
  exact Walk.edges_subset_edgeSet p.1 ((G.mem_pathEdgeFinset p e).mp he)

/-- Number of players using edge `e` under strategy profile `σ`. -/
def edgeLoad (σ : G.Profile) (e : Sym2 V) : ℕ :=
  (univ.filter fun i : Player ↦ e ∈ G.pathEdgeFinset (σ i)).card

lemma edgeLoad_pos_of_mem {σ : G.Profile} {i : Player} {e : Sym2 V}
    (he : e ∈ G.pathEdgeFinset (σ i)) :
    0 < G.edgeLoad σ e :=
  Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, he⟩⟩

/-- Under Shapley fair cost sharing, player `i` pays `∑_{e ∈ σ_i} cost(e) / edgeLoad(σ, e)`. -/
noncomputable def playerCost (σ : G.Profile) (i : Player) : ℝ :=
  ∑ e ∈ G.pathEdgeFinset (σ i), G.cost e / (G.edgeLoad σ e : ℝ)

/-- Total cost of all edges used by at least one player under `σ`. -/
noncomputable def socialCost (σ : G.Profile) : ℝ := by
  classical
  exact ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e), G.cost e

lemma socialCost_nonneg (σ : G.Profile) : 0 ≤ G.socialCost σ := by
  classical
  unfold socialCost
  exact sum_nonneg fun e _ ↦ G.cost_nonneg e

/-- A profile `σ` is a pure Nash equilibrium if no player can strictly reduce their payment by
unilaterally deviating to another simple path between their terminals. -/
def IsPureNash (σ : G.Profile) : Prop :=
  ∀ (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)),
    G.playerCost σ i ≤ G.playerCost (Function.update σ i p') i

/-- `n`-th harmonic number `H_n = ∑_{r=1}^n 1/r`. -/
noncomputable def harmonicSum : ℕ → ℝ
  | 0 => 0
  | n + 1 => harmonicSum n + 1 / ((n + 1 : ℕ) : ℝ)

lemma harmonicSum_succ_sub (m : ℕ) :
    harmonicSum (m + 1) - harmonicSum m = 1 / ((m + 1 : ℕ) : ℝ) := by
  simp [harmonicSum]

/-- Rosenthal's exact potential `Φ(σ) = ∑_{e ∈ E(G)} cost(e) · H_{edgeLoad(σ, e)}`. -/
noncomputable def rosenthalPotential (σ : G.Profile) : ℝ := by
  classical
  exact ∑ e ∈ G.graph.edgeFinset, G.cost e * harmonicSum (G.edgeLoad σ e)

/-- Load of edge `e` among players other than `i`. -/
def edgeLoadOther (σ : G.Profile) (i : Player) (e : Sym2 V) : ℕ :=
  ((univ.erase i).filter fun j : Player ↦ e ∈ G.pathEdgeFinset (σ j)).card

lemma edgeLoad_eq_edgeLoadOther_add (σ : G.Profile) (i : Player) (e : Sym2 V) :
    G.edgeLoad σ e =
      G.edgeLoadOther σ i e + (if e ∈ G.pathEdgeFinset (σ i) then 1 else 0) := by
  unfold edgeLoad edgeLoadOther
  have huniv : (univ : Finset Player) = insert i (univ.erase i) :=
    (insert_erase (mem_univ i)).symm
  conv_lhs => rw [huniv, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma edgeLoadOther_update (σ : G.Profile) (i : Player)
    (p' : G.graph.Path (G.src i) (G.dst i)) (e : Sym2 V) :
    G.edgeLoadOther (Function.update σ i p') i e = G.edgeLoadOther σ i e := by
  unfold edgeLoadOther
  congr 1
  apply filter_congr
  intro j hj
  have hne : j ≠ i := ne_of_mem_erase hj
  simp [Function.update, hne]

/-- Exact potential identity: unilateral change in `rosenthalPotential` equals the deviating
player's change in `playerCost`. -/
theorem rosenthalPotential_update_sub (σ : G.Profile) (i : Player)
    (p' : G.graph.Path (G.src i) (G.dst i)) :
    G.rosenthalPotential (Function.update σ i p') - G.rosenthalPotential σ =
      G.playerCost (Function.update σ i p') i - G.playerCost σ i := by
  classical
  let σ' := Function.update σ i p'
  unfold rosenthalPotential playerCost
  have hsub_σ : G.pathEdgeFinset (σ i) ⊆ G.graph.edgeFinset :=
    G.pathEdgeFinset_subset_edgeFinset (σ i)
  have hsub_p' : G.pathEdgeFinset (σ' i) ⊆ G.graph.edgeFinset :=
    G.pathEdgeFinset_subset_edgeFinset (σ' i)
  have hL :
      (∑ e ∈ G.pathEdgeFinset (σ' i), G.cost e / (G.edgeLoad σ' e : ℝ)) =
        ∑ e ∈ G.graph.edgeFinset,
          if e ∈ G.pathEdgeFinset (σ' i) then G.cost e / (G.edgeLoad σ' e : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub_p']
  have hR :
      (∑ e ∈ G.pathEdgeFinset (σ i), G.cost e / (G.edgeLoad σ e : ℝ)) =
        ∑ e ∈ G.graph.edgeFinset,
          if e ∈ G.pathEdgeFinset (σ i) then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub_σ]
  rw [hL, hR, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e
  have h2 := G.edgeLoad_eq_edgeLoadOther_add σ i e
  have hoth : G.edgeLoadOther σ' i e = G.edgeLoadOther σ i e :=
    G.edgeLoadOther_update σ i p' e
  rw [hoth] at h1
  set m := G.edgeLoadOther σ i e
  by_cases hp' : e ∈ G.pathEdgeFinset (σ' i) <;> by_cases hσ : e ∈ G.pathEdgeFinset (σ i)
  · simp only [hp', hσ, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2]
    ring
  · simp only [hp', hσ, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2, add_zero]
    have hs := harmonicSum_succ_sub m
    push_cast at hs ⊢
    calc G.cost e * harmonicSum (m + 1) - G.cost e * harmonicSum m
        = G.cost e * (harmonicSum (m + 1) - harmonicSum m) := by ring
      _ = G.cost e * (1 / ((m : ℝ) + 1)) := by rw [hs]
      _ = G.cost e / ((m : ℝ) + 1) - 0 := by ring
  · simp only [hp', hσ, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2, add_zero]
    have hs := harmonicSum_succ_sub m
    push_cast at hs ⊢
    calc G.cost e * harmonicSum m - G.cost e * harmonicSum (m + 1)
        = -(G.cost e * (harmonicSum (m + 1) - harmonicSum m)) := by ring
      _ = -(G.cost e * (1 / ((m : ℝ) + 1))) := by rw [hs]
      _ = 0 - G.cost e / ((m : ℝ) + 1) := by ring
  · simp only [hp', hσ, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2]
    ring

/-- Every finite undirected Shapley network design game possesses at least one pure Nash
equilibrium (attained at any global minimizer of `rosenthalPotential`). -/
theorem exists_isPureNash : ∃ σ : G.Profile, G.IsPureNash σ := by
  classical
  let _ : Fintype G.Profile := Fintype.ofFinite G.Profile
  obtain ⟨σ₀, _, hmin⟩ :=
    exists_min_image (univ : Finset G.Profile) G.rosenthalPotential univ_nonempty
  refine ⟨σ₀, fun i p' ↦ ?_⟩
  have hle : G.rosenthalPotential σ₀ ≤ G.rosenthalPotential (Function.update σ₀ i p') :=
    hmin (Function.update σ₀ i p') (mem_univ _)
  have hpot := G.rosenthalPotential_update_sub σ₀ i p'
  linarith

/-- Minimum social cost over all feasible strategy profiles. -/
noncomputable def optSocialCost : ℝ :=
  sInf (Set.range G.socialCost)

/-- Minimum social cost over all pure Nash equilibria. -/
noncomputable def bestNashSocialCost : ℝ :=
  sInf (G.socialCost '' {σ : G.Profile | G.IsPureNash σ})

/-- The price of stability `PoS(G) = bestNashSocialCost(G) / optSocialCost(G)`. -/
noncomputable def priceOfStability : ℝ :=
  G.bestNashSocialCost / G.optSocialCost

lemma optSocialCost_le (σ : G.Profile) : G.optSocialCost ≤ G.socialCost σ := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨τ, rfl⟩; exact G.socialCost_nonneg τ⟩
  · exact ⟨σ, rfl⟩

lemma exists_optSocialCost_eq : ∃ σ : G.Profile, G.socialCost σ = G.optSocialCost := by
  classical
  let _ : Fintype G.Profile := Fintype.ofFinite G.Profile
  obtain ⟨σ₀, _, hmin⟩ :=
    exists_min_image (univ : Finset G.Profile) G.socialCost univ_nonempty
  refine ⟨σ₀, le_antisymm ?_ (G.optSocialCost_le σ₀)⟩
  apply le_csInf (Set.range_nonempty G.socialCost)
  rintro _ ⟨τ, rfl⟩
  exact hmin τ (mem_univ τ)

lemma le_bestNashSocialCost {B : ℝ} (hB : ∀ σ : G.Profile, G.IsPureNash σ → B ≤ G.socialCost σ) :
    B ≤ G.bestNashSocialCost := by
  obtain ⟨σ₀, h₀⟩ := G.exists_isPureNash
  have hne : (G.socialCost '' {σ : G.Profile | G.IsPureNash σ}).Nonempty :=
    ⟨G.socialCost σ₀, σ₀, h₀, rfl⟩
  apply le_csInf hne
  rintro _ ⟨τ, hτ, rfl⟩
  exact hB τ hτ

/-- Lower-bound certificate for `priceOfStability`: if every profile has positive social cost,
some feasible profile has social cost at most `C_opt > 0`, and every pure Nash equilibrium has
social cost at least `C_ne`, then `C_ne / C_opt ≤ G.priceOfStability`. -/
theorem div_le_priceOfStability
    {C_ne C_opt : ℝ}
    (hpos : ∀ σ : G.Profile, 0 < G.socialCost σ)
    (hopt : ∃ σ_opt : G.Profile, G.socialCost σ_opt ≤ C_opt)
    (hne : ∀ σ_ne : G.Profile, G.IsPureNash σ_ne → C_ne ≤ G.socialCost σ_ne)
    (hCne : 0 ≤ C_ne) :
    C_ne / C_opt ≤ G.priceOfStability := by
  obtain ⟨σ_min, hmin_eq⟩ := G.exists_optSocialCost_eq
  have hopt_pos : 0 < G.optSocialCost := by
    rw [← hmin_eq]
    exact hpos σ_min
  obtain ⟨σ_opt, hσ_opt⟩ := hopt
  have hopt_le : G.optSocialCost ≤ C_opt := (G.optSocialCost_le σ_opt).trans hσ_opt
  have hCopt_pos : 0 < C_opt := hopt_pos.trans_le hopt_le
  have hbest_ge : C_ne ≤ G.bestNashSocialCost := G.le_bestNashSocialCost hne
  unfold priceOfStability
  calc C_ne / C_opt
      ≤ C_ne / G.optSocialCost :=
        div_le_div_of_nonneg_left hCne hopt_pos hopt_le
    _ ≤ G.bestNashSocialCost / G.optSocialCost :=
        div_le_div_of_nonneg_right hbest_ge hopt_pos.le

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
