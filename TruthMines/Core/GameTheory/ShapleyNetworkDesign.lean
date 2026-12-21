module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Undirected Shapley Network Design Games, Rosenthal's Potential, and Pairwise Properness

Shared game-theoretic foundations for undirected Shapley network design games
(Anshelevich, Dasgupta, Kleinberg, Tardos, Wexler, and Roughgarden, *FOCS* 2004 /
*SIAM J. Comput.* 38(4):1602–1623, 2008; Bilò, Caragiannis, Fanelli, and Monaco,
*Theory of Computing Systems* 52(4):668–686, 2013):

* `ShapleyNetworkGame V Player`: finite undirected simple graph `graph : SimpleGraph V` with
  nonnegative edge costs `cost : Sym2 V → ℝ` and finite player set `Player` with reachable
  terminal pairs `(src i, dst i)`.
* `Profile`: each player `i` chooses a simple path `graph.Path (src i) (dst i)`.
* `edgeLoad`, `playerCost`, `socialCost`, `IsPureNash`: Shapley fair cost sharing where the cost
  of each used edge is split equally among the players whose paths contain it.
* `harmonicSum`, `rosenthalPotential`, `IsRosenthalMinimizer`, `exists_rosenthalMinimizer`,
  `exists_isPureNash`: Rosenthal's exact potential function, basic harmonic-number inequalities,
  the potential-cost sandwich `socialCost σ ≤ rosenthalPotential σ ≤ H_n · socialCost σ`, and
  existence of global potential minimizers and pure Nash equilibria.
* `optSocialCost`, `bestNashSocialCost`, `priceOfStability`: the ratio between the minimum social
  cost over all pure Nash equilibria and the minimum social cost over all strategy profiles.
* `singleEdgePath`, `playerCost_update_singleEdge`: unilateral deviation to a direct edge.
* `nash_pair_isAcyclic`, `nash_subpath_eq`: pairwise acyclicity (properness) and shared-subpath
  uniqueness of pure Nash equilibria under strictly positive edge costs.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.GameTheory

open Finset SimpleGraph

/-- Every simple path in a finite simple graph is finite via Mathlib's
`SimpleGraph.Path.instFintype`. -/
lemma path_finite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) := by
  classical
  exact Finite.of_fintype (G.Path u v)

section Parity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex degree in `SimpleGraph.fromEdgeSet (F : Set (Sym2 V))` written explicitly as a finite
neighbor count. -/
def edgeSetDeg (F : Finset (Sym2 V)) (x : V) : ℕ :=
  (univ.filter fun y : V ↦ s(x, y) ∈ F ∧ x ≠ y).card

lemma fromEdgeSet_degree_eq (F : Finset (Sym2 V)) (x : V)
    [DecidableRel (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Adj] :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree x = edgeSetDeg F x := by
  unfold edgeSetDeg
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [mem_neighborFinset, fromEdgeSet_adj]

/-- `edgeSetDeg F x` counts the non-diagonal edges in `F` incident to `x`, via Mathlib's
`card_incidenceFinset_eq_degree` and `incidenceFinset_eq_filter`. -/
lemma edgeSetDeg_eq_card_filter (F : Finset (Sym2 V)) (x : V) :
    edgeSetDeg F x = (F.filter fun e : Sym2 V ↦ x ∈ e ∧ ¬ e.IsDiag).card := by
  classical
  let K := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  rw [← fromEdgeSet_degree_eq F x, ← K.card_incidenceFinset_eq_degree,
    K.incidenceFinset_eq_filter]
  congr 1
  ext e
  simp [K, mem_edgeFinset, edgeSet_fromEdgeSet]
  tauto

/-- Along any duplicate-free edge walk (trail) from `a` to `b`, `edgeSetDeg` is odd at `x`
if and only if `(x = a) ↔ (x ≠ b)`, bridged directly to `Walk.IsTrail.even_countP_edges_iff`. -/
lemma odd_edgeSetDeg_trail {H : SimpleGraph V} {a b : V} (p : H.Walk a b)
    (hp : p.IsTrail) (x : V) :
    Odd (edgeSetDeg p.edges.toFinset x) ↔ ((x = a) ↔ (x ≠ b)) := by
  have hto : p.edges.toFinset = hp.edgesFinset := by
    ext e
    simp
  have hfilt :
      (hp.edgesFinset.filter fun e : Sym2 V ↦ x ∈ e ∧ ¬ e.IsDiag) =
        hp.edgesFinset.filter (fun e : Sym2 V ↦ x ∈ e) := by
    apply filter_congr
    intro e he
    have heH : e ∈ H.edgeSet := p.edges_subset_edgeSet (by simpa using he)
    simp [H.not_isDiag_of_mem_edgeSet heH]
  have hdeg : edgeSetDeg p.edges.toFinset x = p.edges.countP (fun e ↦ x ∈ e) := by
    rw [edgeSetDeg_eq_card_filter, hto, hfilt]
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
    rfl
  rw [hdeg, ← Nat.not_even_iff_odd, hp.even_countP_edges_iff x]
  by_cases ha : x = a <;> by_cases hb : x = b <;> subst_vars <;> tauto

/-- Symmetric difference with an even-degree edge set preserves degree parity at every vertex. -/
lemma odd_edgeSetDeg_symmDiff_of_even {F₁ F₂ : Finset (Sym2 V)}
    (heven : ∀ x : V, ¬ Odd (edgeSetDeg F₂ x)) (x : V) :
    Odd (edgeSetDeg (symmDiff F₁ F₂) x) ↔ Odd (edgeSetDeg F₁ x) := by
  unfold edgeSetDeg at heven ⊢
  set S₁ := univ.filter (fun y : V ↦ s(x, y) ∈ F₁ ∧ x ≠ y)
  set S₂ := univ.filter (fun y : V ↦ s(x, y) ∈ F₂ ∧ x ≠ y)
  have hsd :
      univ.filter (fun y : V ↦ s(x, y) ∈ symmDiff F₁ F₂ ∧ x ≠ y) = symmDiff S₁ S₂ := by
    ext y
    simp only [S₁, S₂, mem_symmDiff, mem_filter, mem_univ, true_and]
    tauto
  rw [hsd]
  have hcard : (symmDiff S₁ S₂).card + 2 * (S₁ ∩ S₂).card = S₁.card + S₂.card := by
    have h1 : symmDiff S₁ S₂ = (S₁ \ S₂) ∪ (S₂ \ S₁) := rfl
    have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (mem_sdiff.mp hz2).2 (mem_sdiff.mp hz1).1
    rw [h1, card_union_of_disjoint hdisj]
    have hc1 := card_sdiff_add_card_inter S₁ S₂
    have hc2 := card_sdiff_add_card_inter S₂ S₁
    rw [inter_comm S₂ S₁] at hc2
    omega
  have hev2 : Even S₂.card := Nat.not_odd_iff_even.mp (heven x)
  rcases hev2 with ⟨k, hk⟩
  constructor <;> rintro ⟨m, hm⟩
  · refine ⟨m + (S₁ ∩ S₂).card - k, ?_⟩
    omega
  · refine ⟨m + k - (S₁ ∩ S₂).card, ?_⟩
    omega

/-- If `s` and `t` are the only possible odd-degree vertices of `K := fromEdgeSet ↑F` and `s` has
odd degree, then `K.Reachable s t` (automatic when `s = t`, and by the Handshaking Lemma on the
connected component of `s` when `s ≠ t`). -/
lemma reachable_of_unique_odd_pair {F : Finset (Sym2 V)} {s t : V}
    (hodd : ∀ x : V, Odd (edgeSetDeg F x) ↔ (x = s ∨ x = t)) :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable s t := by
  classical
  let K := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  let c := K.connectedComponentMk s
  let Kc := K.induce c.supp
  have hdeg_eq : ∀ v : c.supp, Kc.degree v = K.degree v.1 := by
    intro v
    apply K.degree_induce_of_neighborSet_subset
    intro y hy
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.sound ⟨hy.symm.toWalk⟩).trans
      ((ConnectedComponent.mem_supp_iff c v.1).mp v.2)
  let s_c : c.supp := ⟨s, by simp [c, ConnectedComponent.mem_supp_iff]⟩
  have hs_odd : Odd (Kc.degree s_c) := by
    rw [hdeg_eq s_c, fromEdgeSet_degree_eq]
    exact (hodd s).mpr (Or.inl rfl)
  obtain ⟨w_c, hw_ne, hw_odd⟩ := Kc.exists_ne_odd_degree_of_exists_odd_degree s_c hs_odd
  have hw_odd' : Odd (edgeSetDeg F w_c.1) := by
    rw [← fromEdgeSet_degree_eq, ← hdeg_eq w_c]
    exact hw_odd
  have hw_or : w_c.1 = s ∨ w_c.1 = t := (hodd w_c.1).mp hw_odd'
  have hw_ne_s : w_c.1 ≠ s := fun h ↦ hw_ne (Subtype.ext h)
  have hwt : w_c.1 = t := hw_or.resolve_left hw_ne_s
  have ht_supp : t ∈ c.supp := hwt ▸ w_c.2
  have ht_mk : K.connectedComponentMk t = c := by
    simpa [ConnectedComponent.mem_supp_iff] using ht_supp
  exact ConnectedComponent.exact ht_mk.symm

end Parity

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

lemma edgeLoad_le_card (σ : G.Profile) (e : Sym2 V) :
    G.edgeLoad σ e ≤ Fintype.card Player := by
  unfold edgeLoad
  exact (card_filter_le _ _).trans (by simp)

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

/-- `harmonicSum n` agrees with the real cast of Mathlib's `harmonic n : ℚ`. -/
lemma harmonicSum_eq_harmonic (n : ℕ) : harmonicSum n = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonicSum]
  | succ i ih =>
    rw [harmonicSum, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]

lemma harmonicSum_one : harmonicSum 1 = 1 := by
  simp [harmonicSum]

lemma harmonicSum_mono : Monotone harmonicSum := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [harmonicSum]
  exact le_add_of_nonneg_right (by positivity)

lemma harmonicSum_nonneg (n : ℕ) : 0 ≤ harmonicSum n :=
  harmonicSum_mono (Nat.zero_le n)

lemma one_le_harmonicSum {n : ℕ} (hn : 1 ≤ n) : 1 ≤ harmonicSum n := by
  calc (1 : ℝ) = harmonicSum 1 := harmonicSum_one.symm
    _ ≤ harmonicSum n := harmonicSum_mono hn

lemma harmonicSum_add_le (a b : ℕ) : harmonicSum (a + b) ≤ harmonicSum a + harmonicSum b := by
  induction b with
  | zero => simp [harmonicSum]
  | succ k ih =>
    rw [Nat.add_succ, harmonicSum, harmonicSum]
    have hinv : (1 : ℝ) / ((a + k + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      gcongr
      omega
    linarith

/-- Rosenthal's exact potential `Φ(σ) = ∑_{e ∈ E(G)} cost(e) · H_{edgeLoad(σ, e)}`. -/
noncomputable def rosenthalPotential (σ : G.Profile) : ℝ := by
  classical
  exact ∑ e ∈ G.graph.edgeFinset, G.cost e * harmonicSum (G.edgeLoad σ e)

/-- For any strategy profile `σ`, `socialCost σ ≤ rosenthalPotential σ`. -/
lemma socialCost_le_rosenthalPotential (σ : G.Profile) :
    G.socialCost σ ≤ G.rosenthalPotential σ := by
  classical
  unfold socialCost rosenthalPotential
  rw [sum_filter]
  refine sum_le_sum fun e _ ↦ ?_
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ harmonicSum (G.edgeLoad σ e) := one_le_harmonicSum h
    nlinarith [G.cost_nonneg e]
  · exact mul_nonneg (G.cost_nonneg e) (harmonicSum_nonneg _)

/-- For any strategy profile `σ`, `rosenthalPotential σ ≤ H_n * socialCost σ`. -/
lemma rosenthalPotential_le_harmonicSum_mul_socialCost (σ : G.Profile) :
    G.rosenthalPotential σ ≤ harmonicSum (Fintype.card Player) * G.socialCost σ := by
  classical
  unfold rosenthalPotential socialCost
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun e _ ↦ ?_
  by_cases h : 0 < G.edgeLoad σ e
  · simp only [h, ↓reduceIte]
    have hH : harmonicSum (G.edgeLoad σ e) ≤ harmonicSum (Fintype.card Player) :=
      harmonicSum_mono (G.edgeLoad_le_card σ e)
    nlinarith [G.cost_nonneg e]
  · have h0 : G.edgeLoad σ e = 0 := Nat.eq_zero_of_not_pos h
    simp [h0, harmonicSum]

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

/-- Predicate that `σ` globally minimizes Rosenthal's potential over all strategy profiles. -/
def IsRosenthalMinimizer (σ : G.Profile) : Prop :=
  ∀ τ : G.Profile, G.rosenthalPotential σ ≤ G.rosenthalPotential τ

/-- Any global minimizer of Rosenthal's potential is a pure Nash equilibrium. -/
theorem IsRosenthalMinimizer.isPureNash {G : ShapleyNetworkGame V Player} {σ : G.Profile}
    (hMin : G.IsRosenthalMinimizer σ) : G.IsPureNash σ := by
  intro i p'
  have hle := hMin (Function.update σ i p')
  have hsub := G.rosenthalPotential_update_sub σ i p'
  linarith

/-- Every finite undirected Shapley network design game admits a global minimizer of Rosenthal's
potential. -/
theorem exists_rosenthalMinimizer : ∃ σ : G.Profile, G.IsRosenthalMinimizer σ := by
  classical
  let _ : Fintype G.Profile := Fintype.ofFinite G.Profile
  obtain ⟨σ₀, _, hmin⟩ :=
    exists_min_image (univ : Finset G.Profile) G.rosenthalPotential univ_nonempty
  exact ⟨σ₀, fun τ ↦ hmin τ (mem_univ τ)⟩

/-- Every finite undirected Shapley network design game possesses at least one pure Nash
equilibrium (attained at any global minimizer of `rosenthalPotential`). -/
theorem exists_isPureNash : ∃ σ : G.Profile, G.IsPureNash σ := by
  obtain ⟨σ₀, hmin⟩ := G.exists_rosenthalMinimizer
  exact ⟨σ₀, hmin.isPureNash⟩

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

lemma optSocialCost_nonneg : 0 ≤ G.optSocialCost := by
  obtain ⟨σ, h⟩ := G.exists_optSocialCost_eq
  exact h ▸ G.socialCost_nonneg σ

lemma le_bestNashSocialCost {B : ℝ}
    (hB : ∀ σ : G.Profile, G.IsPureNash σ → B ≤ G.socialCost σ) :
    B ≤ G.bestNashSocialCost := by
  obtain ⟨σ₀, h₀⟩ := G.exists_isPureNash
  have hne : (G.socialCost '' {σ : G.Profile | G.IsPureNash σ}).Nonempty :=
    ⟨G.socialCost σ₀, σ₀, h₀, rfl⟩
  apply le_csInf hne
  rintro _ ⟨τ, hτ, rfl⟩
  exact hB τ hτ

lemma bestNashSocialCost_le {σ : G.Profile} (hσ : G.IsPureNash σ) :
    G.bestNashSocialCost ≤ G.socialCost σ := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact G.socialCost_nonneg ρ⟩
  · exact ⟨σ, hσ, rfl⟩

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

/-- The 1-edge simple path between `u` and `v` given `hadj : G.graph.Adj u v`. -/
def singleEdgePath {u v : V} (hadj : G.graph.Adj u v) : G.graph.Path u v :=
  SimpleGraph.Path.singleton hadj

@[simp]
lemma pathEdgeFinset_singleEdgePath {u v : V} (hadj : G.graph.Adj u v) :
    G.pathEdgeFinset (G.singleEdgePath hadj) = {s(u, v)} := by
  simp [pathEdgeFinset, singleEdgePath]

/-- Exact payment when player `i` unilaterally deviates to a direct edge
`hadj : G.graph.Adj (src i) (dst i)`. -/
lemma playerCost_update_singleEdge (σ : G.Profile) (i : Player)
    (hadj : G.graph.Adj (G.src i) (G.dst i)) :
    G.playerCost (Function.update σ i (G.singleEdgePath hadj)) i =
      G.cost s(G.src i, G.dst i) / ((G.edgeLoadOther σ i s(G.src i, G.dst i) : ℝ) + 1) := by
  unfold playerCost
  set p' := G.singleEdgePath hadj
  set σ' := Function.update σ i p'
  have hσ'i : σ' i = p' := Function.update_self i p' σ
  rw [hσ'i, G.pathEdgeFinset_singleEdgePath hadj, sum_singleton]
  have hload := G.edgeLoad_eq_edgeLoadOther_add σ' i s(G.src i, G.dst i)
  rw [G.edgeLoadOther_update σ i p', hσ'i, G.pathEdgeFinset_singleEdgePath hadj] at hload
  simp only [mem_singleton, ↓reduceIte] at hload
  rw [hload]
  push_cast
  rfl

lemma playerCost_update_singleEdge_le_cost (σ : G.Profile) (i : Player)
    (hadj : G.graph.Adj (G.src i) (G.dst i)) :
    G.playerCost (Function.update σ i (G.singleEdgePath hadj)) i ≤
      G.cost s(G.src i, G.dst i) := by
  rw [G.playerCost_update_singleEdge σ i hadj]
  exact div_le_self (G.cost_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) (G.edgeLoadOther σ i s(G.src i, G.dst i))])

lemma playerCost_update_singleEdge_of_notMem (σ : G.Profile) (i : Player)
    (hadj : G.graph.Adj (G.src i) (G.dst i))
    (hnot : s(G.src i, G.dst i) ∉ G.pathEdgeFinset (σ i)) :
    G.playerCost (Function.update σ i (G.singleEdgePath hadj)) i =
      G.cost s(G.src i, G.dst i) / ((G.edgeLoad σ s(G.src i, G.dst i) : ℝ) + 1) := by
  rw [G.playerCost_update_singleEdge σ i hadj]
  have hload := G.edgeLoad_eq_edgeLoadOther_add σ i s(G.src i, G.dst i)
  simp only [hnot, ↓reduceIte, add_zero] at hload
  rw [hload]

/-- If a player `i` deviates to a path `p'` whose edges are contained in `(E_i \ A_i) ∪ A_j`
with `A_i ⊆ E_i` and `Disjoint E_i A_j`, the pure Nash inequality yields
`∑_{e ∈ A_i} cost(e) / load(e) ≤ ∑_{e ∈ A_j} cost(e) / (load(e) + 1)`. -/
private lemma nash_symmDiff_cost_bound {σ : G.Profile} (hNash : G.IsPureNash σ)
    (i : Player) (p' : G.graph.Path (G.src i) (G.dst i))
    {A_i A_j : Finset (Sym2 V)}
    (hAi_sub : A_i ⊆ G.pathEdgeFinset (σ i))
    (hdisj : Disjoint (G.pathEdgeFinset (σ i)) A_j)
    (hp'_sub : G.pathEdgeFinset p' ⊆ (G.pathEdgeFinset (σ i) \ A_i) ∪ A_j) :
    ∑ e ∈ A_i, G.cost e / (G.edgeLoad σ e : ℝ) ≤
      ∑ e ∈ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
  let E_i := G.pathEdgeFinset (σ i)
  let σ' := Function.update σ i p'
  have hσ'i : σ' i = p' := Function.update_self i p' σ
  have hle : G.playerCost σ i ≤ G.playerCost σ' i := hNash i p'
  unfold playerCost at hle
  rw [hσ'i] at hle
  have hdisj_split : Disjoint (E_i \ A_i) A_j := hdisj.mono_left sdiff_le
  have hp'_eq :
      G.pathEdgeFinset p' =
        (G.pathEdgeFinset p' ∩ (E_i \ A_i)) ∪ (G.pathEdgeFinset p' ∩ A_j) := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hp'_sub]
  have hp'_disj :
      Disjoint (G.pathEdgeFinset p' ∩ (E_i \ A_i)) (G.pathEdgeFinset p' ∩ A_j) :=
    hdisj_split.mono inter_subset_right inter_subset_right
  rw [hp'_eq, sum_union hp'_disj] at hle
  have hP₁_eq :
      ∑ e ∈ G.pathEdgeFinset p' ∩ (E_i \ A_i), G.cost e / (G.edgeLoad σ' e : ℝ) =
        ∑ e ∈ G.pathEdgeFinset p' ∩ (E_i \ A_i), G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_congr rfl
    intro e he
    have he_p' : e ∈ G.pathEdgeFinset (σ' i) := by
      rw [hσ'i]; exact (mem_inter.mp he).1
    have he_σ : e ∈ G.pathEdgeFinset (σ i) := (mem_sdiff.mp (mem_inter.mp he).2).1
    have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e
    have h2 := G.edgeLoad_eq_edgeLoadOther_add σ i e
    rw [G.edgeLoadOther_update σ i p' e] at h1
    simp only [he_p', he_σ, ↓reduceIte] at h1 h2
    rw [h1, h2]
  have hP₁_le :
      ∑ e ∈ G.pathEdgeFinset p' ∩ (E_i \ A_i), G.cost e / (G.edgeLoad σ e : ℝ) ≤
        ∑ e ∈ E_i \ A_i, G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro e _ _
    exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
  have hP₂_eq :
      ∑ e ∈ G.pathEdgeFinset p' ∩ A_j, G.cost e / (G.edgeLoad σ' e : ℝ) =
        ∑ e ∈ G.pathEdgeFinset p' ∩ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    apply sum_congr rfl
    intro e he
    have he_p' : e ∈ G.pathEdgeFinset (σ' i) := by
      rw [hσ'i]; exact (mem_inter.mp he).1
    have he_not_σ : e ∉ G.pathEdgeFinset (σ i) :=
      Finset.disjoint_right.mp hdisj (mem_inter.mp he).2
    have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e
    have h2 := G.edgeLoad_eq_edgeLoadOther_add σ i e
    rw [G.edgeLoadOther_update σ i p' e] at h1
    simp only [he_p', he_not_σ, ↓reduceIte, add_zero] at h1 h2
    rw [h1, ← h2]
    push_cast
    rfl
  have hP₂_le :
      ∑ e ∈ G.pathEdgeFinset p' ∩ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) ≤
        ∑ e ∈ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro e _ _
    exact div_nonneg (G.cost_nonneg e) (by positivity)
  have hEi_split :
      ∑ e ∈ E_i, G.cost e / (G.edgeLoad σ e : ℝ) =
        (∑ e ∈ E_i \ A_i, G.cost e / (G.edgeLoad σ e : ℝ)) +
          ∑ e ∈ A_i, G.cost e / (G.edgeLoad σ e : ℝ) := by
    rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hAi_sub]
  rw [hEi_split, hP₁_eq, hP₂_eq] at hle
  linarith

/-- **Pairwise Acyclicity Theorem (Properness of Pure Nash Equilibria)**:
If all edges of `G.graph` have strictly positive cost, then in every pure Nash equilibrium `σ`,
for any two players `i, j`, the union subgraph `fromEdgeSet ↑(E(σ_i) ∪ E(σ_j))` is acyclic. -/
theorem nash_pair_isAcyclic
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {σ : G.Profile} (hNash : G.IsPureNash σ) (i j : Player) :
    (SimpleGraph.fromEdgeSet
      (((G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j) : Finset (Sym2 V)) :
        Set (Sym2 V)))).IsAcyclic := by
  classical
  let E_i := G.pathEdgeFinset (σ i)
  let E_j := G.pathEdgeFinset (σ j)
  let H := SimpleGraph.fromEdgeSet (((E_i ∪ E_j : Finset (Sym2 V)) : Set (Sym2 V)))
  have hH_le : H ≤ G.graph := by
    intro u w hadj
    rw [fromEdgeSet_adj] at hadj
    rcases Finset.mem_coe.mp hadj.1 |> mem_union.mp with h1 | h2
    · exact (G.graph.mem_edgeSet).mp
        (Walk.edges_subset_edgeSet (σ i).1 ((G.mem_pathEdgeFinset _ _).mp h1))
    · exact (G.graph.mem_edgeSet).mp
        (Walk.edges_subset_edgeSet (σ j).1 ((G.mem_pathEdgeFinset _ _).mp h2))
  intro v₀ C hC
  let E_C : Finset (Sym2 V) := C.edges.toFinset
  have hEC_sub : E_C ⊆ E_i ∪ E_j := by
    intro e he
    have heH : e ∈ H.edgeSet := Walk.edges_subset_edgeSet C (List.mem_toFinset.mp he)
    rw [edgeSet_fromEdgeSet] at heH
    exact heH.1
  have hnot_sub_single : ∀ k : Player, ¬ (E_C ⊆ G.pathEdgeFinset (σ k)) := by
    intro k hsub
    let Hk := SimpleGraph.fromEdgeSet ((G.pathEdgeFinset (σ k) : Set (Sym2 V)))
    have hpath_acyc :
        ∀ {a b : V} (p : G.graph.Walk a b), p.IsPath →
          (SimpleGraph.fromEdgeSet ((p.edges.toFinset : Set (Sym2 V)))).IsAcyclic := by
      intro a b p hp
      induction p with
      | nil =>
        simp [fromEdgeSet_empty, isAcyclic_bot]
      | @cons u w b hadj rest ih =>
        have hnodup := List.nodup_cons.mp hp.support_nodup
        have hu_not_sup : u ∉ rest.support := hnodup.1
        have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
        have ih_rest := ih hrest_path
        let Hr := SimpleGraph.fromEdgeSet ((rest.edges.toFinset : Set (Sym2 V)))
        have hnot_reach : ¬ Hr.Reachable u w := by
          intro hr
          obtain ⟨q, hq⟩ := hr.exists_isPath
          cases q with
          | nil => exact hadj.ne rfl
          | @cons _ z _ hadj_uz _ =>
            rw [fromEdgeSet_adj] at hadj_uz
            have he_rest : s(u, z) ∈ rest.edges := List.mem_toFinset.mp hadj_uz.1
            exact hu_not_sup (Walk.fst_mem_support_of_mem_edges rest he_rest)
        have hsup_eq :
            SimpleGraph.fromEdgeSet (((Walk.cons hadj rest).edges.toFinset : Set (Sym2 V))) =
              Hr ⊔ SimpleGraph.fromEdgeSet {s(u, w)} := by
          ext x y
          simp only [Hr, sup_adj, fromEdgeSet_adj, Walk.edges_cons, List.toFinset_cons,
            coe_insert, Set.mem_insert_iff, Set.mem_singleton_iff, mem_coe, List.mem_toFinset]
          tauto
        rw [hsup_eq]
        exact ih_rest.sup_edge_of_not_reachable hnot_reach
    have hHk_acyc : Hk.IsAcyclic := hpath_acyc (σ k).1 (σ k).2
    have hC_Hk : ∀ e ∈ C.edges, e ∈ Hk.edgeSet := by
      intro e he
      have he_k : e ∈ G.pathEdgeFinset (σ k) := hsub (List.mem_toFinset.mpr he)
      have he_G : e ∈ G.graph.edgeSet :=
        Walk.edges_subset_edgeSet (σ k).1 ((G.mem_pathEdgeFinset _ _).mp he_k)
      rw [edgeSet_fromEdgeSet]
      exact ⟨he_k, G.graph.not_isDiag_of_mem_edgeSet he_G⟩
    exact hHk_acyc (C.transfer Hk hC_Hk) (hC.transfer hC_Hk)
  let A_j : Finset (Sym2 V) := E_C \ E_i
  let A_i : Finset (Sym2 V) := E_C \ E_j
  have hAj_nonempty : A_j.Nonempty := sdiff_nonempty.mpr (hnot_sub_single i)
  have hAi_nonempty : A_i.Nonempty := sdiff_nonempty.mpr (hnot_sub_single j)
  have hAj_sub_Ej : A_j ⊆ E_j := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heC, hnotEi⟩
    exact (mem_union.mp (hEC_sub heC)).resolve_left hnotEi
  have hAi_sub_Ei : A_i ⊆ E_i := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heC, hnotEj⟩
    exact (mem_union.mp (hEC_sub heC)).resolve_right hnotEj
  have hwalk_ne : ∀ {a b : V} (w : G.graph.Walk a b), w.IsPath → w.edges ≠ [] → a ≠ b := by
    intro a b w hp hne h_eq
    subst h_eq
    cases w with
    | nil => exact hne rfl
    | cons _ rest =>
      exact (List.nodup_cons.mp hp.support_nodup).1 (Walk.end_mem_support rest)
  have hsrc_ne : ∀ k : Player, (G.pathEdgeFinset (σ k)).Nonempty → G.src k ≠ G.dst k := by
    intro k hne
    apply hwalk_ne (σ k).1 (σ k).2
    intro hempty
    simp [pathEdgeFinset, hempty] at hne
  have hsi_ne : G.src i ≠ G.dst i := hsrc_ne i (hAi_nonempty.mono hAi_sub_Ei)
  have hsj_ne : G.src j ≠ G.dst j := hsrc_ne j (hAj_nonempty.mono hAj_sub_Ej)
  have hEC_even : ∀ x : V, ¬ Odd (edgeSetDeg E_C x) := by
    intro x
    rw [odd_edgeSetDeg_trail C hC.isTrail x]
    simp
  have hex_dev :
      ∀ (k : Player) (F : Finset (Sym2 V)), G.src k ≠ G.dst k →
        ∃ p' : G.graph.Path (G.src k) (G.dst k),
          G.pathEdgeFinset p' ⊆
            (G.pathEdgeFinset (σ k) \ (E_C \ F)) ∪ (E_C \ G.pathEdgeFinset (σ k)) := by
    intro k F hsk
    let E_k := G.pathEdgeFinset (σ k)
    have hodd_k :
        ∀ x : V, Odd (edgeSetDeg (symmDiff E_k E_C) x) ↔ (x = G.src k ∨ x = G.dst k) := by
      intro x
      rw [odd_edgeSetDeg_symmDiff_of_even hEC_even x]
      dsimp only [E_k, pathEdgeFinset]
      rw [odd_edgeSetDeg_trail (σ k).1 (σ k).2.isTrail x]
      constructor
      · intro hiff
        by_cases hx : x = G.src k
        · exact Or.inl hx
        · by_cases hxd : x = G.dst k
          · exact Or.inr hxd
          · exact absurd (hiff.mpr hxd) hx
      · rintro (rfl | rfl)
        · exact ⟨fun _ ↦ hsk, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ absurd h.symm hsk, fun h ↦ absurd rfl h⟩
    have hreach := reachable_of_unique_odd_pair hodd_k
    obtain ⟨pk, hpk⟩ := hreach.exists_isPath
    have hK_le :
        SimpleGraph.fromEdgeSet (((symmDiff E_k E_C : Finset (Sym2 V)) : Set (Sym2 V))) ≤
          G.graph := by
      intro u w hadj
      rw [fromEdgeSet_adj] at hadj
      rcases mem_symmDiff.mp (Finset.mem_coe.mp hadj.1) with ⟨hk, _⟩ | ⟨hc, _⟩
      · exact (G.graph.mem_edgeSet).mp
          (Walk.edges_subset_edgeSet (σ k).1 ((G.mem_pathEdgeFinset _ _).mp hk))
      · have heH := Walk.edges_subset_edgeSet C (List.mem_toFinset.mp hc)
        exact hH_le ((H.mem_edgeSet).mp heH)
    let p' : G.graph.Path (G.src k) (G.dst k) := ⟨pk.mapLe hK_le, hpk.mapLe hK_le⟩
    refine ⟨p', fun e he ↦ ?_⟩
    have he_pk : e ∈ pk.edges := by
      have : e ∈ (pk.mapLe hK_le).edges := (G.mem_pathEdgeFinset p' e).mp he
      simpa using this
    have he_sd : e ∈ symmDiff E_k E_C :=
      (edgeSet_fromEdgeSet _ ▸ Walk.edges_subset_edgeSet pk he_pk).1
    rcases mem_symmDiff.mp he_sd with ⟨hek, hnotC⟩ | ⟨heC, hnotk⟩
    · apply mem_union_left
      rw [mem_sdiff]
      exact ⟨hek, fun h ↦ hnotC (mem_sdiff.mp h).1⟩
    · apply mem_union_right
      exact mem_sdiff.mpr ⟨heC, hnotk⟩
  obtain ⟨pi', hpi'_sub⟩ := hex_dev i E_j hsi_ne
  have hij_bound :=
    G.nash_symmDiff_cost_bound hNash i pi' hAi_sub_Ei disjoint_sdiff_self_right hpi'_sub
  obtain ⟨pj', hpj'_sub⟩ := hex_dev j E_i hsj_ne
  have hji_bound :=
    G.nash_symmDiff_cost_bound hNash j pj' hAj_sub_Ej disjoint_sdiff_self_right hpj'_sub
  have hAj_strict :
      ∑ e ∈ A_j, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) <
        ∑ e ∈ A_j, G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_lt_sum
    · intro e he
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAj_sub_Ej he))
      exact div_le_div_of_nonneg_left (G.cost_nonneg e) hm_pos (by linarith)
    · obtain ⟨e₀, he₀⟩ := hAj_nonempty
      refine ⟨e₀, he₀, ?_⟩
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e₀ : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAj_sub_Ej he₀))
      have hc_pos : 0 < G.cost e₀ :=
        hpos e₀
          (Walk.edges_subset_edgeSet (σ j).1 ((G.mem_pathEdgeFinset _ _).mp (hAj_sub_Ej he₀)))
      exact div_lt_div_of_pos_left hc_pos hm_pos (by linarith)
  have hAi_strict :
      ∑ e ∈ A_i, G.cost e / ((G.edgeLoad σ e : ℝ) + 1) <
        ∑ e ∈ A_i, G.cost e / (G.edgeLoad σ e : ℝ) := by
    apply sum_lt_sum
    · intro e he
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAi_sub_Ei he))
      exact div_le_div_of_nonneg_left (G.cost_nonneg e) hm_pos (by linarith)
    · obtain ⟨e₀, he₀⟩ := hAi_nonempty
      refine ⟨e₀, he₀, ?_⟩
      have hm_pos : (0 : ℝ) < (G.edgeLoad σ e₀ : ℝ) :=
        Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem (hAi_sub_Ei he₀))
      have hc_pos : 0 < G.cost e₀ :=
        hpos e₀
          (Walk.edges_subset_edgeSet (σ i).1 ((G.mem_pathEdgeFinset _ _).mp (hAi_sub_Ei he₀)))
      exact div_lt_div_of_pos_left hc_pos hm_pos (by linarith)
  linarith

/-- Sub-path Uniqueness Corollary: in any pure Nash equilibrium with positive edge costs, if
`Q₁, Q₂ : G.graph.Path u v` use only edges of `σ i` and `σ j` respectively (for instance, sub-paths
of `σ i` and `σ j` between two common vertices `u` and `v`), then `Q₁ = Q₂`. -/
theorem nash_subpath_eq
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {σ : G.Profile} (hNash : G.IsPureNash σ) {i j : Player} {u v : V}
    (Q₁ Q₂ : G.graph.Path u v)
    (hQ₁ : G.pathEdgeFinset Q₁ ⊆ G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j))
    (hQ₂ : G.pathEdgeFinset Q₂ ⊆ G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j)) :
    Q₁ = Q₂ := by
  let U := G.pathEdgeFinset (σ i) ∪ G.pathEdgeFinset (σ j)
  let H := SimpleGraph.fromEdgeSet ((U : Set (Sym2 V)))
  have hAcyc : H.IsAcyclic := G.nash_pair_isAcyclic hpos hNash i j
  have htr₁ : ∀ e ∈ Q₁.1.edges, e ∈ H.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨hQ₁ (List.mem_toFinset.mpr he),
      G.graph.not_isDiag_of_mem_edgeSet (Walk.edges_subset_edgeSet Q₁.1 he)⟩
  have htr₂ : ∀ e ∈ Q₂.1.edges, e ∈ H.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨hQ₂ (List.mem_toFinset.mpr he),
      G.graph.not_isDiag_of_mem_edgeSet (Walk.edges_subset_edgeSet Q₂.1 he)⟩
  let P₁ : H.Path u v := ⟨Q₁.1.transfer H htr₁, Q₁.2.transfer htr₁⟩
  let P₂ : H.Path u v := ⟨Q₂.1.transfer H htr₂, Q₂.2.transfer htr₂⟩
  have heq : P₁ = P₂ := @Subsingleton.elim _ (hAcyc.subsingleton_path u v) P₁ P₂
  have hH_le : H ≤ G.graph := by
    intro x y hadj
    rw [fromEdgeSet_adj] at hadj
    rcases mem_union.mp (Finset.mem_coe.mp hadj.1) with h1 | h2
    · exact (G.graph.mem_edgeSet).mp
        (Walk.edges_subset_edgeSet (σ i).1 ((G.mem_pathEdgeFinset _ _).mp h1))
    · exact (G.graph.mem_edgeSet).mp
        (Walk.edges_subset_edgeSet (σ j).1 ((G.mem_pathEdgeFinset _ _).mp h2))
  have hmap_tr : ∀ {a b : V} (w : G.graph.Walk a b) (htr : ∀ e ∈ w.edges, e ∈ H.edgeSet),
      (w.transfer H htr).mapLe hH_le = w := by
    intro a b w htr
    induction w with
    | nil => rfl
    | cons _ _ ih =>
      dsimp only [Walk.transfer, Walk.mapLe, Walk.map]
      exact congrArg _ (ih _)
  have hw₁ : P₁.1.mapLe hH_le = Q₁.1 := hmap_tr Q₁.1 htr₁
  have hw₂ : P₂.1.mapLe hH_le = Q₂.1 := hmap_tr Q₂.1 htr₂
  apply Subtype.ext
  rw [← hw₁, ← hw₂, heq]

end ShapleyNetworkGame

end TruthMines.Core.GameTheory

end
