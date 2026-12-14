/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.GuardedDynamics
import TruthMines.UndirectedShapleyPoSAsymptotics.CutAndCascadeBounds
import TruthMines.UndirectedShapleyPoSAsymptotics.BridgeAbsorption
import TruthMines.UndirectedShapleyPoSAsymptotics.StaticHarmonicTour
import TruthMines.UndirectedShapleyPoSAsymptotics.WitnessMultiplicityAndReduction

/-!
# Monotone-Subgraph Potential Descent, General-Graph Single-Ear Extraction, and Tour Bridge Absorption

Establishes the four structural trajectory and local-minimality mechanisms connecting
`IsEoptLocalMin`, `StaticHarmonicTour`, and `WitnessMultiplicityAndReduction` on general
(non-quasi-bipartite) undirected multicast Shapley network design games:

1. **`IsEoptLocalMin` Subgame Nash Stability, Arborescence Structure & General-Graph Single-Ear
   Critical Deviation (`isPureNash_restrictProfile_eoptActiveSubgraph`,
   `isEoptLocalMin_posCost_unique_next`,
   `exists_single_zeroLoad_ear_of_isEoptLocalMin_not_nash`)**:
   Every `IsEoptLocalMin E_opt σ` profile restricts to a pure Nash equilibrium on the active-plus-
   `E_opt` subgraph `H_σ`, inheriting strict rooted arborescence structure without explicit
   `MakeTree` cycle-breaking. Moreover, whenever `¬ G.IsPureNash σ`, strong induction over
   non-safe edge count extracts a *single* simple zero-load critical ear `E_ear : z → w` between
   two active vertices `z, w` of `σ` whose internal vertices are all inactive in `σ` and that
   strictly decreases Rosenthal potential via a single active user `u` of `z` (generalizing
   Freeman–Haney–Panigrahi 2016, Lemma 10 from quasi-bipartite graphs to arbitrary graphs).
2. **Two-Sided Static Harmonic Ball Homogenization & Wrap-Around Global Payment Cap
   (`isEoptLocalMin_harmonicRange_playerCost_abs_sub_le`,
   `isEoptLocalMin_playerCost_le_of_rightHarmonicEnd_eq_two_mul`)**:
   At every `IsEoptLocalMin E_opt σ` profile, any two positions `j₁ ≤ j₂ ≤ 2 * n` on the doubled
   optimal terminal-shortcut tour satisfying `IsValidHarmonicRange Ref cls α j₁ j₂` (`α ≥ 2`) have
   `|C(a_mod j₁) - C(a_mod j₂)| ≤ 256^α / 16` (covering both Case 1 and Case 2 right harmonic
   intervals), and full-tour wrap-around `rightHarmonicEnd (2 * n) Ref cls α j = 2 * n` (`j < n`)
   caps *every* player's payment at `(17 / 256) * 256^α`.
3. **Universal Harmonic Connector-Sharing & Automatic `IsEoptLocalMin` 25-Player Tour Absorption
   (`sum_harmonicSum_sub_le_mul_sq`, `rosenthalPotential_tourChainBridgeAbsorb_sub_le`,
   `isEoptLocalMin_close_superEdge_sharedPay_le`, `isEoptLocalMin_no_load_one_close_superEdge`)**:
   Proves `(∑_{h ∈ F} H_{k - h}) ≤ k * (H_{|F|})²` for every `F ⊆ range k` via antitone
   rearrangement of `H_m / m`, shows that `IsEoptLocalMin E_opt σ` automatically bounds the shared
   prefix+ear payment `C_p(σ) - walkSharedPay σ P_suf ≤ (11 / 20) * walkEdgeCost W_mid` across
   all loads `≥ 1` whenever `26 ≤ n` and `25 ≤ r₁ - j₁`, and rules out load-`1` persistence of any
   active-tree-close super-edge of cost `≥ 256^α`.
4. **Monotone-Subgraph Global-Min Descent & Historical Shortest-Path Optimality of Super-Edges
   (`IsEdgeSetGlobalMin`, `exists_monotoneSubgraph_equilibrium`,
   `isEdgeSetGlobalMin_degreeTwo_walk_le_historical_walkCost`)**:
   Constructs by monotone edge-set augmentation `H_t ↦ H_t ∪ E_ear` a pure Nash equilibrium
   `σ_star` with `Φ(σ_star) ≤ Φ(σ_opt)` that globally minimizes `rosenthalPotential` over the
   entire discovered subgraph `H_star ⊇ E_opt`, forcing every uniform-load degree-`2` super-edge
   segment of `σ_star` to be a shortest path in `H_star` (generalizing Kawase–Makino 2013,
   Lemma 13 to Steiner super-edges and ruling out short-circuit stepping-stone loops).
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section SubgameArborescenceAndCriticalEar

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Subgraph of `G.graph` retaining all edges currently active in `σ` together with `E_opt`. -/
def eoptActiveSubgraph (E_opt : Set (Sym2 V)) (σ : G.Profile) : SimpleGraph V where
  Adj u v :=
    G.graph.Adj u v ∧ ((∃ q : Player, s(u, v) ∈ G.pathEdgeFinset (σ q)) ∨ s(u, v) ∈ E_opt)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun u h ↦ G.graph.loopless.irrefl u h.1⟩

lemma eoptActiveSubgraph_le (E_opt : Set (Sym2 V)) (σ : G.Profile) :
    G.eoptActiveSubgraph E_opt σ ≤ G.graph :=
  fun _ _ h ↦ h.1

lemma mem_eoptActiveSubgraph_of_mem_profile (E_opt : Set (Sym2 V)) (σ : G.Profile)
    (i : Player) {e : Sym2 V} (he : e ∈ (σ i).1.edges) :
    e ∈ (G.eoptActiveSubgraph E_opt σ).edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    exact ⟨Walk.edges_subset_edgeSet (σ i).1 he,
      Or.inl ⟨i, (G.mem_pathEdgeFinset (σ i) s(u, v)).mpr he⟩⟩

lemma eoptActiveSubgraph_reachable (E_opt : Set (Sym2 V)) (σ : G.Profile) (i : Player) :
    (G.eoptActiveSubgraph E_opt σ).Reachable (G.src i) (G.dst i) :=
  ⟨(σ i).1.transfer (G.eoptActiveSubgraph E_opt σ)
    (fun _ he ↦ G.mem_eoptActiveSubgraph_of_mem_profile E_opt σ i he)⟩

/-- Every `IsEoptLocalMin E_opt σ` profile restricts to a pure Nash equilibrium of the subgame on
`eoptActiveSubgraph E_opt σ`. -/
theorem isPureNash_restrictProfile_eoptActiveSubgraph
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ) :
    let H := G.eoptActiveSubgraph E_opt σ
    let hreach := G.eoptActiveSubgraph_reachable E_opt σ
    (G.restrictGame H hreach).IsPureNash
      (G.restrictProfile H hreach σ
        (fun i _ he ↦ G.mem_eoptActiveSubgraph_of_mem_profile E_opt σ i he)) := by
  intro H hreach i p'_H
  let hH := G.eoptActiveSubgraph_le E_opt σ
  let σ_H := G.restrictProfile H hreach σ
    (fun j _ he ↦ G.mem_eoptActiveSubgraph_of_mem_profile E_opt σ j he)
  let p' : G.graph.Path (G.src i) (G.dst i) := G.liftPath hH p'_H
  let τ : G.Profile := Function.update σ i p'
  have hlift_σ : G.liftProfile hH hreach σ_H = σ :=
    G.liftProfile_restrictProfile hH hreach σ _
  have hlift_upd : G.liftProfile hH hreach (Function.update σ_H i p'_H) = τ := by
    funext j
    by_cases hji : j = i
    · subst hji
      simp [τ, p', liftProfile, Function.update_self]
    · have h1 : Function.update σ_H i p'_H j = σ_H j := Function.update_of_ne hji _ _
      have h2 : τ j = σ j := Function.update_of_ne hji _ _
      rw [show G.liftProfile hH hreach (Function.update σ_H i p'_H) j =
          G.liftPath hH (Function.update σ_H i p'_H j) from rfl, h1, h2]
      exact (congrFun hlift_σ j)
  have hconf : G.EoptConfined E_opt σ τ := by
    intro p e he
    by_cases hpi : p = i
    · subst hpi
      rw [show τ p = p' from Function.update_self p p' σ] at he
      have he_H : e ∈ (G.restrictGame H hreach).pathEdgeFinset p'_H := by
        rwa [← G.pathEdgeFinset_liftPath hH hreach p'_H]
      have hedg : e ∈ p'_H.1.edges :=
        ((G.restrictGame H hreach).mem_pathEdgeFinset p'_H e).mp he_H
      have hmem : e ∈ H.edgeSet := Walk.edges_subset_edgeSet p'_H.1 hedg
      induction e using Sym2.ind with
      | _ u v => exact hmem.2
    · rw [show τ p = σ p from Function.update_of_ne hpi p' σ] at he
      exact Or.inl ⟨p, he⟩
  have hpot := hmin τ hconf
  have hexact := G.rosenthalPotential_update_sub σ i p'
  have hpay_G : G.playerCost σ i ≤ G.playerCost τ i := by linarith
  have h1 : (G.restrictGame H hreach).playerCost σ_H i = G.playerCost σ i := by
    rw [← G.playerCost_liftProfile hH hreach σ_H i, hlift_σ]
  have h2 :
      (G.restrictGame H hreach).playerCost (Function.update σ_H i p'_H) i =
        G.playerCost τ i := by
    rw [← G.playerCost_liftProfile hH hreach (Function.update σ_H i p'_H) i, hlift_upd]
  linarith

/-- At any `IsEoptLocalMin E_opt σ` profile of a multicast game, any two active visitors `i, j` of
vertex `u` pay identical remaining shared suffix cost from `u` to the common sink. -/
lemma isEoptLocalMin_shared_vertex_suffix_eq
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    {i j : Player} (hdst : G.dst i = G.dst j)
    {u : V} (hui : u ∈ (σ i).1.support) (huj : u ∈ (σ j).1.support) :
    G.walkSharedPay σ ((σ i).1.dropUntil u hui) =
      G.walkSharedPay σ ((σ j).1.dropUntil u huj) ∧
    ∀ e ∈ ((σ j).1.dropUntil u huj).edges, 0 < G.cost e → e ∈ G.pathEdgeFinset (σ i) := by
  let H := G.eoptActiveSubgraph E_opt σ
  let hH := G.eoptActiveSubgraph_le E_opt σ
  let hreach := G.eoptActiveSubgraph_reachable E_opt σ
  let GH := G.restrictGame H hreach
  let hσH : ∀ p : Player, ∀ e ∈ (σ p).1.edges, e ∈ H.edgeSet :=
    fun p _ he ↦ G.mem_eoptActiveSubgraph_of_mem_profile E_opt σ p he
  let σH := G.restrictProfile H hreach σ hσH
  have hnashH : GH.IsPureNash σH := G.isPureNash_restrictProfile_eoptActiveSubgraph hmin
  have hlift : G.liftProfile hH hreach σH = σ := G.liftProfile_restrictProfile hH hreach σ hσH
  have hwalk_sup :
      ∀ {x y : V} (w : G.graph.Walk x y) (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet),
        (w.transfer H hw).support = w.support := by
    intro x y w hw
    induction w with
    | nil => rfl
    | cons _ rest ih =>
      simp only [Walk.transfer, Walk.support_cons]
      exact congrArg _ (ih _)
  have huiH : u ∈ (σH i).1.support := by
    show u ∈ ((σ i).1.transfer H (hσH i)).support
    rwa [hwalk_sup]
  have hujH : u ∈ (σH j).1.support := by
    show u ∈ ((σ j).1.transfer H (hσH j)).support
    rwa [hwalk_sup]
  have htr_edg :
      ∀ {x y : V} (w : G.graph.Walk x y) (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet),
        (w.transfer H hw).edges = w.edges := by
    intro x y w hw
    induction w with
    | nil => rfl
    | cons _ rest ih =>
      simp only [Walk.transfer, Walk.edges_cons]
      exact congrArg _ (ih _)
  have hdrop_edg :
      ∀ {x y : V} (w : G.graph.Walk x y) (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet)
        (huw : u ∈ w.support) (huwH : u ∈ (w.transfer H hw).support),
        ((w.transfer H hw).dropUntil u huwH).edges = (w.dropUntil u huw).edges := by
    intro x y w hw huw huwH
    induction w with
    | @nil x₀ =>
      have hxu : x₀ = u := (List.mem_singleton.mp huw).symm
      subst hxu
      simp [Walk.transfer, Walk.dropUntil]
    | @cons a b c hadj rest ih =>
      by_cases hau : a = u
      · subst hau
        simp only [Walk.transfer, Walk.dropUntil, ↓reduceDIte, Walk.edges_cons]
        exact congrArg _ (htr_edg rest _)
      · simp only [Walk.transfer, Walk.dropUntil, hau, ↓reduceDIte]
        exact ih _ _ _
  have hsh_eq :
      ∀ (p : Player) (hup : u ∈ (σ p).1.support) (hupH : u ∈ (σH p).1.support),
        GH.walkSharedPay σH ((σH p).1.dropUntil u hupH) =
          G.walkSharedPay σ ((σ p).1.dropUntil u hup) := by
    intro p hup hupH
    unfold walkSharedPay
    have hedg := hdrop_edg (σ p).1 (hσH p) hup hupH
    have hload : ∀ e : Sym2 V, GH.edgeLoad σH e = G.edgeLoad σ e := by
      intro e
      rw [← G.edgeLoad_liftProfile hH hreach σH e, hlift]
    change (∑ e ∈ (((σ p).1.transfer H (hσH p)).dropUntil u hupH).edges.toFinset,
        G.cost e / (GH.edgeLoad σH e : ℝ)) =
      ∑ e ∈ ((σ p).1.dropUntil u hup).edges.toFinset,
        G.cost e / (G.edgeLoad σ e : ℝ)
    rw [hedg]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [hload e]
  obtain ⟨hpayH, hmemH⟩ := GH.multicast_nash_shared_vertex_suffix_eq hnashH hdst huiH hujH
  refine ⟨?_, ?_⟩
  · rw [← hsh_eq i hui huiH, ← hsh_eq j huj hujH]
    exact hpayH
  · intro e he hc
    have heH : e ∈ ((σH j).1.dropUntil u hujH).edges := by
      show e ∈ (((σ j).1.transfer H (hσH j)).dropUntil u hujH).edges
      rwa [hdrop_edg (σ j).1 (hσH j) huj hujH]
    have hmem_i := hmemH e heH hc
    change e ∈ (G.restrictGame H hreach).pathEdgeFinset
      (G.restrictPath H (σ i) (hσH i)) at hmem_i
    rwa [G.pathEdgeFinset_restrictPath H hreach (σ i) (hσH i)] at hmem_i

/-- At any `IsEoptLocalMin E_opt σ` profile of a multicast game, `activeVertexPotential σ u` equals
every visiting player's remaining shared suffix payment from `u` to the sink. -/
lemma isEoptLocalMin_activeVertexPotential_eq_of_mem
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (hmult2 : ∀ a b : Player, G.dst a = G.dst b)
    (i : Player) {u : V} (hui : u ∈ (σ i).1.support) :
    G.activeVertexPotential σ u = G.walkSharedPay σ ((σ i).1.dropUntil u hui) := by
  have hex : ∃ j : Player, u ∈ (σ j).1.support := ⟨i, hui⟩
  unfold activeVertexPotential
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (G.isEoptLocalMin_shared_vertex_suffix_eq hmin (hmult2 hex.choose i) hex.choose_spec hui).1

/-- **Strict Rooted Arborescence Theorem for `IsEoptLocalMin` Profiles**:
In a strictly positive-cost multicast game (`∀ e ∈ G.graph.edgeSet, 0 < G.cost e`,
`∀ i, G.dst i = r`) at *any* `IsEoptLocalMin E_opt σ` profile (even before full pure Nash
equilibrium is reached!), every active vertex `u ≠ r` already has a *unique* outgoing active step
`v` shared by all players visiting `u`, with strictly decreasing `activeVertexPotential`. This
eliminates explicit `MakeTree` cycle-breaking along homogenized trajectories. -/
theorem isEoptLocalMin_posCost_unique_next
    (hpos : ∀ e : Sym2 V, e ∈ G.graph.edgeSet → 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    {u : V} (hact : G.IsActiveVertex σ u) (hne : u ≠ r) :
    ∃! v : V,
      G.graph.Adj u v ∧
      G.IsActiveVertex σ v ∧
      0 < G.edgeLoad σ s(u, v) ∧
      G.activeVertexPotential σ v < G.activeVertexPotential σ u ∧
      ∀ (i : Player) (hui : u ∈ (σ i).1.support),
        ∃ (hvi : v ∈ (σ i).1.support) (hadj : G.graph.Adj u v),
          (σ i).1.dropUntil u hui = Walk.cons hadj ((σ i).1.dropUntil v hvi) := by
  obtain ⟨i₀, hui₀⟩ := hact
  have hne_i₀ : u ≠ G.dst i₀ := by rwa [hmulticast i₀]
  obtain ⟨v₀, hvi₀, hadj₀, hdrop₀⟩ := G.dropUntil_eq_cons_of_ne_dst σ i₀ hui₀ hne_i₀
  have hmult2 : ∀ a b : Player, G.dst a = G.dst b :=
    fun a b ↦ (hmulticast a).trans (hmulticast b).symm
  have he₀_mem : s(u, v₀) ∈ G.pathEdgeFinset (σ i₀) := by
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ i₀).1 hui₀, Walk.edges_append, hdrop₀]
    simp
  have hl₀_pos : 0 < G.edgeLoad σ s(u, v₀) := G.edgeLoad_pos_of_mem he₀_mem
  have hc₀_pos : 0 < G.cost s(u, v₀) := hpos s(u, v₀) hadj₀
  have hπ_lt : G.activeVertexPotential σ v₀ < G.activeVertexPotential σ u := by
    have hπu := G.isEoptLocalMin_activeVertexPotential_eq_of_mem hmin hmult2 i₀ hui₀
    have hπv := G.isEoptLocalMin_activeVertexPotential_eq_of_mem hmin hmult2 i₀ hvi₀
    have hpath_du : ((σ i₀).1.dropUntil u hui₀).IsPath := (σ i₀).2.dropUntil hui₀
    rw [hdrop₀] at hπu hpath_du
    rw [G.walkSharedPay_cons_of_isPath σ hadj₀ _ hpath_du, ← hπv] at hπu
    have hcast : (0 : ℝ) < (G.edgeLoad σ s(u, v₀) : ℝ) := by exact_mod_cast hl₀_pos
    have hshare_pos : 0 < G.cost s(u, v₀) / (G.edgeLoad σ s(u, v₀) : ℝ) := div_pos hc₀_pos hcast
    linarith
  have hall_players :
      ∀ (i : Player) (hui : u ∈ (σ i).1.support),
        ∃ (hvi : v₀ ∈ (σ i).1.support) (hadj : G.graph.Adj u v₀),
          (σ i).1.dropUntil u hui = Walk.cons hadj ((σ i).1.dropUntil v₀ hvi) := by
    intro i hui
    have hne_i : u ≠ G.dst i := by rwa [hmulticast i]
    obtain ⟨v₁, hvi₁, hadj₁, hdrop₁⟩ := G.dropUntil_eq_cons_of_ne_dst σ i hui hne_i
    have he₁_in_Si : s(u, v₁) ∈ ((σ i).1.dropUntil u hui).edges := by rw [hdrop₁]; simp
    have hc₁_pos : 0 < G.cost s(u, v₁) := hpos s(u, v₁) hadj₁
    have he₁_in_i₀ : s(u, v₁) ∈ G.pathEdgeFinset (σ i₀) :=
      (G.isEoptLocalMin_shared_vertex_suffix_eq hmin (hmult2 i₀ i) hui₀ hui).2
        s(u, v₁) he₁_in_Si hc₁_pos
    have he₁_edg : s(u, v₁) ∈ (σ i₀).1.edges :=
      (G.mem_pathEdgeFinset (σ i₀) s(u, v₁)).mp he₁_in_i₀
    obtain ⟨hx, hy, hadj_xy, hcase⟩ :=
      isPath_dropUntil_edge_dichotomy (σ i₀).2 he₁_edg
    rcases hcase with hfwd | hbwd
    · have h1 : (σ i₀).1.dropUntil u hx = (σ i₀).1.dropUntil u hui₀ := rfl
      rw [h1, hdrop₀] at hfwd
      have hv_eq : v₀ = v₁ := by
        injection hfwd with h_v _
      subst hv_eq
      exact ⟨hvi₁, hadj₁, hdrop₁⟩
    · exfalso
      have hπy := G.isEoptLocalMin_activeVertexPotential_eq_of_mem hmin hmult2 i₀ hy
      have hπu := G.isEoptLocalMin_activeVertexPotential_eq_of_mem hmin hmult2 i₀ hx
      have hpath_y : ((σ i₀).1.dropUntil v₁ hy).IsPath := (σ i₀).2.dropUntil hy
      rw [hbwd] at hπy hpath_y
      rw [G.walkSharedPay_cons_of_isPath σ hadj_xy.symm _ hpath_y, ← hπu] at hπy
      have hl1 : 0 < G.edgeLoad σ s(v₁, u) := by
        rw [Sym2.eq_swap]; exact G.edgeLoad_pos_of_mem he₁_in_i₀
      have hc₁'_pos : 0 < G.cost s(v₁, u) := by
        rw [Sym2.eq_swap]; exact hc₁_pos
      have hsh1 : 0 < G.cost s(v₁, u) / (G.edgeLoad σ s(v₁, u) : ℝ) :=
        div_pos hc₁'_pos (by exact_mod_cast hl1)
      have hπ_u_lt_y : G.activeVertexPotential σ u < G.activeVertexPotential σ v₁ := by linarith
      have hπu' := G.isEoptLocalMin_activeVertexPotential_eq_of_mem hmin hmult2 i hui
      have hπy' := G.isEoptLocalMin_activeVertexPotential_eq_of_mem hmin hmult2 i hvi₁
      have hpath_i : ((σ i).1.dropUntil u hui).IsPath := (σ i).2.dropUntil hui
      rw [hdrop₁] at hπu' hpath_i
      rw [G.walkSharedPay_cons_of_isPath σ hadj₁ _ hpath_i, ← hπy'] at hπu'
      have hl2 : 0 < G.edgeLoad σ s(u, v₁) := G.edgeLoad_pos_of_mem he₁_in_i₀
      have hsh2 : 0 < G.cost s(u, v₁) / (G.edgeLoad σ s(u, v₁) : ℝ) :=
        div_pos hc₁_pos (by exact_mod_cast hl2)
      linarith
  refine ⟨v₀, ⟨hadj₀, ⟨i₀, hvi₀⟩, hl₀_pos, hπ_lt, hall_players⟩, ?_⟩
  intro v' ⟨_, _, _, _, hall'⟩
  obtain ⟨hv', hadj', hdrop'⟩ := hall' i₀ hui₀
  rw [hdrop₀] at hdrop'
  have hfst : ∀ {a b : V} (p : G.graph.Walk a b), p.support.head? = some a :=
    fun p ↦ by cases p <;> simp
  have hhead := congrArg (fun p ↦ p.support.tail.head?) hdrop'
  rw [Walk.support_cons, Walk.support_cons, List.tail_cons, List.tail_cons,
    hfst, hfst, Option.some.injEq] at hhead
  exact hhead.symm

private lemma walk_split_last_bad_edge
    (G : ShapleyNetworkGame V Player) (P_safe : Sym2 V → Prop) :
    ∀ {x y : V} (W : G.graph.Walk x y),
      (∃ e ∈ W.edges, ¬ P_safe e) →
      ∃ (a₀ b₀ : V) (P_before : G.graph.Walk x a₀) (hadj : G.graph.Adj a₀ b₀)
        (P_after : G.graph.Walk b₀ y),
        W = P_before.append (Walk.cons hadj P_after) ∧
        ¬ P_safe s(a₀, b₀) ∧
        (∀ e ∈ P_after.edges, P_safe e)
  | _, _, .nil, h => by simp at h
  | _, _, .cons hadj rest, h => by
    by_cases hrest : ∃ e ∈ rest.edges, ¬ P_safe e
    · obtain ⟨a₀, b₀, P_before, hadj_bad, P_after, heq, hbad, hafter⟩ :=
        walk_split_last_bad_edge G P_safe rest hrest
      exact ⟨a₀, b₀, Walk.cons hadj P_before, hadj_bad, P_after,
        by rw [Walk.cons_append, heq], hbad, hafter⟩
    · push Not at hrest
      rcases h with ⟨e, he_mem, hnot⟩
      simp only [Walk.edges_cons, List.mem_cons] at he_mem
      rcases he_mem with rfl | he_rest
      · exact ⟨_, _, Walk.nil, hadj, rest, rfl, hnot, hrest⟩
      · exact False.elim (hnot (hrest e he_rest))

private lemma walk_split_last_active_aux (G : ShapleyNetworkGame V Player) (σ : G.Profile) :
    ∀ {x y : V} (W : G.graph.Walk x y),
      (∀ v ∈ W.support, ¬ G.IsActiveVertex σ v) ∨
      ∃ (z : V) (P₁ : G.graph.Walk x z) (E_left : G.graph.Walk z y),
        W = P₁.append E_left ∧
        G.IsActiveVertex σ z ∧
        (∀ v ∈ E_left.support.tail, ¬ G.IsActiveVertex σ v)
  | x, _, .nil => by
    by_cases hx : G.IsActiveVertex σ x
    · exact Or.inr ⟨x, Walk.nil, Walk.nil, rfl, hx, by simp⟩
    · exact Or.inl (by simp [hx])
  | x, _, .cons hadj rest => by
    rcases walk_split_last_active_aux G σ rest with hnone | ⟨z, P₁, E_left, heq, hz, htail⟩
    · by_cases hx : G.IsActiveVertex σ x
      · exact Or.inr ⟨x, Walk.nil, Walk.cons hadj rest, rfl, hx, by simpa using hnone⟩
      · refine Or.inl ?_
        intro v hv
        simp only [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv_rest
        · exact hx
        · exact hnone v hv_rest
    · exact Or.inr ⟨z, Walk.cons hadj P₁, E_left, by rw [Walk.cons_append, heq], hz, htail⟩

private lemma walk_split_first_active_aux (G : ShapleyNetworkGame V Player) (σ : G.Profile) :
    ∀ {x y : V} (W : G.graph.Walk x y),
      G.IsActiveVertex σ y →
      ∃ (w : V) (E_right : G.graph.Walk x w) (P₃ : G.graph.Walk w y),
        W = E_right.append P₃ ∧
        G.IsActiveVertex σ w ∧
        (∀ v ∈ E_right.support, v = w ∨ ¬ G.IsActiveVertex σ v)
  | x, _, .nil, hy => ⟨x, Walk.nil, Walk.nil, rfl, hy, by simp⟩
  | x, _, .cons hadj rest, hy => by
    by_cases hx : G.IsActiveVertex σ x
    · exact ⟨x, Walk.nil, Walk.cons hadj rest, rfl, hx, by simp⟩
    · obtain ⟨w, E_right, P₃, heq, hw, hsup⟩ := walk_split_first_active_aux G σ rest hy
      refine ⟨w, Walk.cons hadj E_right, P₃, by rw [Walk.cons_append, heq], hw, ?_⟩
      intro v hv
      simp only [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv_rest
      · exact Or.inr hx
      · exact hsup v hv_rest

/-- **General-Graph Single-Ear Critical Deviation Theorem** (generalizing Freeman, Haney, and
Panigrahi 2016, Lemma 10 from quasi-bipartite graphs to arbitrary undirected graphs):
In any multicast game (`∀ i, G.dst i = r`), whenever `σ` is `IsEoptLocalMin E_opt σ` but not a pure
Nash equilibrium of `G`, there exist active vertices `z, w` of `σ`, an active user `u` of `z`, and
a *single* simple zero-load critical ear `E_ear : G.graph.Walk z w` (`E_ear.IsPath`) together with
a safe continuation `P₃ : G.graph.Walk w (G.dst u)` supported entirely in `supp(σ) ∪ E_opt`, such
that:
1. every edge of `E_ear` has load `0` in `σ` (`∀ e ∈ E_ear.edges, G.edgeLoad σ e = 0`),
2. at least one edge of `E_ear` lies outside `E_opt` (`∃ e ∈ E_ear.edges, e ∉ E_opt`),
3. every internal vertex of `E_ear` is inactive in `σ`
   (`∀ v ∈ E_ear.support, v = z ∨ v = w ∨ ¬ G.IsActiveVertex σ v`), and
4. switching player `u` to `(((σ u).1.takeUntil z hu).append (E_ear.append P₃)).toPath` strictly
   decreases `playerCost` and `rosenthalPotential` while introducing external edges *only* from
   `E_ear`. -/
theorem exists_single_zeroLoad_ear_of_isEoptLocalMin_not_nash
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile}
    (hmin : G.IsEoptLocalMin E_opt σ) (hnot_nash : ¬ G.IsPureNash σ) :
    ∃ (u : Player) (z w : V) (hu : z ∈ (σ u).1.support)
      (_ : G.IsActiveVertex σ w)
      (E_ear : G.graph.Walk z w) (P₃ : G.graph.Walk w (G.dst u)),
      E_ear.IsPath ∧
      (∀ e ∈ E_ear.edges, G.edgeLoad σ e = 0) ∧
      (∃ e ∈ E_ear.edges, e ∉ E_opt) ∧
      (∀ v ∈ E_ear.support, v = z ∨ v = w ∨ ¬ G.IsActiveVertex σ v) ∧
      (∀ e ∈ P₃.edges, (∃ p : Player, e ∈ G.pathEdgeFinset (σ p)) ∨ e ∈ E_opt) ∧
      let p_u' := (((σ u).1.takeUntil z hu).append (E_ear.append P₃)).toPath
      G.playerCost (Function.update σ u p_u') u < G.playerCost σ u ∧
      G.rosenthalPotential (Function.update σ u p_u') < G.rosenthalPotential σ := by
  let P_safe : Sym2 V → Prop := fun e ↦
    (∃ p : Player, e ∈ G.pathEdgeFinset (σ p)) ∨ e ∈ E_opt
  let E_safe : Finset (Sym2 V) := G.graph.edgeFinset.filter P_safe
  have hmem_Esafe : ∀ e ∈ G.graph.edgeFinset, e ∈ E_safe ↔ P_safe e := by
    intro e he; simp [E_safe, he]
  -- Extract some player `q₀` and improving path `p₀'` from `¬ G.IsPureNash σ`
  unfold IsPureNash at hnot_nash
  push Not at hnot_nash
  obtain ⟨q₀, p₀', himp₀⟩ := hnot_nash
  -- Prove by strong induction on `k = (G.pathEdgeFinset p' \ E_safe).card`!
  suffices hstrong :
      ∀ (k : ℕ) (q : Player) (p' : G.graph.Path (G.src q) (G.dst q)),
        (G.pathEdgeFinset p' \ E_safe).card = k →
        G.playerCost (Function.update σ q p') q < G.playerCost σ q →
        ∃ (u : Player) (z w : V) (hu : z ∈ (σ u).1.support)
          (_ : G.IsActiveVertex σ w)
          (E_ear : G.graph.Walk z w) (P₃ : G.graph.Walk w (G.dst u)),
          E_ear.IsPath ∧
          (∀ e ∈ E_ear.edges, G.edgeLoad σ e = 0) ∧
          (∃ e ∈ E_ear.edges, e ∉ E_opt) ∧
          (∀ v ∈ E_ear.support, v = z ∨ v = w ∨ ¬ G.IsActiveVertex σ v) ∧
          (∀ e ∈ P₃.edges, P_safe e) ∧
          let p_u' := (((σ u).1.takeUntil z hu).append (E_ear.append P₃)).toPath
          G.playerCost (Function.update σ u p_u') u < G.playerCost σ u ∧
          G.rosenthalPotential (Function.update σ u p_u') < G.rosenthalPotential σ by
    exact hstrong _ q₀ p₀' rfl himp₀
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro q p' hk himp
    -- `p'` must contain at least one edge `¬ P_safe e`, otherwise `update σ q p'` is `EoptConfined`!
    have hex_bad : ∃ e ∈ p'.1.edges, ¬ P_safe e := by
      by_contra hno
      push Not at hno
      have hconf : G.EoptConfined E_opt σ (Function.update σ q p') := by
        intro p e he
        by_cases hpq : p = q
        · subst hpq
          rw [Function.update_self] at he
          exact hno e ((G.mem_pathEdgeFinset p' e).mp he)
        · rw [Function.update_of_ne hpq] at he
          exact Or.inl ⟨p, he⟩
      have hpot := hmin _ hconf
      have hexact := G.rosenthalPotential_update_sub σ q p'
      linarith
    obtain ⟨a₀, b₀, P_before, hadj_bad, P_after, hp'_eq1, hbad_e, hafter_safe⟩ :=
      walk_split_last_bad_edge G P_safe p'.1 hex_bad
    have hsrc_act : G.IsActiveVertex σ (G.src q) := ⟨q, Walk.start_mem_support (σ q).1⟩
    have hdst_act : G.IsActiveVertex σ (G.dst q) := ⟨q, Walk.end_mem_support (σ q).1⟩
    rcases walk_split_last_active_aux G σ P_before with hnone_bef | ⟨z, P₁, E_left, hbef_eq, hz_act, hleft_inact⟩
    · exact False.elim (hnone_bef (G.src q) (Walk.start_mem_support P_before) hsrc_act)
    obtain ⟨w, E_right, P₃, haft_eq, hw_act, hright_inact⟩ :=
      walk_split_first_active_aux G σ P_after hdst_act
    let E_ear : G.graph.Walk z w := E_left.append (Walk.cons hadj_bad E_right)
    have hp'_eq : p'.1 = P₁.append (E_ear.append P₃) := by
      rw [hp'_eq1, hbef_eq, haft_eq]
      dsimp only [E_ear]
      rw [Walk.append_assoc, Walk.append_assoc,
        ← Walk.append_assoc (P₁.append E_left), Walk.cons_append]
    have hEar_path : E_ear.IsPath := by
      have hp123 : (P₁.append (E_ear.append P₃)).IsPath := hp'_eq ▸ p'.2
      exact (hp123.of_append_right).of_append_left
    -- All internal vertices of `E_ear` are inactive in `σ`!
    have hEar_int : ∀ v ∈ E_ear.support, v = z ∨ v = w ∨ ¬ G.IsActiveVertex σ v := by
      intro v hv
      dsimp only [E_ear] at hv
      rw [Walk.support_append, List.mem_append] at hv
      rcases hv with hv_l | hv_r
      · cases E_left with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hv_l
          exact Or.inl hv_l
        | cons _ rest_l =>
          simp only [Walk.support_cons, List.mem_cons] at hv_l
          rcases hv_l with rfl | hv_tl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (hleft_inact v hv_tl))
      ·-- `hv_r : v ∈ (Walk.cons hadj_bad E_right).support.tail` (which equals `E_right.support`!)
        simp only [Walk.support_cons, List.tail_cons] at hv_r
        rcases hright_inact v hv_r with rfl | hnot_v
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hnot_v)
    -- Every edge of `E_ear` has load `0` in `σ`!
    have hEar_zero : ∀ e ∈ E_ear.edges, G.edgeLoad σ e = 0 := by
      have hzero_of_inact :
          ∀ {x y : V}, ¬ G.IsActiveVertex σ x → G.edgeLoad σ s(x, y) = 0 := by
        intro x y hnot_act
        by_contra hne0
        have hpos_l : 0 < G.edgeLoad σ s(x, y) := Nat.pos_of_ne_zero hne0
        unfold ShapleyNetworkGame.edgeLoad at hpos_l
        obtain ⟨i, hi⟩ := card_pos.mp hpos_l
        have himem := (mem_filter.mp hi).2
        have hedg := (G.mem_pathEdgeFinset (σ i) s(x, y)).mp himem
        exact hnot_act ⟨i, Walk.fst_mem_support_of_mem_edges (σ i).1 hedg⟩
      intro e he
      dsimp only [E_ear] at he
      rw [Walk.edges_append, List.mem_append] at he
      rcases he with he_l | he_r
      · -- `e ∈ E_left.edges`: every edge of `E_left` has its second endpoint in `E_left.support.tail`!
        have haux_l :
            ∀ {x y : V} (W : G.graph.Walk x y),
              (∀ v ∈ W.support.tail, ¬ G.IsActiveVertex σ v) →
              ∀ e₀ ∈ W.edges, G.edgeLoad σ e₀ = 0 := by
          intro x y W htl e₀ he₀
          induction W with
          | nil => simp at he₀
          | @cons a b c hadj_ab rest_ab ih_ab =>
            simp only [Walk.edges_cons, List.mem_cons] at he₀
            simp only [Walk.support_cons, List.tail_cons] at htl
            rcases he₀ with rfl | he_rest
            · have hb_inact : ¬ G.IsActiveVertex σ b := htl b (Walk.start_mem_support rest_ab)
              rw [Sym2.eq_swap]
              exact hzero_of_inact hb_inact
            · exact ih_ab (fun v hv ↦ htl v (List.mem_of_mem_tail hv)) he_rest
        exact haux_l E_left hleft_inact e he_l
      · simp only [Walk.edges_cons, List.mem_cons] at he_r
        rcases he_r with rfl | he_rr
        · -- `e = s(a₀, b₀)` with `¬ P_safe s(a₀, b₀)`!
          by_contra hne0
          have hpos_l : 0 < G.edgeLoad σ s(a₀, b₀) := Nat.pos_of_ne_zero hne0
          unfold ShapleyNetworkGame.edgeLoad at hpos_l
          obtain ⟨i, hi⟩ := card_pos.mp hpos_l
          exact hbad_e (Or.inl ⟨i, (mem_filter.mp hi).2⟩)
        · -- `e ∈ E_right.edges`: every edge of `E_right` has its first endpoint `≠ w`? Wait: check first endpoint!
          have haux_r :
              ∀ {x y : V} (W : G.graph.Walk x y),
                W.IsPath →
                (∀ v ∈ W.support, v = y ∨ ¬ G.IsActiveVertex σ v) →
                ∀ e₀ ∈ W.edges, G.edgeLoad σ e₀ = 0 := by
            intro x y W hWp hsp e₀ he₀
            induction W with
            | nil => simp at he₀
            | @cons a b c hadj_ab rest_ab ih_ab =>
              have hne_ac : a ≠ c := by
                intro hac
                subst hac
                have hnd := hWp.support_nodup
                simp only [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (Walk.end_mem_support rest_ab)
              have ha_inact : ¬ G.IsActiveVertex σ a :=
                (hsp a (Walk.start_mem_support _)).resolve_left hne_ac
              simp only [Walk.edges_cons, List.mem_cons] at he₀
              rcases he₀ with rfl | he_rest
              · exact hzero_of_inact ha_inact
              · exact ih_ab hWp.of_cons (fun v hv ↦ hsp v (List.mem_cons_of_mem _ hv)) he_rest
          exact haux_r E_right hEar_path.of_append_right.of_cons hright_inact e he_rr
    have he_bad_in_Ear : s(a₀, b₀) ∈ E_ear.edges := by
      dsimp only [E_ear]
      rw [Walk.edges_append, List.mem_append]
      exact Or.inr List.mem_cons_self
    have hEar_not_opt : ∃ e ∈ E_ear.edges, e ∉ E_opt :=
      ⟨s(a₀, b₀), he_bad_in_Ear, fun hopt_e ↦ hbad_e (Or.inr hopt_e)⟩
    have hP₃_safe : ∀ e ∈ P₃.edges, P_safe e := by
      intro e he
      apply hafter_safe e
      rw [haft_eq, Walk.edges_append, List.mem_append]
      exact Or.inr he
    -- Transfer at `z` using active user `u` (`hu : z ∈ (σ u).1.support`)!
    obtain ⟨u, hu⟩ := hz_act
    have hdst_qu : G.dst q = G.dst u := (hmulticast q).trans (hmulticast u).symm
    let p_alt : G.graph.Path (G.src q) (G.dst q) :=
      (P₁.append (G.castDstWalk hdst_qu.symm ((σ u).1.dropUntil z hu))).toPath
    by_cases halt_imp : G.playerCost (Function.update σ q p_alt) q < G.playerCost σ q
    · -- `p_alt` has strictly fewer edges outside `E_safe` than `p'` (since `s(a₀, b₀) ∉ p_alt`)!
      have hsub_sdiff : (G.pathEdgeFinset p_alt \ E_safe) ⊂ (G.pathEdgeFinset p' \ E_safe) := by
        rw [ssubset_iff_subset_not_subset]
        refine ⟨?_, ?_⟩
        · intro e he
          rcases mem_sdiff.mp he with ⟨he_alt, hnot_safe⟩
          have hedg := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_alt e).mp he_alt)
          rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hedg
          rcases hedg with he_P₁ | he_du
          · have he_p' : e ∈ G.pathEdgeFinset p' := by
              rw [G.mem_pathEdgeFinset, hp'_eq, Walk.edges_append, List.mem_append]
              exact Or.inl he_P₁
            exact mem_sdiff.mpr ⟨he_p', hnot_safe⟩
          · exfalso
            have he_u : e ∈ G.pathEdgeFinset (σ u) := by
              rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ u).1 hu, Walk.edges_append, List.mem_append]
              exact Or.inr he_du
            have he_fin : e ∈ G.graph.edgeFinset :=
              G.graph.mem_edgeFinset.mpr (Walk.edges_subset_edgeSet (σ u).1
                ((G.mem_pathEdgeFinset (σ u) e).mp he_u))
            exact hnot_safe ((hmem_Esafe e he_fin).mpr (Or.inl ⟨u, he_u⟩))
        · intro hrev
          have hbad_in_p' : s(a₀, b₀) ∈ G.pathEdgeFinset p' \ E_safe := by
            have hin_p' : s(a₀, b₀) ∈ G.pathEdgeFinset p' := by
              rw [G.mem_pathEdgeFinset, hp'_eq, Walk.edges_append, Walk.edges_append]
              exact List.mem_append_right _ (List.mem_append_left _ he_bad_in_Ear)
            have hfin : s(a₀, b₀) ∈ G.graph.edgeFinset := G.graph.mem_edgeFinset.mpr hadj_bad
            exact mem_sdiff.mpr ⟨hin_p', fun hs ↦ hbad_e ((hmem_Esafe _ hfin).mp hs)⟩
          have hbad_in_alt : s(a₀, b₀) ∈ G.pathEdgeFinset p_alt := (mem_sdiff.mp (hrev hbad_in_p')).1
          have hedg := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_alt _).mp hbad_in_alt)
          rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hedg
          rcases hedg with he_P₁ | he_du
          · -- Contradicts `p'.2.edges_nodup` (`s(a₀, b₀)` in both `P₁` and `E_ear`)!
            have hnd : p'.1.edges.Nodup := p'.2.edges_nodup
            rw [hp'_eq, Walk.edges_append, Walk.edges_append, List.nodup_append] at hnd
            exact hnd.2.2 s(a₀, b₀) he_P₁ s(a₀, b₀) (List.mem_append_left _ he_bad_in_Ear) rfl
          · have he_u : s(a₀, b₀) ∈ G.pathEdgeFinset (σ u) := by
              rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ u).1 hu, Walk.edges_append, List.mem_append]
              exact Or.inr he_du
            exact hbad_e (Or.inl ⟨u, he_u⟩)
      have hlt_k : (G.pathEdgeFinset p_alt \ E_safe).card < k := by
        rw [← hk]; exact card_lt_card hsub_sdiff
      exact ih _ hlt_k q p_alt rfl halt_imp
    · -- `¬ halt_imp`: `improving_deviation_transfer_at_shared_vertex` gives `u`'s single-ear move!
      push Not at halt_imp
      have hlt_alt :
          G.playerCost (Function.update σ q p') q <
            G.playerCost (Function.update σ q p_alt) q := lt_of_lt_of_le himp halt_imp
      have htrans :=
        G.improving_deviation_transfer_at_shared_vertex σ hdst_qu P₁ (E_ear.append P₃) p' hp'_eq
          ((σ u).1.takeUntil z hu) ((σ u).1.dropUntil z hu) (Walk.take_spec (σ u).1 hu).symm
          hlt_alt
      let P₃_u : G.graph.Walk w (G.dst u) := G.castDstWalk hdst_qu P₃
      have hcast_app :
          ∀ {y₁ y₂ : V} (hy : y₁ = y₂) (W₂ : G.graph.Walk w y₁),
            G.castDstWalk hy (E_ear.append W₂) = E_ear.append (G.castDstWalk hy W₂) := by
        intro y₁ y₂ hy W₂
        subst hy; rfl
      rw [hcast_app hdst_qu P₃] at htrans
      let p_u' := (((σ u).1.takeUntil z hu).append (E_ear.append P₃_u)).toPath
      have hpot_lt : G.rosenthalPotential (Function.update σ u p_u') < G.rosenthalPotential σ := by
        have hex := G.rosenthalPotential_update_sub σ u p_u'
        linarith
      have hP₃_u_safe : ∀ e ∈ P₃_u.edges, P_safe e := by
        intro e he
        rw [G.castDstWalk_edges] at he
        exact hP₃_safe e he
      exact ⟨u, z, w, hu, hw_act, E_ear, P₃_u, hEar_path, hEar_zero, hEar_not_opt, hEar_int,
        hP₃_u_safe, htrans, hpot_lt⟩

end SubgameArborescenceAndCriticalEar

/-! ## 2. Two-Sided Static Harmonic Ball Homogenization & Wrap-Around Payment Cap -/

section DoubledTourHomogenization

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Given a doubled connector tour of length `2 * n` (`0 < n = Fintype.card Player`) with cyclic
player enumeration `a_mod s = a (s % n)`, connectors `Q_step s : Walk (src (a_mod s)) (src (a_mod (s + 1)))`
supported in `supp(σ) ∪ E_opt`, step cost upper bounds `walkEdgeCost (Q_step s) ≤ c_step s`,
`Ref = (range (2 * n)).filter (fun s ↦ 0 < c_step s)`, and `cls s = dyadicClass256 (c_step s)`
(`1 ≤ c_step s` on `Ref`), any `IsEoptLocalMin E_opt σ` profile satisfies the sharp two-sided
payment bound `|C(a_mod j₁) - C(a_mod j₂)| ≤ 256^α / 32` across any valid harmonic range
`[j₁, j₂]` of span `j₂ - j₁ < n`. -/
theorem isEoptLocalMin_harmonicRange_playerCost_abs_sub_le_of_lt_card
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard : 0 < Fintype.card Player)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_safe : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₁ j₂ : ℕ} (hj₂ : j₂ ≤ 2 * Fintype.card Player)
    (hspan : j₂ - j₁ < Fintype.card Player)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ j₂) :
    let n := Fintype.card Player
    |G.playerCost σ (a (j₁ % n)) - G.playerCost σ (a (j₂ % n))| ≤
      (256 : ℝ) ^ α / 32 := by
  let n := Fintype.card Player
  let m := 2 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  have hj₁₂ : j₁ ≤ j₂ := hval.1
  let k := j₂ - j₁
  have hj₂_eq : j₁ + k = j₂ := Nat.add_sub_of_le hj₁₂
  -- Helper proving `(Ico j₁ j₂ ∩ Ref)` budget `÷ 2 ≤ 256^α / 32`
  have hbud_half :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j₁ j₂) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2
    unfold harmonicIntervalBudget at hb
    linarith
  -- Injectivity of `t ↦ a ((j₁ + t) % n)` for `t ≤ k < n`!
  have hinj_seg : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k →
      a ((j₁ + x) % n) = a ((j₁ + y) % n) → x = y := by
    intro x y hx hy heq
    have hmod_eq : (j₁ + x) % n = (j₁ + y) % n :=
      hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    have hxk : x < n := lt_of_le_of_lt hx hspan
    have hyk : y < n := lt_of_le_of_lt hy hspan
    have hdx := (Nat.div_add_mod (j₁ + x) n).symm
    have hdy := (Nat.div_add_mod (j₁ + y) n).symm
    rw [hmod_eq] at hdx
    rcases lt_trichotomy ((j₁ + x) / n) ((j₁ + y) / n) with hlt | heq_q | hgt
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hm
      omega
    · rw [heq_q] at hdx
      omega
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hm
      omega
  -- Core one-directional bound given an indexing `idx : ℕ → ℕ` bijecting `range k` with `Ico j₁ j₂`!
  have hone_dir :
      ∀ (b : ℕ → Player)
        (Qb : ∀ h : ℕ, G.graph.Walk (G.src (b h)) (G.src (b (h + 1))))
        (idx : ℕ → ℕ),
        (∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b x = b y → x = y) →
        (∀ h < k, ∀ e ∈ (Qb h).edges,
          (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt) →
        (∀ h < k, G.walkEdgeCost (Qb h) ≤ c_step (idx h)) →
        (∀ h < k, idx h ∈ Ico j₁ j₂) →
        (∀ ⦃h₁ h₂ : ℕ⦄, h₁ < k → h₂ < k → idx h₁ = idx h₂ → h₁ = h₂) →
        G.playerCost σ (b 0) - G.playerCost σ (b k) ≤ (256 : ℝ) ^ α / 32 := by
    intro b Qb idx hb_inj hQb_safe hQb_cost hidx_mem hidx_inj
    let Qdst_b : ∀ h : ℕ, G.graph.Walk (G.dst (b h)) (G.dst (b (h + 1))) :=
      G.commonSinkWalk b (fun h ↦ (hmulticast (b h)).trans (hmulticast (b (h + 1))).symm)
    have hhom :=
      G.isEoptLocalMin_homogenization_bound hmin b Qb Qdst_b k hb_inj
        (fun h hh ↦ ⟨hQb_safe h hh, by simp [Qdst_b, G.commonSinkWalk_edges_empty]⟩)
    let F_act := (range k).filter fun h ↦ idx h ∈ Ref
    have hsum_filt :
        (∑ h ∈ range k,
            (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
              (G.walkEdgeCost (Qb h) + G.walkEdgeCost (Qdst_b h))) ≤
          ∑ h ∈ F_act,
            (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h) := by
      have hsplit :
          (∑ h ∈ range k,
              (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
                (G.walkEdgeCost (Qb h) + G.walkEdgeCost (Qdst_b h))) =
            ∑ h ∈ range k,
              if idx h ∈ Ref then
                (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qb h)
              else 0 := by
        refine sum_congr rfl fun h hh ↦ ?_
        have hlt_k : h < k := mem_range.mp hh
        rw [show G.walkEdgeCost (Qdst_b h) = 0 from G.walkEdgeCost_commonSinkWalk _ _ h, add_zero]
        by_cases href : idx h ∈ Ref
        · simp [href]
        · simp only [href, ↓reduceIte]
          have hidx_lt_m : idx h < m := lt_of_lt_of_le (mem_Ico.mp (hidx_mem h hlt_k)).2 hj₂
          have hnot_pos : ¬ (0 < c_step (idx h)) := fun hp ↦
            href (mem_filter.mpr ⟨mem_range.mpr hidx_lt_m, hp⟩)
          have hc0 : c_step (idx h) = 0 :=
            le_antisymm (le_of_not_gt hnot_pos) (hc_nn (idx h) hidx_lt_m)
          have hwe0 : G.walkEdgeCost (Qb h) = 0 :=
            le_antisymm ((hQb_cost h hlt_k).trans_eq hc0) (G.walkEdgeCost_nonneg _)
          rw [hwe0, mul_zero]
      rw [hsplit, ← sum_filter]
      refine sum_le_sum fun h hh ↦ ?_
      have hlt_k : h < k := mem_range.mp (mem_of_mem_filter _ hh)
      exact mul_le_mul_of_nonneg_left (hQb_cost h hlt_k)
        (div_nonneg (harmonicSum_nonneg _) (by positivity))
    -- Group `F_act` by `cls (idx h) ∈ range (α - 1)`!
    have hmaps : ∀ h ∈ F_act, cls (idx h) ∈ range (α - 1) := by
      intro h hh
      rcases mem_filter.mp hh with ⟨hrk, href⟩
      have hico := hidx_mem h (mem_range.mp hrk)
      have hcls2 : cls (idx h) + 2 ≤ α := hval.2.1 (idx h) (mem_inter.mpr ⟨hico, href⟩)
      exact mem_range.mpr (by omega)
    have hfib :=
      sum_fiberwise_of_maps_to hmaps
        (fun h ↦ (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h))
    rw [← hfib] at hsum_filt
    have hfib_le :
        (∑ β ∈ range (α - 1),
            ∑ h ∈ F_act.filter (fun x ↦ cls (idx x) = β),
              (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h)) ≤
          ∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j₁ j₂) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      refine sum_le_sum fun β _ ↦ ?_
      let F_β := F_act.filter fun x ↦ cls (idx x) = β
      have h1 :
          (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h)) ≤
            ∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * (256 : ℝ) ^ (β + 1) := by
        refine sum_le_sum fun h hh ↦ ?_
        rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨_, href⟩
        rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
        have hone_c : 1 ≤ c_step (idx h) := hc_one (idx h) (mem_range.mp hrm) hpos_c
        have hlt_256 := (dyadicClass256_spec hone_c).2
        change c_step (idx h) < (256 : ℝ) ^ (cls (idx h) + 1) at hlt_256
        rw [hcls_eq] at hlt_256
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256)
          (div_nonneg (harmonicSum_nonneg _) (by positivity))
      rw [← sum_mul] at h1
      have hrearr := weighted_harmonic_rearrangement_le F_β
      have hcard_le :
          F_β.card ≤ (((Ico j₁ j₂) ∩ Ref).filter fun s ↦ cls s = β).card := by
        have himg_sub :
            F_β.image idx ⊆ ((Ico j₁ j₂) ∩ Ref).filter fun s ↦ cls s = β := by
          intro s hs
          obtain ⟨h, hh, rfl⟩ := mem_image.mp hs
          rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
          rcases mem_filter.mp hFact with ⟨hrk, href⟩
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨hidx_mem h (mem_range.mp hrk), href⟩, hcls_eq⟩
        have hinj_on : Set.InjOn idx (↑F_β : Set ℕ) := by
          intro h₁ hh₁ h₂ hh₂ heq
          have hk₁ := mem_range.mp (mem_of_mem_filter _ (mem_of_mem_filter _ hh₁))
          have hk₂ := mem_range.mp (mem_of_mem_filter _ (mem_of_mem_filter _ hh₂))
          exact hidx_inj hk₁ hk₂ heq
        rw [← card_image_of_injOn hinj_on]
        exact card_le_card himg_sub
      have hH_le :
          (harmonicSum F_β.card) ^ 2 ≤
            (harmonicSum ((((Ico j₁ j₂) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
        have hm := harmonicSum_mono hcard_le
        have hnn := harmonicSum_nonneg F_β.card
        nlinarith
      calc (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h))
          ≤ (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1))) * (256 : ℝ) ^ (β + 1) := h1
        _ ≤ (harmonicSum F_β.card) ^ 2 * (256 : ℝ) ^ (β + 1) :=
            mul_le_mul_of_nonneg_right hrearr (by positivity)
        _ = (256 : ℝ) ^ (β + 1) * (harmonicSum F_β.card) ^ 2 := mul_comm _ _
        _ ≤ (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j₁ j₂) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
    linarith
  -- Apply `hone_dir` forward (`j₁ → j₂`) and backward (`j₂ → j₁`)!
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · -- Backward direction (`j₂ → j₁`, proving `-(256^α / 32) ≤ C(j₁) - C(j₂)`, i.e. `C(j₂) - C(j₁) ≤ 256^α / 32`):
    let b_rev : ℕ → Player := fun t ↦ a ((j₁ + (k - min t k)) % n)
    let idx_rev : ℕ → ℕ := fun h ↦ j₁ + (k - 1 - h)
    let Qb_rev : ∀ h : ℕ, G.graph.Walk (G.src (b_rev h)) (G.src (b_rev (h + 1))) := fun h ↦
      if hh : h < k then
        have h1 : j₁ + (k - min h k) = idx_rev h + 1 := by
          dsimp only [idx_rev]; rw [Nat.min_eq_left (Nat.le_of_lt hh)]; omega
        have h2 : j₁ + (k - min (h + 1) k) = idx_rev h := by
          dsimp only [idx_rev]; rw [Nat.min_eq_left (Nat.succ_le_of_lt hh)]; omega
        G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h2.symm)
          ((G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h1.symm)
            (Q_step (idx_rev h)))).reverse
      else
        have h1 : min h k = k := Nat.min_eq_right (Nat.le_of_not_lt hh)
        have h2 : min (h + 1) k = k := Nat.min_eq_right (by omega)
        G.castDstWalk (by dsimp only [b_rev]; rw [h1, h2]) Walk.nil
    have hbrev_inj : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b_rev x = b_rev y → x = y := by
      intro x y hx hy heq
      dsimp only [b_rev] at heq
      rw [Nat.min_eq_left hx, Nat.min_eq_left hy] at heq
      have hsub_eq := hinj_seg (Nat.sub_le k x) (Nat.sub_le k y) heq
      omega
    have hQb_rev_safe : ∀ h < k, ∀ e ∈ (Qb_rev h).edges,
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt := by
      intro h hh e he
      dsimp only [Qb_rev] at he
      rw [dite_eq_left_of_eq_true (eq_true hh), G.castDstWalk_edges, Walk.edges_reverse,
        G.castDstWalk_edges, List.mem_reverse] at he
      have hlt_m : idx_rev h < m := by dsimp only [idx_rev]; omega
      exact hQ_safe (idx_rev h) hlt_m e he
    have hQb_rev_cost : ∀ h < k, G.walkEdgeCost (Qb_rev h) ≤ c_step (idx_rev h) := by
      intro h hh
      have hedg : (Qb_rev h).edges.toFinset = (Q_step (idx_rev h)).edges.toFinset := by
        ext e
        simp only [List.mem_toFinset, Qb_rev, dite_eq_left_of_eq_true (eq_true hh),
          G.castDstWalk_edges, Walk.edges_reverse, List.mem_reverse]
      have heq_ec : G.walkEdgeCost (Qb_rev h) = G.walkEdgeCost (Q_step (idx_rev h)) := by
        unfold walkEdgeCost; rw [hedg]
      rw [heq_ec]
      exact hQ_cost (idx_rev h) (by dsimp only [idx_rev]; omega)
    have hidx_rev_mem : ∀ h < k, idx_rev h ∈ Ico j₁ j₂ := by
      intro h hh; rw [mem_Ico]; dsimp only [idx_rev]; omega
    have hidx_rev_inj : ∀ ⦃h₁ h₂ : ℕ⦄, h₁ < k → h₂ < k → idx_rev h₁ = idx_rev h₂ → h₁ = h₂ := by
      intro h₁ h₂ hh₁ hh₂ heq; dsimp only [idx_rev] at heq; omega
    have hrev := hone_dir b_rev Qb_rev idx_rev hbrev_inj hQb_rev_safe hQb_rev_cost
      hidx_rev_mem hidx_rev_inj
    have hb0 : b_rev 0 = a (j₂ % n) := by
      dsimp only [b_rev]; simp [hj₂_eq]
    have hbk : b_rev k = a (j₁ % n) := by
      dsimp only [b_rev]; simp
    rw [hb0, hbk] at hrev
    linarith
  · -- Forward direction (`j₁ → j₂`):
    let b_fwd : ℕ → Player := fun t ↦ a ((j₁ + t) % n)
    let idx_fwd : ℕ → ℕ := fun h ↦ j₁ + h
    let Qb_fwd : ∀ h : ℕ, G.graph.Walk (G.src (b_fwd h)) (G.src (b_fwd (h + 1))) := fun h ↦
      have h1 : j₁ + (h + 1) = (j₁ + h) + 1 := by omega
      G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h1.symm) (Q_step (j₁ + h))
    have hbfwd_inj : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b_fwd x = b_fwd y → x = y :=
      fun x y hx hy heq ↦ hinj_seg hx hy heq
    have hQb_fwd_safe : ∀ h < k, ∀ e ∈ (Qb_fwd h).edges,
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt := by
      intro h hh e he
      dsimp only [Qb_fwd] at he
      rw [G.castDstWalk_edges] at he
      exact hQ_safe (j₁ + h) (by omega) e he
    have hQb_fwd_cost : ∀ h < k, G.walkEdgeCost (Qb_fwd h) ≤ c_step (idx_fwd h) := by
      intro h hh
      have heq_ec : G.walkEdgeCost (Qb_fwd h) = G.walkEdgeCost (Q_step (j₁ + h)) := by
        unfold walkEdgeCost; dsimp only [Qb_fwd]; rw [G.castDstWalk_edges]
      rw [heq_ec]
      exact hQ_cost (j₁ + h) (by omega)
    have hidx_fwd_mem : ∀ h < k, idx_fwd h ∈ Ico j₁ j₂ := by
      intro h hh; rw [mem_Ico]; dsimp only [idx_fwd]; omega
    have hidx_fwd_inj : ∀ ⦃h₁ h₂ : ℕ⦄, h₁ < k → h₂ < k → idx_fwd h₁ = idx_fwd h₂ → h₁ = h₂ := by
      intro h₁ h₂ _ _ heq; dsimp only [idx_fwd] at heq; omega
    have hfwd := hone_dir b_fwd Qb_fwd idx_fwd hbfwd_inj hQb_fwd_safe hQb_fwd_cost
      hidx_fwd_mem hidx_fwd_inj
    have hb0 : b_fwd 0 = a (j₁ % n) := by dsimp only [b_fwd]; simp
    have hbk : b_fwd k = a (j₂ % n) := by dsimp only [b_fwd]; simp [hj₂_eq]
    rw [hb0, hbk] at hfwd
    exact hfwd

/-- **Unconditional Two-Sided Static Harmonic Ball Homogenization Bound** (no span restriction):
Across *any* valid harmonic range `[j₁, j₂]` (`j₁ ≤ j₂ ≤ 2 * n`), whether `j₂ - j₁ < n` or
`j₂ - j₁ ≥ n`, every `IsEoptLocalMin E_opt σ` profile satisfies
`|C(a (j₁ % n)) - C(a (j₂ % n))| ≤ 256^α / 16`. -/
theorem isEoptLocalMin_harmonicRange_playerCost_abs_sub_le
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard : 0 < Fintype.card Player)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_safe : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₁ j₂ : ℕ} (hj₂ : j₂ ≤ 2 * Fintype.card Player)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ j₂) :
    let n := Fintype.card Player
    |G.playerCost σ (a (j₁ % n)) - G.playerCost σ (a (j₂ % n))| ≤
      (256 : ℝ) ^ α / 16 := by
  let n := Fintype.card Player
  by_cases hspan : j₂ - j₁ < n
  · have h32 := G.isEoptLocalMin_harmonicRange_playerCost_abs_sub_le_of_lt_card hmulticast
      hcard hmin a hinj Q_step hQ_safe c_step hc_nn hc_one hQ_cost hj₂ hspan hval
    have hpow : (0 : ℝ) ≤ (256 : ℝ) ^ α := by positivity
    linarith
  · -- `n ≤ j₂ - j₁`: pick `d := (j₂ % n + n - j₁ % n) % n < n`, so `j₁ + d ≤ j₂` and `(j₁ + d) % n = j₂ % n`!
    let d := (j₂ % n + n - j₁ % n) % n
    have hd_lt : d < n := Nat.mod_lt _ hcard
    have hj₁d_le : j₁ + d ≤ j₂ := by omega
    have hmod_eq : (j₁ + d) % n = j₂ % n := by
      have h1 : j₁ % n < n := Nat.mod_lt _ hcard
      have h2 : j₂ % n < n := Nat.mod_lt _ hcard
      have hsum : (j₁ % n + (j₂ % n + n - j₁ % n)) = j₂ % n + n := by omega
      calc (j₁ + d) % n
          = (j₁ % n % n + (j₂ % n + n - j₁ % n) % n) % n := by
              rw [Nat.add_mod j₁ d n, Nat.mod_mod, Nat.mod_mod]
        _ = (j₁ % n + (j₂ % n + n - j₁ % n)) % n := (Nat.add_mod _ _ n).symm
        _ = (j₂ % n + n) % n := by rw [hsum]
        _ = j₂ % n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have hval_sub := isValidHarmonicRange_sub
      ((range (2 * n)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α le_rfl (Nat.le_add_right j₁ d) hj₁d_le hval
    have h32 := G.isEoptLocalMin_harmonicRange_playerCost_abs_sub_le_of_lt_card hmulticast
      hcard hmin a hinj Q_step hQ_safe c_step hc_nn hc_one hQ_cost (le_trans hj₁d_le hj₂)
      (by omega) hval_sub
    change |G.playerCost σ (a (j₁ % n)) - G.playerCost σ (a ((j₁ + d) % n))| ≤
      (256 : ℝ) ^ α / 32 at h32
    change |G.playerCost σ (a (j₁ % n)) - G.playerCost σ (a (j₂ % n))| ≤
      (256 : ℝ) ^ α / 16
    rw [hmod_eq] at h32
    have hpow : (0 : ℝ) ≤ (256 : ℝ) ^ α := by positivity
    linarith

/-- **Wrap-Around Global Payment Cap**:
If `rightHarmonicEnd (2 * n) Ref cls α j = 2 * n` for some `j < n` and `α ≥ 2`, and `Q_left` is an
`E_opt`-supported walk from `r` to `src (a 0)` with `walkEdgeCost Q_left ≤ c_step (2 * n - 1)`,
then at *every* `IsEoptLocalMin E_opt σ` profile, *every* player `p : Player` pays at most
`(17 / 256) * 256^α`. -/
theorem isEoptLocalMin_playerCost_le_of_rightHarmonicEnd_eq_two_mul
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard : 0 < Fintype.card Player)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q_left : G.graph.Walk r (G.src (a 0)))
    (hQl_safe : ∀ e ∈ Q_left.edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_safe : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    (hQl_cost : G.walkEdgeCost Q_left ≤ c_step (2 * Fintype.card Player - 1))
    {α j : ℕ} (hα : 2 ≤ α) (hj : j < Fintype.card Player)
    (hwrap : rightHarmonicEnd (2 * Fintype.card Player)
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j = 2 * Fintype.card Player) :
    ∀ p : Player, G.playerCost σ p ≤ (17 / 256 : ℝ) * (256 : ℝ) ^ α := by
  let n := Fintype.card Player
  let m := 2 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  have hjm : j ≤ m := by omega
  have hval_full : IsValidHarmonicRange Ref cls α j m := by
    have hv := (rightHarmonicEnd_mem_and_valid m Ref cls α hjm).2.2
    rwa [hwrap] at hv
  -- Step 1: Bound `C(a 0)` via `Q_left.reverse : Walk (src (a 0)) (dst (a 0))`!
  have ha0_le : G.playerCost σ (a 0) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
    let W0 : G.graph.Walk (G.src (a 0)) (G.dst (a 0)) :=
      G.castDstWalk (hmulticast (a 0)).symm Q_left.reverse
    have hW0_safe : ∀ e ∈ W0.edges,
        (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt := by
      intro e he
      dsimp only [W0] at he
      rw [G.castDstWalk_edges, Walk.edges_reverse, List.mem_reverse] at he
      exact hQl_safe e he
    have hpay0 := G.isEoptLocalMin_playerCost_le_walkEdgeCost hmin (a 0) W0 hW0_safe
    have hW0_ec : G.walkEdgeCost W0 = G.walkEdgeCost Q_left := by
      unfold walkEdgeCost
      have hset : W0.edges.toFinset = Q_left.edges.toFinset := by
        ext e; simp [W0, G.castDstWalk_edges, Walk.edges_reverse]
      rw [hset]
    rw [hW0_ec] at hpay0
    have hs_lt_m : m - 1 < m := by omega
    by_cases hpos_last : 0 < c_step (m - 1)
    · have href_last : m - 1 ∈ (Ico j m) ∩ Ref :=
        mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, hs_lt_m⟩,
          mem_filter.mpr ⟨mem_range.mpr hs_lt_m, hpos_last⟩⟩
      have hcls_last : cls (m - 1) + 2 ≤ α := hval_full.2.1 (m - 1) href_last
      have hone_last : 1 ≤ c_step (m - 1) := hc_one (m - 1) hs_lt_m hpos_last
      have hlt_256 : c_step (m - 1) < (256 : ℝ) ^ (cls (m - 1) + 1) :=
        (dyadicClass256_spec hone_last).2
      have hpow_le : (256 : ℝ) ^ (cls (m - 1) + 1) ≤ (256 : ℝ) ^ (α - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
        have hα1 : α = (α - 1) + 1 := by omega
        conv_rhs => rw [hα1, pow_succ]
        ring
      linarith
    · have hc0 : c_step (m - 1) ≤ 0 := le_of_not_gt hpos_last
      have hpow_nn : 0 ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
      linarith
  -- Step 2: For any `p`, `p = a k` with `k < n`, homogenize on `[n, n + k] ⊆ [j, 2 * n]`!
  intro p
  obtain ⟨k, hk, rfl⟩ := hsurj p
  have hval_nk : IsValidHarmonicRange Ref cls α n (n + k) :=
    isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right n k) (by omega) hval_full
  have hdiff :=
    G.isEoptLocalMin_harmonicRange_playerCost_abs_sub_le_of_lt_card hmulticast hcard hmin
      a hinj Q_step hQ_safe c_step hc_nn hc_one hQ_cost (by omega) (by omega) hval_nk
  change |G.playerCost σ (a (n % n)) - G.playerCost σ (a ((n + k) % n))| ≤
    (256 : ℝ) ^ α / 32 at hdiff
  have hn_mod : n % n = 0 := Nat.mod_self n
  have hnk_mod : (n + k) % n = k := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  rw [hn_mod, hnk_mod] at hdiff
  have h1 := (abs_le.mp hdiff).1
  have hpow_nn : (0 : ℝ) ≤ (256 : ℝ) ^ α := by positivity
  linarith

end DoubledTourHomogenization

/-! ## 3. Universal Harmonic Connector-Sharing & Automatic `IsEoptLocalMin` 25-Player Tour Absorption -/

section TourChainBridgeAbsorption

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Subadditivity of `harmonicSum` over arbitrary finite sums of natural numbers. -/
lemma harmonicSum_sum_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) :
    harmonicSum (∑ x ∈ S, f x) ≤ ∑ x ∈ S, harmonicSum (f x) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : harmonicSum 0 = 0 := rfl
    simp [h0]
  | @insert a S hna ih =>
    rw [sum_insert hna, sum_insert hna]
    have hadd := harmonicSum_add_sub_le (∑ x ∈ S, f x) (f a)
    rw [Nat.add_comm] at hadd
    linarith

/-- **Universal Harmonic Connector-Sharing Inequality**:
For every `k : ℕ` and every `F ⊆ range k`,
`∑ h ∈ F, harmonicSum (k - h) ≤ (k : ℝ) * (harmonicSum F.card) ^ 2`. -/
theorem sum_harmonicSum_sub_le_mul_sq (k : ℕ) (F : Finset ℕ) (hF : F ⊆ range k) :
    (∑ h ∈ F, harmonicSum (k - h)) ≤ (k : ℝ) * (harmonicSum F.card) ^ 2 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have h0 : harmonicSum 0 = 0 := rfl
    simp [h0]
  · have hFc_pos : 1 ≤ F.card := card_pos.mpr hne
    have hFc_le_k : F.card ≤ k := (card_le_card hF).trans_eq (card_range k)
    have hk_pos : 1 ≤ k := le_trans hFc_pos hFc_le_k
    have h1 : (∑ h ∈ F, harmonicSum (k - h)) ≤ (F.card : ℝ) * harmonicSum k := by
      calc (∑ h ∈ F, harmonicSum (k - h))
          ≤ ∑ _h ∈ F, harmonicSum k :=
            sum_le_sum fun h _ ↦ harmonicSum_mono (Nat.sub_le k h)
        _ = (F.card : ℝ) * harmonicSum k := by rw [sum_const, nsmul_eq_mul]
    have hant := harmonicSum_div_antitone hFc_pos hFc_le_k
    have hFc_r : (0 : ℝ) < (F.card : ℝ) := by positivity
    have hk_r : (0 : ℝ) < (k : ℝ) := by positivity
    have h2 : (F.card : ℝ) * harmonicSum k ≤ (k : ℝ) * harmonicSum F.card := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hant (le_of_lt hk_r)) (le_of_lt hFc_r)
      field_simp [ne_of_gt hk_r, ne_of_gt hFc_r] at hmul
      linarith
    have hH1 : 1 ≤ harmonicSum F.card := harmonicSum_pos_of_pos (by omega)
    have hH_sq : harmonicSum F.card ≤ (harmonicSum F.card) ^ 2 := by nlinarith
    have h3 : (k : ℝ) * harmonicSum F.card ≤ (k : ℝ) * (harmonicSum F.card) ^ 2 :=
      mul_le_mul_of_nonneg_left hH_sq (by positivity)
    linarith

/-- Monotonicity of harmonic increments in the base load `b ≥ 1`:
`H_{b + s} - H_b ≤ H_{s + 1} - 1`. -/
lemma harmonicSum_add_sub_le_succ_sub_one_of_pos {b : ℕ} (hb : 1 ≤ b) (s : ℕ) :
    harmonicSum (b + s) - harmonicSum b ≤ harmonicSum (s + 1) - 1 := by
  induction s with
  | zero =>
    have h1 : harmonicSum 1 = 1 := by simp [harmonicSum]
    rw [Nat.add_zero, h1]
    linarith
  | succ t ih =>
    have hlhs :
        harmonicSum (b + (t + 1)) = harmonicSum (b + t) + 1 / ((b + t + 1 : ℕ) : ℝ) := by
      rw [← Nat.add_assoc]; rfl
    have hrhs :
        harmonicSum ((t + 1) + 1) = harmonicSum (t + 1) + 1 / ((t + 1 + 1 : ℕ) : ℝ) := rfl
    have hinv : 1 / ((b + t + 1 : ℕ) : ℝ) ≤ 1 / ((t + 1 + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : t + 1 + 1 ≤ b + t + 1))
    linarith

/-- Edge-level potential increment bound on a mid-segment `W_mid` where at least one non-switching
player remains (`1 ≤ b`) and `s ≤ k` switching players join (`r` of whom already used the edge). -/
lemma harmonicSum_mid_edge_bound {b r s k : ℕ} (hb : 1 ≤ b) (hsk : s ≤ k) :
    harmonicSum (b + s) - harmonicSum (b + r) ≤
      (harmonicSum (k + 1) - 1) - (r : ℝ) / ((b + r : ℕ) : ℝ) := by
  have h1 : harmonicSum (b + s) - harmonicSum b ≤ harmonicSum (k + 1) - 1 :=
    (harmonicSum_add_sub_le_succ_sub_one_of_pos hb s).trans
      (sub_le_sub_right (harmonicSum_mono (Nat.add_le_add_right hsk 1)) 1)
  have h2 : (r : ℝ) / ((b + r : ℕ) : ℝ) ≤ harmonicSum (b + r) - harmonicSum b := by
    have hge := harmonicSum_sub_ge_mul_inv (Nat.le_add_right b r) le_rfl (by omega : 0 < b + r)
    simpa [Nat.add_sub_cancel_left] using hge
  linarith

/-- Chain walk from `u t` back to `u 0` along consecutive backward connectors
`Q_conn h : H.Walk (u (h + 1)) (u h)`. -/
def backChainWalk {H : SimpleGraph V} {u : ℕ → V}
    (Q_conn : ∀ h : ℕ, H.Walk (u (h + 1)) (u h)) :
    ∀ t : ℕ, H.Walk (u t) (u 0)
  | 0 => Walk.nil
  | t + 1 => (Q_conn t).append (backChainWalk Q_conn t)

omit [Fintype V] [DecidableEq V] in
lemma mem_edges_backChainWalk {H : SimpleGraph V} {u : ℕ → V}
    (Q_conn : ∀ h : ℕ, H.Walk (u (h + 1)) (u h)) :
    ∀ (t : ℕ) {e : Sym2 V},
      e ∈ (backChainWalk Q_conn t).edges → ∃ h < t, e ∈ (Q_conn h).edges
  | 0, _, he => by simp [backChainWalk] at he
  | t + 1, e, he => by
    simp only [backChainWalk, Walk.edges_append, List.mem_append] at he
    rcases he with h | head_tail
    · exact ⟨t, Nat.lt_succ_self t, h⟩
    · obtain ⟨h, hlt, hm⟩ := mem_edges_backChainWalk Q_conn t head_tail
      exact ⟨h, Nat.lt_succ_of_lt hlt, hm⟩

/-- Chain vertex indexing `0 ↦ G.src i`, `h + 1 ↦ G.src (q h)` so that
`backChainWalk Q_conn (j + 1)` has definitional type `G.graph.Walk (G.src (q j)) (G.src i)`. -/
def tourChainVertex (i : Player) (q : ℕ → Player) : ℕ → V
  | 0 => G.src i
  | h + 1 => G.src (q h)

/-- Simultaneous `k`-player tour-chain bridge absorption profile rerouting `q 0, …, q (k - 1)`
along `backChainWalk Q_conn (j + 1) : Walk (src (q j)) (src i)` onto `(W_pre, W_mid, P_suf)`. -/
noncomputable def tourChainBridgeAbsorbProfile
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (k : ℕ) (q : ℕ → Player)
    (hdst : ∀ j < k, G.dst (q j) = G.dst i)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h)) : G.Profile :=
  G.groupBridgeAbsorbProfile σ W_mid P_suf W_pre k q hdst
    (fun j ↦ backChainWalk Q_conn (j + 1))

/-- Whenever `(W_pre, W_mid, P_suf)` are subwalks of `σ i` and all connectors `Q_conn h` (`h < k`)
are supported in `supp(σ) ∪ E_opt`, `tourChainBridgeAbsorbProfile` is `E_opt`-confined. -/
lemma eoptConfined_tourChainBridgeAbsorbProfile
    (E_opt : Set (Sym2 V)) (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (k : ℕ) (q : ℕ → Player)
    (hdst : ∀ j < k, G.dst (q j) = G.dst i)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hQ_safe : ∀ h < k, ∀ e ∈ (Q_conn h).edges,
      (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt) :
    G.EoptConfined E_opt σ
      (G.tourChainBridgeAbsorbProfile σ W_pre W_mid P_suf k q hdst Q_conn) := by
  intro p e he
  unfold tourChainBridgeAbsorbProfile groupBridgeAbsorbProfile at he
  by_cases hex : ∃ j < k, q j = p
  · simp only [hex, ↓reduceDIte] at he
    let j := Nat.find hex
    have hj_lt : j < k := (Nat.find_spec hex).1
    have hj_eq : q j = p := (Nat.find_spec hex).2
    have hcast :
        ∀ (p' : Player) (heq : q j = p'),
          e ∈ G.pathEdgeFinset
            (heq ▸ G.groupBridgeAbsorbPath W_mid P_suf W_pre (hdst j hj_lt)
              (backChainWalk Q_conn (j + 1))) →
            (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt := by
      rintro _ rfl he'
      rcases G.mem_pathEdgeFinset_groupBridgeAbsorbPath W_mid P_suf W_pre (hdst j hj_lt)
          (backChainWalk Q_conn (j + 1)) he' with heQ | (hePre | (heMid | heSuf))
      · obtain ⟨h, hlt, hm⟩ := mem_edges_backChainWalk Q_conn (j + 1) (List.mem_toFinset.mp heQ)
        exact hQ_safe h (by omega) e hm
      · exact Or.inl ⟨i, hWpre_i hePre⟩
      · exact Or.inl ⟨i, hWmid_i heMid⟩
      · exact Or.inl ⟨i, hPsuf_i heSuf⟩
    exact hcast p hj_eq he
  · simp only [hex, ↓reduceDIte] at he
    exact Or.inl ⟨p, he⟩

private lemma walk_toFinset_subset_edgeFinset_msta
    {u v : V} (w : G.graph.Walk u v) :
    w.edges.toFinset ⊆ G.graph.edgeFinset := by
  intro e he
  rw [mem_edgeFinset]
  exact Walk.edges_subset_edgeSet w (List.mem_toFinset.mp he)

private lemma walkEdgeCost_reverse_msta {u v : V} (w : G.graph.Walk u v) :
    G.walkEdgeCost w.reverse = G.walkEdgeCost w := by
  have heq : w.reverse.edges.toFinset = w.edges.toFinset := by
    ext e
    simp only [List.mem_toFinset]
    induction w with
    | nil => simp
    | @cons a b c hadj p ih =>
      simp only [Walk.reverse_cons, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rw [ih, Sym2.eq_swap, or_comm]
  unfold ShapleyNetworkGame.walkEdgeCost
  rw [heq]

/-- **Tour-Chain Bridge Absorption Potential Increment Theorem**:
Simultaneously rerouting `k` distinct players `q 0, …, q (k - 1)` (`q j ≠ i`) along consecutive
backward connectors `Q_conn h` (`h < k`) onto `(W_pre, W_mid, P_suf)` of `σ i` (with **arbitrary**
positive load on `W_mid` since `i ∉ {q 0, …, q (k - 1)}` remains on `W_mid`) changes Rosenthal's
potential by at most
`∑_{j < k} (Pay_σ(P_suf) - C_{q_j}(σ)) + ∑_{h < k} H_{k - h} · walkEdgeCost(Q_conn h)`
`  + H_k · walkEdgeCost(W_pre) + (H_{k + 1} - 1) · walkEdgeCost(W_mid)`. -/
theorem rosenthalPotential_tourChainBridgeAbsorb_sub_le
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (k : ℕ) (q : ℕ → Player)
    (hdst : ∀ j < k, G.dst (q j) = G.dst i)
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (hinj : ∀ ⦃x y : ℕ⦄, x < k → y < k → q x = q y → x = y)
    (hne_i : ∀ j < k, q j ≠ i)
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i)) :
    G.rosenthalPotential
        (G.tourChainBridgeAbsorbProfile σ W_pre W_mid P_suf k q hdst Q_conn) -
        G.rosenthalPotential σ ≤
      (∑ j ∈ range k,
          ((∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
            G.playerCost σ (q j))) +
        (∑ h ∈ range k, harmonicSum (k - h) * G.walkEdgeCost (Q_conn h)) +
        harmonicSum k * G.walkEdgeCost W_pre +
        (harmonicSum (k + 1) - 1) * G.walkEdgeCost W_mid := by
  let Q : ∀ j : ℕ, G.graph.Walk (G.src (q j)) (G.src i) :=
    fun j ↦ backChainWalk Q_conn (j + 1)
  let σ' := G.tourChainBridgeAbsorbProfile σ W_pre W_mid P_suf k q hdst Q_conn
  have hσ'_eq : σ' = G.groupBridgeAbsorbProfile σ W_mid P_suf W_pre k q hdst Q := rfl
  let S : Finset Player := (range k).image q
  have hinj_on : Set.InjOn q ↑(range k) :=
    fun _ hx _ hy ↦ hinj (mem_range.mp hx) (mem_range.mp hy)
  have hi_not_S : i ∉ S := by
    intro hiS
    rcases mem_image.mp hiS with ⟨j, hj, hqi⟩
    exact hne_i j (mem_range.mp hj) hqi
  let b : Sym2 V → ℕ := fun e ↦
    ((univ \ S).filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)).card
  let r : Sym2 V → ℕ := fun e ↦
    ((range k).filter fun j : ℕ ↦ e ∈ G.pathEdgeFinset (σ (q j))).card
  let s : Sym2 V → ℕ := fun e ↦
    (S.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)).card
  have huniv_split : (univ : Finset Player) = (univ \ S) ∪ S :=
    (sdiff_union_of_subset (subset_univ S)).symm
  have hload_σ : ∀ e : Sym2 V, G.edgeLoad σ e = b e + r e := by
    intro e
    unfold ShapleyNetworkGame.edgeLoad
    conv_lhs => rw [huniv_split]
    rw [filter_union, card_union_of_disjoint
      (disjoint_sdiff_self_left.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1
    dsimp only [S, r]
    rw [filter_image]
    exact card_image_of_injOn (hinj_on.mono (coe_subset.mpr (filter_subset _ _)))
  have hload_σ' : ∀ e : Sym2 V, G.edgeLoad σ' e = b e + s e := by
    intro e
    unfold ShapleyNetworkGame.edgeLoad
    conv_lhs => rw [huniv_split]
    rw [filter_union, card_union_of_disjoint
      (disjoint_sdiff_self_left.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1
    dsimp only [b]
    congr 1
    apply filter_congr
    intro p hp
    have hnotS : p ∉ S := (mem_sdiff.mp hp).2
    have hne : ∀ j < k, q j ≠ p := fun j hj hqp ↦
      hnotS (mem_image.mpr ⟨j, mem_range.mpr hj, hqp⟩)
    rw [hσ'_eq, G.groupBridgeAbsorbProfile_of_forall_ne σ W_mid P_suf W_pre k q hdst Q hne]
  have hs_le_k : ∀ e : Sym2 V, s e ≤ k := by
    intro e
    calc s e
        ≤ S.card := card_filter_le _ _
      _ ≤ (range k).card := card_image_le
      _ = k := card_range k
  have hH_succ_ge_one : 0 ≤ harmonicSum (k + 1) - 1 := by
    have h1 := harmonicSum_pos_of_pos (Nat.succ_pos k)
    linarith
  have hedge_bound :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e) ≤
          ((if e ∈ P_suf.edges.toFinset then (k : ℝ) else 0) - (r e : ℝ)) /
              (G.edgeLoad σ e : ℝ) +
            (harmonicSum (k + 1) - 1) *
              (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) +
            harmonicSum k *
              (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) +
            ∑ h ∈ range k,
              harmonicSum (k - h) *
                (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
    intro e _
    have hMid_nn :
        0 ≤ (harmonicSum (k + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg hH_succ_ge_one; split_ifs <;> positivity
    have hPre_nn :
        0 ≤ harmonicSum k * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg (harmonicSum_nonneg k); split_ifs <;> positivity
    have hQ_nn :
        0 ≤ ∑ h ∈ range k,
          harmonicSum (k - h) * (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro h _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    by_cases hps : e ∈ P_suf.edges.toFinset
    · have hpos : 0 < G.edgeLoad σ e := G.edgeLoad_pos_of_mem (hPsuf_i hps)
      have hbr : 0 < b e + r e := by rwa [← hload_σ e]
      have h1 := harmonicSum_core_edge_bound hbr (hs_le_k e)
      rw [hload_σ' e, hload_σ e]
      simp only [hps, ↓reduceIte]
      linarith
    · by_cases hwm : e ∈ W_mid.edges.toFinset
      · have hi_mem : i ∈ (univ \ S).filter (fun p ↦ e ∈ G.pathEdgeFinset (σ p)) :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hWmid_i hwm⟩
        have hb_pos : 1 ≤ b e := Finset.card_pos.mpr ⟨i, hi_mem⟩
        have h1 := harmonicSum_mid_edge_bound (r := r e) hb_pos (hs_le_k e)
        rw [hload_σ' e, hload_σ e]
        simp only [hps, hwm, ↓reduceIte, zero_sub, neg_div, mul_one]
        linarith
      · by_cases hwp : e ∈ W_pre.edges.toFinset
        · have h1 := harmonicSum_noncore_edge_bound (b e) (r e) (s e)
          have h2 : harmonicSum (s e) ≤ harmonicSum k := harmonicSum_mono (hs_le_k e)
          rw [hload_σ' e, hload_σ e]
          simp only [hps, hwp, ↓reduceIte, zero_sub, neg_div, mul_one]
          linarith
        · have h1 := harmonicSum_noncore_edge_bound (b e) (r e) (s e)
          have hHs_le :
              harmonicSum (s e) ≤
                ∑ h ∈ range k,
                  harmonicSum (k - h) *
                    (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
            by_cases hs0 : s e = 0
            · rw [hs0, show harmonicSum 0 = 0 from rfl]; exact hQ_nn
            · obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hs0)
              have hex_h : ∃ h < k, e ∈ (Q_conn h).edges.toFinset := by
                rcases mem_filter.mp hp₀ with ⟨hpS, hp_e⟩
                rcases mem_image.mp hpS with ⟨j, hj_r, rfl⟩
                have hj : j < k := mem_range.mp hj_r
                rw [hσ'_eq,
                  G.groupBridgeAbsorbProfile_apply_lt σ W_mid P_suf W_pre k q hdst Q hinj hj]
                  at hp_e
                rcases G.mem_pathEdgeFinset_groupBridgeAbsorbPath
                    W_mid P_suf W_pre (hdst j hj) (Q j) hp_e with
                  heQ | (hePre | (heMid | heSuf))
                · obtain ⟨h, hlt, hm⟩ :=
                    mem_edges_backChainWalk Q_conn (j + 1) (List.mem_toFinset.mp heQ)
                  exact ⟨h, by omega, List.mem_toFinset.mpr hm⟩
                · exact absurd hePre hwp
                · exact absurd heMid hwm
                · exact absurd heSuf hps
              let h₀ := Nat.find hex_h
              have hh₀_lt : h₀ < k := (Nat.find_spec hex_h).1
              have hh₀_mem : e ∈ (Q_conn h₀).edges.toFinset := (Nat.find_spec hex_h).2
              have hs_sub :
                  S.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) ⊆
                    (Ico h₀ k).image q := by
                intro p hp
                rcases mem_filter.mp hp with ⟨hpS, hp_e⟩
                rcases mem_image.mp hpS with ⟨j, hj_r, rfl⟩
                have hj : j < k := mem_range.mp hj_r
                rw [hσ'_eq,
                  G.groupBridgeAbsorbProfile_apply_lt σ W_mid P_suf W_pre k q hdst Q hinj hj]
                  at hp_e
                rcases G.mem_pathEdgeFinset_groupBridgeAbsorbPath
                    W_mid P_suf W_pre (hdst j hj) (Q j) hp_e with
                  heQ | (hePre | (heMid | heSuf))
                · obtain ⟨h, hlt, hm⟩ :=
                    mem_edges_backChainWalk Q_conn (j + 1) (List.mem_toFinset.mp heQ)
                  have hh_ge : h₀ ≤ h :=
                    Nat.find_min' hex_h ⟨by omega, List.mem_toFinset.mpr hm⟩
                  exact mem_image.mpr ⟨j, mem_Ico.mpr ⟨by omega, hj⟩, rfl⟩
                · exact absurd hePre hwp
                · exact absurd heMid hwm
                · exact absurd heSuf hps
              have hs_le_sub : s e ≤ k - h₀ := by
                calc s e
                    ≤ ((Ico h₀ k).image q).card := card_le_card hs_sub
                  _ ≤ (Ico h₀ k).card := card_image_le
                  _ = k - h₀ := Nat.card_Ico h₀ k
              have hterm_le :
                  harmonicSum (k - h₀) ≤
                    ∑ h ∈ range k,
                      harmonicSum (k - h) *
                        (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
                have hval_h₀ :
                    harmonicSum (k - h₀) =
                      harmonicSum (k - h₀) *
                        (if e ∈ (Q_conn h₀).edges.toFinset then (1 : ℝ) else 0) := by
                  simp [hh₀_mem]
                rw [hval_h₀]
                exact single_le_sum
                  (f := fun h ↦ harmonicSum (k - h) *
                    (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))
                  (fun h _ ↦ by
                    apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity)
                  (mem_range.mpr hh₀_lt)
              exact (harmonicSum_mono hs_le_sub).trans hterm_le
          rw [hload_σ' e, hload_σ e]
          simp only [hps, ↓reduceIte, zero_sub, neg_div]
          linarith
  have hpot_diff :
      G.rosenthalPotential σ' - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e _; ring
  rw [hpot_diff]
  have hsum_le :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e))) ≤
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (((if e ∈ P_suf.edges.toFinset then (k : ℝ) else 0) - (r e : ℝ)) /
                (G.edgeLoad σ e : ℝ) +
              (harmonicSum (k + 1) - 1) *
                (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) +
              harmonicSum k *
                (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) +
              ∑ h ∈ range k,
                harmonicSum (k - h) *
                  (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0)) := by
    apply sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (hedge_bound e he) (G.cost_nonneg e)
  have hplayer_eq :
      ∀ p : Player,
        G.playerCost σ p =
          ∑ e ∈ G.graph.edgeFinset,
            if e ∈ G.pathEdgeFinset (σ p) then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro p
    unfold ShapleyNetworkGame.playerCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ p))]
  have hwalk_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        G.walkEdgeCost W =
          ∑ e ∈ G.graph.edgeFinset, if e ∈ W.edges.toFinset then G.cost e else 0 := by
    intro x y W
    unfold ShapleyNetworkGame.walkEdgeCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_msta W)]
  have hps_eq :
      (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
        ∑ e ∈ G.graph.edgeFinset,
          if e ∈ P_suf.edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_msta P_suf)]
  have hpart_ps :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * ((if e ∈ P_suf.edges.toFinset then (k : ℝ) else 0) /
            (G.edgeLoad σ e : ℝ))) =
        ∑ _j ∈ range k, (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
    rw [sum_const, card_range, nsmul_eq_mul, hps_eq, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_r :
      (∑ e ∈ G.graph.edgeFinset, G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ))) =
        ∑ j ∈ range k, G.playerCost σ (q j) := by
    have hr_cast :
        ∀ e : Sym2 V,
          (r e : ℝ) =
            ∑ j ∈ range k, if e ∈ G.pathEdgeFinset (σ (q j)) then (1 : ℝ) else 0 := by
      intro e; dsimp only [r]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hplayer_eq]
    rw [sum_comm]
    apply sum_congr rfl; intro e _
    rw [hr_cast e, div_eq_mul_inv, sum_mul, mul_sum]
    apply sum_congr rfl; intro j _; split_ifs <;> ring
  have hpart_mid :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((harmonicSum (k + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0))) =
        (harmonicSum (k + 1) - 1) * G.walkEdgeCost W_mid := by
    rw [hwalk_eq W_mid, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_pre :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (harmonicSum k * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0))) =
        harmonicSum k * G.walkEdgeCost W_pre := by
    rw [hwalk_eq W_pre, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_Q :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range k,
              harmonicSum (k - h) *
                (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range k, harmonicSum (k - h) * G.walkEdgeCost (Q_conn h) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro h _
    rw [hwalk_eq (Q_conn h), mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hexpand :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (((if e ∈ P_suf.edges.toFinset then (k : ℝ) else 0) - (r e : ℝ)) /
                (G.edgeLoad σ e : ℝ) +
              (harmonicSum (k + 1) - 1) *
                (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) +
              harmonicSum k *
                (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) +
              ∑ h ∈ range k,
                harmonicSum (k - h) *
                  (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))) =
        (∑ e ∈ G.graph.edgeFinset,
            G.cost e * ((if e ∈ P_suf.edges.toFinset then (k : ℝ) else 0) /
              (G.edgeLoad σ e : ℝ))) -
          (∑ e ∈ G.graph.edgeFinset,
            G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ))) +
          (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              ((harmonicSum (k + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0))) +
          (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (harmonicSum k * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0))) +
          (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (∑ h ∈ range k,
                harmonicSum (k - h) *
                  (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))) := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro e _; ring
  rw [hexpand, hpart_ps, hpart_r, hpart_mid, hpart_pre, hpart_Q, ← sum_sub_distrib]
   at hsum_le
  linarith

/-- Antitonicity of `(H_{k + 1} - 1) / k` for all `3 ≤ m ≤ k`. -/
lemma harmonicSum_succ_sub_one_div_antitone {m k : ℕ} (hm : 3 ≤ m) (hmk : m ≤ k) :
    (harmonicSum (k + 1) - 1) / (k : ℝ) ≤ (harmonicSum (m + 1) - 1) / (m : ℝ) := by
  induction hmk with
  | refl => exact le_rfl
  | @step t hmt ih =>
    have ht3 : 3 ≤ t := le_trans hm hmt
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    have ht2_pos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
    have hH4 : (13 / 12 : ℝ) ≤ harmonicSum (t + 1) - 1 := by
      have hm4 : harmonicSum 4 ≤ harmonicSum (t + 1) := harmonicSum_mono (by omega)
      have h4 : harmonicSum 4 = (25 / 12 : ℝ) := by norm_num [harmonicSum]
      linarith
    have hstep :
        (harmonicSum (t + 1 + 1) - 1) / ((t + 1 : ℕ) : ℝ) ≤
          (harmonicSum (t + 1) - 1) / (t : ℝ) := by
      have hsucc :
          harmonicSum (t + 1 + 1) = harmonicSum (t + 1) + 1 / ((t + 2 : ℕ) : ℝ) := rfl
      rw [hsucc, div_le_div_iff₀ ht1_pos ht_pos]
      have hfrac : (t : ℝ) / ((t + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_iff₀ ht2_pos]
        push_cast; linarith
      have hmul :
          (t : ℝ) * (1 / ((t + 2 : ℕ) : ℝ)) ≤ harmonicSum (t + 1) - 1 := by
        rw [mul_one_div]; linarith
      push_cast at hmul ⊢
      nlinarith
    exact hstep.trans ih

/-- **Arbitrary-Size (`k ≥ 25`) Bridge & Mid-Segment Amortization Bound**:
For *every* cluster size `k ≥ 25`, `2 H_k + (H_{k + 1} - 1) < (21 / 50) k`. -/
theorem arbitrary_k_ge_25_bridge_amortization {k : ℕ} (hk : 25 ≤ k) :
    2 * harmonicSum k + (harmonicSum (k + 1) - 1) < (k : ℝ) * (21 / 50 : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 := harmonicSum_div_antitone (by omega : 1 ≤ 25) hk
  have h2 := harmonicSum_succ_sub_one_div_antitone (by omega : 3 ≤ 25) hk
  have hH_le : harmonicSum k ≤ (k : ℝ) * (harmonicSum 25 / (25 : ℝ)) := by
    rw [div_le_iff₀ hk_pos] at h1
    linarith [show harmonicSum 25 / ((25 : ℕ) : ℝ) * (k : ℝ) =
      (k : ℝ) * (harmonicSum 25 / (25 : ℝ)) by push_cast; ring]
  have hH1_le : harmonicSum (k + 1) - 1 ≤ (k : ℝ) * ((harmonicSum 26 - 1) / (25 : ℝ)) := by
    rw [div_le_iff₀ hk_pos] at h2
    linarith [show (harmonicSum (25 + 1) - 1) / ((25 : ℕ) : ℝ) * (k : ℝ) =
      (k : ℝ) * ((harmonicSum 26 - 1) / (25 : ℝ)) by push_cast; ring]
  have h25 := twentyfive_player_bridge_amortization
  have h25_div :
      2 * (harmonicSum 25 / (25 : ℝ)) + (harmonicSum 26 - 1) / (25 : ℝ) < (21 / 50 : ℝ) := by
    linarith
  nlinarith

/-- Monotonicity of `IsValidHarmonicRange` under shrinking the right endpoint (`j₁ ≤ j' ≤ j₂`). -/
lemma isValidHarmonicRange_of_le
    {Ref : Finset ℕ} {cls : ℕ → ℕ} {α j₁ j' j₂ : ℕ}
    (hj₁ : j₁ ≤ j') (hj₂ : j' ≤ j₂)
    (hval : IsValidHarmonicRange Ref cls α j₁ j₂) :
    IsValidHarmonicRange Ref cls α j₁ j' := by
  have hsub : Ico j₁ j' ∩ Ref ⊆ Ico j₁ j₂ ∩ Ref :=
    inter_subset_inter_right (Ico_subset_Ico_right hj₂)
  refine ⟨hj₁, fun s hs ↦ hval.2.1 s (hsub hs), ?_⟩
  refine le_trans ?_ hval.2.2
  unfold harmonicIntervalBudget
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun β _ ↦ ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc_le :
      (((Ico j₁ j' ∩ Ref).filter fun s ↦ cls s = β).card) ≤
        (((Ico j₁ j₂ ∩ Ref).filter fun s ↦ cls s = β).card) :=
    card_le_card (filter_subset_filter _ hsub)
  have hm := harmonicSum_mono hc_le
  have hnn := harmonicSum_nonneg (((Ico j₁ j' ∩ Ref).filter fun s ↦ cls s = β).card)
  nlinarith

/-- **Automatic `IsEoptLocalMin` 25-Player Tour Absorption Bound**:
At *every* `IsEoptLocalMin E_opt σ` profile of a multicast game with `26 ≤ Fintype.card Player`,
if player `i = a (j₁ % n)` traverses `(W_pre, W_mid, P_suf)` with `(256 : ℝ) ^ α ≤ walkEdgeCost W_mid`,
`walkEdgeCost W_pre ≤ 2 * walkEdgeCost W_mid`, and `IsValidHarmonicRange Ref cls α j₁ (j₁ + 25)`
(`j₁ + 25 ≤ 2 * n`), then `i`'s combined payment outside `P_suf` is at most
`(11 / 20) * walkEdgeCost W_mid` (`0.51375 < 0.55`). -/
theorem isEoptLocalMin_close_superEdge_sharedPay_le
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (hcard26 : 26 ≤ Fintype.card Player)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_safe : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₁ : ℕ} (hj25 : j₁ + 25 ≤ 2 * Fintype.card Player)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + 25))
    {w v_head : V}
    (W_pre : G.graph.Walk (G.src (a (j₁ % Fintype.card Player))) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst (a (j₁ % Fintype.card Player))))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ (a (j₁ % Fintype.card Player))))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ (a (j₁ % Fintype.card Player))))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ (a (j₁ % Fintype.card Player))))
    (hmid_cls : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid)
    (hpre_le : G.walkEdgeCost W_pre ≤ 2 * G.walkEdgeCost W_mid) :
    G.playerCost σ (a (j₁ % Fintype.card Player)) -
        (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) ≤
      (11 / 20 : ℝ) * G.walkEdgeCost W_mid := by
  let n := Fintype.card Player
  have hcard : 0 < n := by omega
  let m := 2 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let i : Player := a (j₁ % n)
  let q : ℕ → Player := fun t ↦ a (((j₁ + t) + 1) % n)
  have hdst : ∀ t < 25, G.dst (q t) = G.dst i :=
    fun t _ ↦ (hmulticast (q t)).trans (hmulticast i).symm
  -- Modular injectivity on `0, ..., 25` since `25 < 26 ≤ n`!
  have hmod_inj :
      ∀ ⦃x y : ℕ⦄, x ≤ 25 → y ≤ 25 →
        a ((j₁ + x) % n) = a ((j₁ + y) % n) → x = y := by
    intro x y hx hy heq
    have hmod_eq : (j₁ + x) % n = (j₁ + y) % n :=
      hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    have hxn : x < n := by omega
    have hyn : y < n := by omega
    have hdx := (Nat.div_add_mod (j₁ + x) n).symm
    have hdy := (Nat.div_add_mod (j₁ + y) n).symm
    rw [hmod_eq] at hdx
    rcases lt_trichotomy ((j₁ + x) / n) ((j₁ + y) / n) with hlt | heq_q | hgt
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hm
      omega
    · rw [heq_q] at hdx
      omega
    · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hm
      omega
  have hq_inj : ∀ ⦃x y : ℕ⦄, x < 25 → y < 25 → q x = q y → x = y := by
    intro x y hx hy heq
    dsimp only [q] at heq
    rw [Nat.add_assoc, Nat.add_assoc] at heq
    have h1 := hmod_inj (by omega : x + 1 ≤ 25) (by omega : y + 1 ≤ 25) heq
    omega
  have hq_ne_i : ∀ t < 25, q t ≠ i := by
    intro t ht heq
    dsimp only [q, i] at heq
    rw [Nat.add_assoc, show j₁ % n = (j₁ + 0) % n by simp] at heq
    have h1 := hmod_inj (by omega : t + 1 ≤ 25) (by omega : 0 ≤ 25) heq
    omega
  -- Construct `Q_conn h : Walk (tourChainVertex i q (h + 1)) (tourChainVertex i q h)` cast-free!
  let Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h)
    | 0 => (Q_step j₁).reverse
    | h' + 1 => (Q_step (j₁ + (h' + 1))).reverse
  have hQ_conn_cost : ∀ h < 25, G.walkEdgeCost (Q_conn h) = G.walkEdgeCost (Q_step (j₁ + h)) := by
    intro h _
    cases h with
    | zero =>
      exact G.walkEdgeCost_reverse_msta (Q_step j₁)
    | succ h' =>
      exact G.walkEdgeCost_reverse_msta (Q_step (j₁ + (h' + 1)))
  have hQ_conn_safe :
      ∀ h < 25, ∀ e ∈ (Q_conn h).edges,
        (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt := by
    intro h hh e he
    have hrev_mem : ∀ {x y : V} (p : G.graph.Walk x y), e ∈ p.reverse.edges → e ∈ p.edges := by
      intro x y p hp
      rwa [Walk.edges_reverse, List.mem_reverse] at hp
    cases h with
    | zero =>
      exact hQ_safe j₁ (by omega) e (hrev_mem (Q_step j₁) he)
    | succ h' =>
      exact hQ_safe (j₁ + (h' + 1)) (by omega) e (hrev_mem (Q_step (j₁ + (h' + 1))) he)
  -- `IsEoptLocalMin` implies `0 ≤ Φ(σ') - Φ(σ)`!
  have hconf :=
    G.eoptConfined_tourChainBridgeAbsorbProfile E_opt σ W_pre W_mid P_suf 25 q hdst Q_conn
      hWpre_i hWmid_i hPsuf_i hQ_conn_safe
  have hpot_ge :
      0 ≤ G.rosenthalPotential
            (G.tourChainBridgeAbsorbProfile σ W_pre W_mid P_suf 25 q hdst Q_conn) -
          G.rosenthalPotential σ :=
    sub_nonneg.mpr (hmin _ hconf)
  have habs :=
    G.rosenthalPotential_tourChainBridgeAbsorb_sub_le σ W_pre W_mid P_suf 25 q hdst Q_conn
      hq_inj hq_ne_i hWmid_i hPsuf_i
  -- Bound connector sharing term `∑ h < 25, H_{25 - h} * walkEdgeCost (Q_conn h)` by `25 * (256^α / 32)`!
  let F_act := (range 25).filter fun h ↦ j₁ + h ∈ Ref
  have hconn_filt :
      (∑ h ∈ range 25, harmonicSum (25 - h) * G.walkEdgeCost (Q_conn h)) ≤
        ∑ h ∈ F_act, harmonicSum (25 - h) * c_step (j₁ + h) := by
    have hsplit :
        (∑ h ∈ range 25, harmonicSum (25 - h) * G.walkEdgeCost (Q_conn h)) =
          ∑ h ∈ range 25,
            if j₁ + h ∈ Ref then harmonicSum (25 - h) * G.walkEdgeCost (Q_step (j₁ + h)) else 0 := by
      refine sum_congr rfl fun h hh ↦ ?_
      have hlt : h < 25 := mem_range.mp hh
      rw [hQ_conn_cost h hlt]
      by_cases href : j₁ + h ∈ Ref
      · simp [href]
      · simp only [href, ↓reduceIte]
        have hlt_m : j₁ + h < m := by omega
        have hnot_pos : ¬ (0 < c_step (j₁ + h)) := fun hp ↦
          href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩)
        have hc0 : c_step (j₁ + h) = 0 :=
          le_antisymm (le_of_not_gt hnot_pos) (hc_nn (j₁ + h) hlt_m)
        have hwe0 : G.walkEdgeCost (Q_step (j₁ + h)) = 0 :=
          le_antisymm ((hQ_cost (j₁ + h) hlt_m).trans_eq hc0) (G.walkEdgeCost_nonneg _)
        rw [hwe0, mul_zero]
    rw [hsplit, ← sum_filter]
    refine sum_le_sum fun h hh ↦ ?_
    have hlt : h < 25 := mem_range.mp (mem_of_mem_filter _ hh)
    exact mul_le_mul_of_nonneg_left (hQ_cost (j₁ + h) (by omega)) (harmonicSum_nonneg _)
  have hmaps : ∀ h ∈ F_act, cls (j₁ + h) ∈ range (α - 1) := by
    intro h hh
    rcases mem_filter.mp hh with ⟨hr25, href⟩
    have hlt : h < 25 := mem_range.mp hr25
    have hico : j₁ + h ∈ Ico j₁ (j₁ + 25) := mem_Ico.mpr ⟨by omega, by omega⟩
    have hcls2 : cls (j₁ + h) + 2 ≤ α := hval.2.1 (j₁ + h) (mem_inter.mpr ⟨hico, href⟩)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps (fun h ↦ harmonicSum (25 - h) * c_step (j₁ + h))]
    at hconn_filt
  have hconn_fib :
      (∑ β ∈ range (α - 1),
          ∑ h ∈ F_act.filter (fun x ↦ cls (j₁ + x) = β),
            harmonicSum (25 - h) * c_step (j₁ + h)) ≤
        (25 : ℝ) *
          (∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j₁ (j₁ + 25)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun β _ ↦ ?_
    let F_β := F_act.filter fun x ↦ cls (j₁ + x) = β
    have h1 :
        (∑ h ∈ F_β, harmonicSum (25 - h) * c_step (j₁ + h)) ≤
          (∑ h ∈ F_β, harmonicSum (25 - h)) * (256 : ℝ) ^ (β + 1) := by
      rw [sum_mul]
      refine sum_le_sum fun h hh ↦ ?_
      rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
      rcases mem_filter.mp hFact with ⟨_, href⟩
      rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
      have hone_c : 1 ≤ c_step (j₁ + h) := hc_one (j₁ + h) (mem_range.mp hrm) hpos_c
      have hlt_256 := (dyadicClass256_spec hone_c).2
      change c_step (j₁ + h) < (256 : ℝ) ^ (cls (j₁ + h) + 1) at hlt_256
      rw [hcls_eq] at hlt_256
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256) (harmonicSum_nonneg _)
    have hFβ_sub : F_β ⊆ range 25 :=
      (filter_subset _ _).trans (filter_subset _ _)
    have h2 := sum_harmonicSum_sub_le_mul_sq 25 F_β hFβ_sub
    have hcard_le :
        F_β.card ≤ (((Ico j₁ (j₁ + 25)) ∩ Ref).filter fun s ↦ cls s = β).card := by
      have himg_sub :
          F_β.image (fun x ↦ j₁ + x) ⊆
            ((Ico j₁ (j₁ + 25)) ∩ Ref).filter fun s ↦ cls s = β := by
        intro s hs
        rcases mem_image.mp hs with ⟨x, hx, rfl⟩
        rcases mem_filter.mp hx with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨hr25, href⟩
        have hlt := mem_range.mp hr25
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩, hcls_eq⟩
      have hinj_add : Set.InjOn (fun x ↦ j₁ + x) ↑F_β := by
        intro x₁ _ x₂ _ h
        dsimp only at h
        omega
      rw [← card_image_of_injOn hinj_add]
      exact card_le_card himg_sub
    have hH_sq_le :
        (harmonicSum F_β.card) ^ 2 ≤
          (harmonicSum ((((Ico j₁ (j₁ + 25)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      have hm := harmonicSum_mono hcard_le
      have hnn := harmonicSum_nonneg F_β.card
      nlinarith
    have h3 :
        (∑ h ∈ F_β, harmonicSum (25 - h)) * (256 : ℝ) ^ (β + 1) ≤
          (25 : ℝ) *
            ((256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j₁ (j₁ + 25)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
      push_cast at h2
      have hpow_β : (0 : ℝ) ≤ (256 : ℝ) ^ (β + 1) := by positivity
      have hle_prod := mul_le_mul_of_nonneg_right
        (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le (by norm_num))) hpow_β
      linarith
    exact h1.trans h3
  have hbud_half :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j₁ (j₁ + 25)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  have hconn_total :
      (∑ h ∈ range 25, harmonicSum (25 - h) * G.walkEdgeCost (Q_conn h)) ≤
        (25 : ℝ) * ((256 : ℝ) ^ α / 32) :=
    hconn_filt.trans (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud_half (by norm_num)))
  -- Bound homogenization difference `C_i(σ) - C_{q j}(σ) ≤ 256^α / 32` for each `j < 25`!
  have hhom_each :
      ∀ j ∈ range 25,
        G.playerCost σ i - G.playerCost σ (q j) ≤ (256 : ℝ) ^ α / 32 := by
    intro j hj
    have hj_lt : j < 25 := mem_range.mp hj
    have hval_j : IsValidHarmonicRange Ref cls α j₁ ((j₁ + j) + 1) :=
      isValidHarmonicRange_of_le (by omega) (by omega) hval
    have habs_j :=
      G.isEoptLocalMin_harmonicRange_playerCost_abs_sub_le_of_lt_card hmulticast hcard hmin
        a hinj Q_step hQ_safe c_step hc_nn hc_one hQ_cost
        (j₁ := j₁) (j₂ := (j₁ + j) + 1) (by omega) (by omega) hval_j
    exact (le_abs_self _).trans habs_j
  let S_pay : ℝ := ∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)
  have hcore_le :
      (∑ j ∈ range 25, (S_pay - G.playerCost σ (q j))) ≤
        (25 : ℝ) * (S_pay - G.playerCost σ i + (256 : ℝ) ^ α / 32) := by
    calc (∑ j ∈ range 25, (S_pay - G.playerCost σ (q j)))
        ≤ ∑ _j ∈ range 25, (S_pay - G.playerCost σ i + (256 : ℝ) ^ α / 32) := by
          refine sum_le_sum fun j hj ↦ ?_
          linarith [hhom_each j hj]
      _ = (25 : ℝ) * (S_pay - G.playerCost σ i + (256 : ℝ) ^ α / 32) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- Combine with `twentyfive_player_bridge_amortization` and `hpre_le`!
  have h25 := twentyfive_player_bridge_amortization
  have hmid_nn : 0 ≤ G.walkEdgeCost W_mid := G.walkEdgeCost_nonneg W_mid
  have hpre_term :
      harmonicSum 25 * G.walkEdgeCost W_pre + (harmonicSum 26 - 1) * G.walkEdgeCost W_mid ≤
        (25 : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) := by
    have hH25_nn : 0 ≤ harmonicSum 25 := harmonicSum_nonneg 25
    have h1 : harmonicSum 25 * G.walkEdgeCost W_pre ≤
        2 * harmonicSum 25 * G.walkEdgeCost W_mid := by nlinarith
    nlinarith
  have hpow_le_mid : (256 : ℝ) ^ α / 32 ≤ (1 / 32 : ℝ) * G.walkEdgeCost W_mid := by linarith
  have hall :
      0 ≤ (25 : ℝ) *
        (S_pay - G.playerCost σ i + (1 / 32 : ℝ) * G.walkEdgeCost W_mid +
          (1 / 32 : ℝ) * G.walkEdgeCost W_mid + (21 / 50 : ℝ) * G.walkEdgeCost W_mid) := by
    linarith [hpot_ge, habs, hcore_le, hconn_total, hpre_term]
  linarith

/-- **No Load-`1` Close Walk Segment Theorem**:
Under the hypotheses of `isEoptLocalMin_close_superEdge_sharedPay_le` (with `(256 : ℝ) ^ 2 ≤ 256 ^ α`,
so `0 < walkEdgeCost W_mid`), if `W_mid` and `P_suf` are edge-disjoint subwalks of `(σ i).1`, then
`W_mid` **cannot** have load `1` on all of its edges (`¬ ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad σ e = 1`). -/
theorem isEoptLocalMin_no_load_one_close_superEdge
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (hcard26 : 26 ≤ Fintype.card Player)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_safe : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₁ : ℕ} (hj25 : j₁ + 25 ≤ 2 * Fintype.card Player)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + 25))
    {w v_head : V}
    (W_pre : G.graph.Walk (G.src (a (j₁ % Fintype.card Player))) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst (a (j₁ % Fintype.card Player))))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ (a (j₁ % Fintype.card Player))))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ (a (j₁ % Fintype.card Player))))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ (a (j₁ % Fintype.card Player))))
    (hdisj_mid_suf : Disjoint W_mid.edges.toFinset P_suf.edges.toFinset)
    (hmid_cls : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid)
    (hpre_le : G.walkEdgeCost W_pre ≤ 2 * G.walkEdgeCost W_mid) :
    ¬ (∀ e ∈ W_mid.edges.toFinset, G.edgeLoad σ e = 1) := by
  intro hload1
  have hub :=
    G.isEoptLocalMin_close_superEdge_sharedPay_le hmulticast hcard26 hmin
      a hinj Q_step hQ_safe c_step hc_nn hc_one hQ_cost hj25 hval
      W_pre W_mid P_suf hWpre_i hWmid_i hPsuf_i hmid_cls hpre_le
  let i := a (j₁ % Fintype.card Player)
  have hmid_pos : 0 < G.walkEdgeCost W_mid :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (256 : ℝ) ^ α) hmid_cls
  have hunion_sub : W_mid.edges.toFinset ∪ P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i) :=
    union_subset hWmid_i hPsuf_i
  have hpc_ge :
      G.walkEdgeCost W_mid +
          (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) ≤
        G.playerCost σ i := by
    unfold ShapleyNetworkGame.playerCost
    have hle :=
      sum_le_sum_of_subset_of_nonneg
        (f := fun e ↦ G.cost e / (G.edgeLoad σ e : ℝ))
        hunion_sub
        (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg (G.edgeLoad σ e)))
    rw [sum_union hdisj_mid_suf] at hle
    have hmid_eq :
        (∑ e ∈ W_mid.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
          G.walkEdgeCost W_mid := by
      unfold ShapleyNetworkGame.walkEdgeCost
      refine sum_congr rfl fun e he ↦ ?_
      rw [hload1 e he, Nat.cast_one, div_one]
    rw [hmid_eq] at hle
    exact hle
  linarith

end TourChainBridgeAbsorption

/-! ## 4. Monotone-Subgraph Equilibrium Selection & Historical Shortest-Path Optimality -/

section MonotoneSubgraphDescent

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- `σ` uses only edges in `H` and globally minimizes `rosenthalPotential` among all profiles
confined to `H`. -/
def IsEdgeSetGlobalMin (H : Finset (Sym2 V)) (σ : G.Profile) : Prop :=
  (∀ p : Player, G.pathEdgeFinset (σ p) ⊆ H) ∧
    ∀ τ : G.Profile, (∀ p : Player, G.pathEdgeFinset (τ p) ⊆ H) →
      G.rosenthalPotential σ ≤ G.rosenthalPotential τ

/-- Every `IsEdgeSetGlobalMin H σ` profile with `E_opt ⊆ ↑H` is automatically `IsEoptLocalMin E_opt σ`. -/
lemma isEoptLocalMin_of_isEdgeSetGlobalMin
    {E_opt : Set (Sym2 V)} {H : Finset (Sym2 V)} {σ : G.Profile}
    (hE_sub : E_opt ⊆ (↑H : Set (Sym2 V)))
    (hglob : G.IsEdgeSetGlobalMin H σ) :
    G.IsEoptLocalMin E_opt σ := by
  intro τ hconf
  apply hglob.2 τ
  intro p e he
  rcases hconf p e he with ⟨q, hq⟩ | hopt
  · exact hglob.1 q hq
  · exact hE_sub hopt

/-- **Monotone-Subgraph Single-Ear Equilibrium Existence Theorem**:
Starting from any edge subset `H₀ ⊆ G.graph.edgeFinset` and `H₀`-confined profile `σ₀` (such as
`H₀ = activeEdges σ_opt` and `σ₀ = σ_opt`), iterating global potential minimization on `H_t` and
augmenting `H_{t + 1} = H_t ∪ E_ear` by a single simple zero-load critical ear whenever `σ_t` is
not yet a pure Nash equilibrium terminates in at most `|E \ H₀|` ear augmentations at a pair
`(H_star, σ_star)` such that:
1. `H₀ ⊆ H_star ⊆ G.graph.edgeFinset`,
2. `G.IsEdgeSetGlobalMin H_star σ_star` (hence `G.IsEoptLocalMin (↑H₀) σ_star`),
3. `G.IsPureNash σ_star`, and
4. `G.rosenthalPotential σ_star ≤ G.rosenthalPotential σ₀`. -/
theorem exists_monotoneSubgraph_equilibrium
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (H₀ : Finset (Sym2 V)) (hH₀_sub : H₀ ⊆ G.graph.edgeFinset)
    (σ₀ : G.Profile) (hσ₀ : ∀ p : Player, G.pathEdgeFinset (σ₀ p) ⊆ H₀) :
    ∃ (H_star : Finset (Sym2 V)) (σ_star : G.Profile),
      H₀ ⊆ H_star ∧
      H_star ⊆ G.graph.edgeFinset ∧
      G.IsEdgeSetGlobalMin H_star σ_star ∧
      G.IsPureNash σ_star ∧
      G.rosenthalPotential σ_star ≤ G.rosenthalPotential σ₀ := by
  suffices hrec :
      ∀ (fuel : ℕ) (H : Finset (Sym2 V)) (σ_init : G.Profile),
        H ⊆ G.graph.edgeFinset →
        (∀ p : Player, G.pathEdgeFinset (σ_init p) ⊆ H) →
        G.graph.edgeFinset.card - H.card ≤ fuel →
        ∃ (H_star : Finset (Sym2 V)) (σ_star : G.Profile),
          H ⊆ H_star ∧
          H_star ⊆ G.graph.edgeFinset ∧
          G.IsEdgeSetGlobalMin H_star σ_star ∧
          G.IsPureNash σ_star ∧
          G.rosenthalPotential σ_star ≤ G.rosenthalPotential σ_init by
    exact hrec (G.graph.edgeFinset.card - H₀.card) H₀ σ₀ hH₀_sub hσ₀ le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro H σ_init hH_sub hσ_init hfuel0
    have hcard_ge : G.graph.edgeFinset.card ≤ H.card := by omega
    have hH_eq : H = G.graph.edgeFinset :=
      eq_of_subset_of_card_le hH_sub hcard_ge
    let Prof_H := univ.filter fun τ : G.Profile ↦ ∀ p : Player, G.pathEdgeFinset (τ p) ⊆ H
    have hne : Prof_H.Nonempty := ⟨σ_init, mem_filter.mpr ⟨mem_univ _, hσ_init⟩⟩
    obtain ⟨σ_min, hmem_min, hmin_pot⟩ := exists_min_image Prof_H G.rosenthalPotential hne
    have hglob : G.IsEdgeSetGlobalMin H σ_min :=
      ⟨(mem_filter.mp hmem_min).2,
        fun τ hτ ↦ hmin_pot τ (mem_filter.mpr ⟨mem_univ τ, hτ⟩)⟩
    have hnash : G.IsPureNash σ_min := by
      intro i p'
      have hupd_H : ∀ p : Player, G.pathEdgeFinset (Function.update σ_min i p' p) ⊆ H := by
        intro p
        rw [hH_eq]
        exact G.pathEdgeFinset_subset_edgeFinset _
      have hpot := hglob.2 (Function.update σ_min i p') hupd_H
      have hexact := G.rosenthalPotential_update_sub σ_min i p'
      linarith
    exact ⟨H, σ_min, Subset.rfl, hH_sub, hglob, hnash,
      hglob.2 σ_init hσ_init⟩
  | succ k ih =>
    intro H σ_init hH_sub hσ_init hfuel
    let Prof_H := univ.filter fun τ : G.Profile ↦ ∀ p : Player, G.pathEdgeFinset (τ p) ⊆ H
    have hne : Prof_H.Nonempty := ⟨σ_init, mem_filter.mpr ⟨mem_univ _, hσ_init⟩⟩
    obtain ⟨σ_min, hmem_min, hmin_pot⟩ := exists_min_image Prof_H G.rosenthalPotential hne
    have hglob : G.IsEdgeSetGlobalMin H σ_min :=
      ⟨(mem_filter.mp hmem_min).2,
        fun τ hτ ↦ hmin_pot τ (mem_filter.mpr ⟨mem_univ τ, hτ⟩)⟩
    have hpot_init : G.rosenthalPotential σ_min ≤ G.rosenthalPotential σ_init :=
      hglob.2 σ_init hσ_init
    by_cases hnash : G.IsPureNash σ_min
    · exact ⟨H, σ_min, Subset.rfl, hH_sub, hglob, hnash, hpot_init⟩
    · have hmin_H : G.IsEoptLocalMin (↑H : Set (Sym2 V)) σ_min :=
        G.isEoptLocalMin_of_isEdgeSetGlobalMin Subset.rfl hglob
      obtain ⟨u, z, w, hu, _, E_ear, P₃, _, _, ⟨e_new, he_new_ear, he_new_notH⟩, _,
        hP₃_safe, _, hpot_lt⟩ :=
        G.exists_single_zeroLoad_ear_of_isEoptLocalMin_not_nash hmulticast hmin_H hnash
      let H' : Finset (Sym2 V) := H ∪ E_ear.edges.toFinset
      have hH_sub_H' : H ⊆ H' := subset_union_left
      have hH'_sub : H' ⊆ G.graph.edgeFinset :=
        union_subset hH_sub (G.walk_toFinset_subset_edgeFinset_msta E_ear)
      have hH_lt_H' : H.card < H'.card := by
        apply card_lt_card
        rw [ssubset_iff_subset_not_subset]
        refine ⟨hH_sub_H', fun hrev ↦ he_new_notH ?_⟩
        exact mem_coe.mpr (hrev (mem_union_right H (List.mem_toFinset.mpr he_new_ear)))
      have hcard_H'_le : H'.card ≤ G.graph.edgeFinset.card := card_le_card hH'_sub
      let p_u' := (((σ_min u).1.takeUntil z hu).append (E_ear.append P₃)).toPath
      let σ_next := Function.update σ_min u p_u'
      have hσ_next_H' : ∀ p : Player, G.pathEdgeFinset (σ_next p) ⊆ H' := by
        intro p
        by_cases hpu : p = u
        · subst hpu
          dsimp only [σ_next]
          rw [Function.update_self]
          intro e he
          have hedg := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_u' e).mp he)
          rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at hedg
          rcases hedg with hpre | (hear | hsuf)
          · apply mem_union_left
            apply hglob.1 p
            rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_min p).1 hu, Walk.edges_append,
              List.mem_append]
            exact Or.inl hpre
          · exact mem_union_right H (List.mem_toFinset.mpr hear)
          · apply mem_union_left
            rcases hP₃_safe e hsuf with ⟨q', hq'⟩ | hH_mem
            · exact hglob.1 q' hq'
            · exact mem_coe.mp hH_mem
        · dsimp only [σ_next]
          rw [Function.update_of_ne hpu]
          exact (hglob.1 p).trans hH_sub_H'
      obtain ⟨H_star, σ_star, hH'_sub_star, hstar_sub, hglob_star, hnash_star, hpot_star⟩ :=
        ih H' σ_next hH'_sub hσ_next_H' (by omega)
      exact ⟨H_star, σ_star, hH_sub_H'.trans hH'_sub_star, hstar_sub,
        hglob_star, hnash_star, hpot_star.trans ((le_of_lt hpot_lt).trans hpot_init)⟩

/-- **Historical Subgraph Shortest-Path Optimality of Degree-`2` Super-Edges**:
Whenever `G.IsEdgeSetGlobalMin H σ` holds, any degree-`2` super-edge walk `W : Walk u v` (`W.IsPath`)
of `σ` (traversed in full by every active visitor of `u`, with `u` visited by at least one player,
and edge-disjoint from all non-visitors of `u`) has cost `G.walkCost W ≤ G.walkCost W_alt` against
**every** historical walk `W_alt : Walk u v` confined to `H` (ruling out short-circuit
stepping-stone loops in `H`). -/
theorem isEdgeSetGlobalMin_degreeTwo_walk_le_historical_walkCost
    {H : Finset (Sym2 V)} {σ : G.Profile} (hglob : G.IsEdgeSetGlobalMin H σ)
    {u v : V} (W : G.graph.Walk u v) (hW_path : W.IsPath)
    (hvis_ne : ∃ i₀ : Player, u ∈ (σ i₀).1.support)
    (hW_factor : ∀ (p : Player) (hpu : u ∈ (σ p).1.support),
      ∃ hpv : v ∈ (σ p).1.support,
        (σ p).1.dropUntil u hpu = W.append ((σ p).1.dropUntil v hpv))
    (hW_only_vis : ∀ p : Player, u ∉ (σ p).1.support →
      Disjoint (G.pathEdgeFinset (σ p)) W.edges.toFinset)
    (W_alt : G.graph.Walk u v) (hW_alt_H : W_alt.edges.toFinset ⊆ H) :
    G.walkCost W ≤ G.walkCost W_alt := by
  let S_u : Finset Player := univ.filter fun p : Player ↦ u ∈ (σ p).1.support
  rcases hvis_ne with ⟨i₀, hi₀⟩
  have hSu_ne : S_u.Nonempty := ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩
  have hSu_pos : 0 < S_u.card := card_pos.mpr hSu_ne
  let τ : G.Profile := fun p ↦
    if hpu : u ∈ (σ p).1.support then
      let hpv : v ∈ (σ p).1.support := (hW_factor p hpu).choose
      (((σ p).1.takeUntil u hpu).append (W_alt.append ((σ p).1.dropUntil v hpv))).toPath
    else
      σ p
  have hτ_H : ∀ p : Player, G.pathEdgeFinset (τ p) ⊆ H := by
    intro p e he
    dsimp only [τ] at he
    by_cases hpu : u ∈ (σ p).1.support
    · simp only [hpu, ↓reduceDIte] at he
      have hedg := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset _ e).mp he)
      rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at hedg
      rcases hedg with hpre | (halt | hsuf)
      · apply hglob.1 p
        rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 hpu, Walk.edges_append, List.mem_append]
        exact Or.inl hpre
      · exact hW_alt_H (List.mem_toFinset.mpr halt)
      · apply hglob.1 p
        rw [G.mem_pathEdgeFinset,
          ← Walk.take_spec (σ p).1 (hW_factor p hpu).choose, Walk.edges_append, List.mem_append]
        exact Or.inr hsuf
    · simp only [hpu, ↓reduceDIte] at he
      exact hglob.1 p he
  -- Every `p ∈ S_u` has `(σ p).1.edges = pre.edges ++ W.edges ++ suf.edges` with `Nodup`, so
  -- no edge of `W` appears in `takeUntil u` or `dropUntil v`!
  have hW_not_pre_suf :
      ∀ (p : Player) (hpu : u ∈ (σ p).1.support) {e : Sym2 V},
        e ∈ W.edges.toFinset →
        e ∉ ((σ p).1.takeUntil u hpu).edges ∧
        e ∉ ((σ p).1.dropUntil v (hW_factor p hpu).choose).edges := by
    intro p hpu e heW
    have hp_eq :
        (σ p).1 =
          ((σ p).1.takeUntil u hpu).append
            (W.append ((σ p).1.dropUntil v (hW_factor p hpu).choose)) := by
      conv_lhs => rw [← Walk.take_spec (σ p).1 hpu, (hW_factor p hpu).choose_spec]
    have hnd : (σ p).1.edges.Nodup := (σ p).2.edges_nodup
    rw [hp_eq, Walk.edges_append, Walk.edges_append] at hnd
    rcases List.nodup_append.mp hnd with ⟨_, hnd2, hdisj1⟩
    rcases List.nodup_append.mp hnd2 with ⟨_, _, hdisj2⟩
    have he_list : e ∈ W.edges := List.mem_toFinset.mp heW
    refine ⟨?_, ?_⟩
    · intro hpre
      exact hdisj1 e hpre e (List.mem_append_left _ he_list) rfl
    · intro hsuf
      exact hdisj2 e he_list e hsuf rfl
  -- Exact load of every `e ∈ W.edges.toFinset` in `σ` is `S_u.card`!
  have hload_W : ∀ e ∈ W.edges.toFinset, G.edgeLoad σ e = S_u.card := by
    intro e heW
    unfold ShapleyNetworkGame.edgeLoad
    congr 1
    ext p
    simp only [S_u, mem_filter, mem_univ, true_and]
    constructor
    · intro hep
      by_contra hnot_u
      exact disjoint_left.mp (hW_only_vis p hnot_u) hep heW
    · intro hpu
      rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 hpu,
        (hW_factor p hpu).choose_spec, Walk.edges_append, Walk.edges_append]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_toFinset.mp heW))
  -- Edgewise harmonic increment bound between `τ` and `σ`!
  have hedge_inc :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e) ≤
          harmonicSum S_u.card *
            ((if e ∈ W_alt.edges.toFinset then (1 : ℝ) else 0) -
              (if e ∈ W.edges.toFinset then (1 : ℝ) else 0)) := by
    intro e _
    by_cases heW : e ∈ W.edges.toFinset
    · by_cases heAlt : e ∈ W_alt.edges.toFinset
      · -- `e ∈ W ∩ W_alt`: only visitors in `S_u` can use `e` in `τ`, so `edgeLoad τ e ≤ S_u.card`!
        have hl_τ : G.edgeLoad τ e ≤ S_u.card := by
          unfold ShapleyNetworkGame.edgeLoad
          refine card_le_card fun p hp ↦ ?_
          have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
          by_contra hnot_Su
          have hnot_u : u ∉ (σ p).1.support := fun hpu ↦
            hnot_Su (mem_filter.mpr ⟨mem_univ p, hpu⟩)
          dsimp only [τ] at hep
          simp only [hnot_u, ↓reduceDIte] at hep
          exact disjoint_left.mp (hW_only_vis p hnot_u) hep heW
        rw [hload_W e heW]
        simp only [heAlt, heW, ↓reduceIte, sub_self, mul_zero, sub_nonpos]
        exact harmonicSum_mono hl_τ
      · -- `e ∈ W \ W_alt`: `edgeLoad τ e = 0`!
        have hl0 : G.edgeLoad τ e = 0 := by
          unfold ShapleyNetworkGame.edgeLoad
          rw [card_eq_zero, filter_eq_empty_iff]
          intro p _ hep
          dsimp only [τ] at hep
          by_cases hpu : u ∈ (σ p).1.support
          · simp only [hpu, ↓reduceDIte] at hep
            have hedg := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset _ e).mp hep)
            rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at hedg
            rcases hedg with hpre | (halt | hsuf)
            · exact (hW_not_pre_suf p hpu heW).1 hpre
            · exact heAlt (List.mem_toFinset.mpr halt)
            · exact (hW_not_pre_suf p hpu heW).2 hsuf
          · simp only [hpu, ↓reduceDIte] at hep
            exact disjoint_left.mp (hW_only_vis p hpu) hep heW
        rw [hl0, hload_W e heW, show harmonicSum 0 = 0 from rfl]
        simp only [heAlt, heW, ↓reduceIte]; ring_nf; exact le_rfl
    · by_cases heAlt : e ∈ W_alt.edges.toFinset
      · -- `e ∈ W_alt \ W`: `edgeLoad τ e ≤ edgeLoad σ e + S_u.card`!
        have hl_add : G.edgeLoad τ e ≤ G.edgeLoad σ e + S_u.card := by
          unfold ShapleyNetworkGame.edgeLoad
          have hsub :
              (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (τ p)) ⊆
                (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) ∪ S_u := by
            intro p hp
            have hep := (mem_filter.mp hp).2
            by_cases hpu : u ∈ (σ p).1.support
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ p, hpu⟩)
            · dsimp only [τ] at hep
              simp only [hpu, ↓reduceDIte] at hep
              exact mem_union_left _ (mem_filter.mpr ⟨mem_univ p, hep⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hm := harmonicSum_mono hl_add
        have ha := harmonicSum_add_sub_le (G.edgeLoad σ e) S_u.card
        simp only [heAlt, heW, ↓reduceIte, sub_zero, mul_one]
        linarith
      · -- `e ∉ W ∪ W_alt`: `edgeLoad τ e ≤ edgeLoad σ e`!
        have hl_le : G.edgeLoad τ e ≤ G.edgeLoad σ e := by
          unfold ShapleyNetworkGame.edgeLoad
          refine card_le_card fun p hp ↦ ?_
          have hep := (mem_filter.mp hp).2
          rw [mem_filter]
          refine ⟨mem_univ p, ?_⟩
          dsimp only [τ] at hep
          by_cases hpu : u ∈ (σ p).1.support
          · simp only [hpu, ↓reduceDIte] at hep
            have hedg := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset _ e).mp hep)
            rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at hedg
            rcases hedg with hpre | (halt | hsuf)
            · rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ p).1 hpu, Walk.edges_append,
                List.mem_append]
              exact Or.inl hpre
            · exact False.elim (heAlt (List.mem_toFinset.mpr halt))
            · rw [G.mem_pathEdgeFinset,
                ← Walk.take_spec (σ p).1 (hW_factor p hpu).choose, Walk.edges_append,
                List.mem_append]
              exact Or.inr hsuf
          · simp only [hpu, ↓reduceDIte] at hep
            exact hep
        simp only [heAlt, heW, ↓reduceIte, sub_self, mul_zero, sub_nonpos]
        exact harmonicSum_mono hl_le
  have hpot_ge : 0 ≤ G.rosenthalPotential τ - G.rosenthalPotential σ :=
    sub_nonneg.mpr (hglob.2 τ hτ_H)
  have hpot_diff :
      G.rosenthalPotential τ - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro e _; ring
  have hsum_le :
      G.rosenthalPotential τ - G.rosenthalPotential σ ≤
        harmonicSum S_u.card * (G.walkEdgeCost W_alt - G.walkEdgeCost W) := by
    rw [hpot_diff]
    have h1 :
        (∑ e ∈ G.graph.edgeFinset,
            G.cost e * (harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e))) ≤
          ∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (harmonicSum S_u.card *
                ((if e ∈ W_alt.edges.toFinset then (1 : ℝ) else 0) -
                  (if e ∈ W.edges.toFinset then (1 : ℝ) else 0))) :=
      sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hedge_inc e he) (G.cost_nonneg e)
    have hwalk_eq :
        ∀ {x y : V} (P : G.graph.Walk x y),
          G.walkEdgeCost P =
            ∑ e ∈ G.graph.edgeFinset, if e ∈ P.edges.toFinset then G.cost e else 0 := by
      intro x y P
      unfold ShapleyNetworkGame.walkEdgeCost
      rw [← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_msta P)]
    have hrhs :
        (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (harmonicSum S_u.card *
                ((if e ∈ W_alt.edges.toFinset then (1 : ℝ) else 0) -
                  (if e ∈ W.edges.toFinset then (1 : ℝ) else 0)))) =
          harmonicSum S_u.card * (G.walkEdgeCost W_alt - G.walkEdgeCost W) := by
      rw [hwalk_eq W_alt, hwalk_eq W, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl; intro e _; split_ifs <;> ring
    exact h1.trans_eq hrhs
  have hH_pos : 0 < harmonicSum S_u.card :=
    lt_of_lt_of_le zero_lt_one (harmonicSum_pos_of_pos hSu_pos)
  have hwe_le : G.walkEdgeCost W ≤ G.walkEdgeCost W_alt := by
    have hmul_nn : 0 ≤ harmonicSum S_u.card * (G.walkEdgeCost W_alt - G.walkEdgeCost W) :=
      hpot_ge.trans hsum_le
    have hsub_nn : 0 ≤ G.walkEdgeCost W_alt - G.walkEdgeCost W :=
      nonneg_of_mul_nonneg_right hmul_nn hH_pos
    linarith
  calc G.walkCost W
      = G.walkEdgeCost W := (G.walkEdgeCost_eq_walkCost_of_isPath W hW_path).symm
    _ ≤ G.walkEdgeCost W_alt := hwe_le
    _ ≤ G.walkCost W_alt := G.walkEdgeCost_le_walkCost W_alt

end MonotoneSubgraphDescent

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
