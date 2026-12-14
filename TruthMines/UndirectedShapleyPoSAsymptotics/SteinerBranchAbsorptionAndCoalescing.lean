/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.DescendantBallAbsorptionAndTourOpt

/-!
# Internal Steiner-Branch Group Absorption, Subtree-Ear Trajectory Budgets, and Coalesced Super-Edge Elimination

Resolves the degree-`2` super-edge coalescing and internal-Steiner branch-joining mechanisms for
general (non-quasi-bipartite) undirected Shapley network design games:

1. **Upstream-to-Downstream Coalesced Super-Edge Shortcut Elimination
   (`upstreamSuperEdgeShortcutProfile`, `upstreamSuperEdgeShortcut_edgeLoad_eq_zero`,
   `rosenthalPotential_upstreamSuperEdgeShortcut_sub_le`)**:
   For arbitrary multi-source multi-sink games (`G.dst p` unconstrained), rerouting all visitors
   `Vis` of an exclusive upstream super-edge `W_up : w₁ → u₁` directly along any connector
   `P_conn : w₁ → w₂` onto their downstream tails `P_down p : w₂ → dst p` drops every edge of
   `W_up \ P_conn` to load `0`, preserves `EoptConfined`, and satisfies
   `Φ(τ) - Φ(σ) ≤ H_{|Vis|} · (walkEdgeCost P_conn - walkEdgeCost W_up)` with zero disjointness
   assumptions on `P_conn`, eliminating ancestor-descendant close super-edges along coalesced spines.

2. **Sibling Coalesced Super-Edge Group Absorption (`siblingSuperEdgeAbsorbProfile`,
   `siblingSuperEdgeAbsorb_edgeLoad_eq_zero`, `rosenthalPotential_siblingSuperEdgeAbsorb_sub_le`,
   `siblingSuperEdgeAbsorb_potential_drop_of_le_card`)**:
   Without LCA construction or `P_conn`-disjointness assumptions, rerouting visitor group `Vis₁`
   (`L₁ = |Vis₁|`) of an exclusive super-edge `W₁ : w₁ → u₁` (followed by `P_suf₁ : u₁ → r`) along
   `P_conn : w₁ → w₂` onto a disjoint sibling super-edge `W₂ : w₂ → u₂` (at load `≥ L₂`, followed
   by `P_suf₂ : u₂ → r`) drops `W₁ \ P_conn` to load `0` and changes `Φ` by at most
   `-H_{L₁} · c(W₁) + (H_{L₂ + L₁} - H_{L₂}) · c(W₂) + L₁ · (Pay_σ(P_suf₂) - Pay_σ(P_suf₁)) + H_{L₁} · c(P_conn)`
   (yielding `(H_{L₂ + L₁} - H_{L₂}) ≤ 1` vs `H_{L₁} ≥ H_{26} > 3.85` whenever `26 ≤ L₁ ≤ L₂`).

3. **Subtree-Coalesced Simultaneous Zero-Load Ear Activation & High-Load Trajectory Budget
   (`subtreeEarRerouteProfile`, `rosenthalPotential_subtreeEarReroute_sub_le`,
   `highLoad_subtreeEar_trajectory_cost_le_socialCost`)**:
   When a zero-load ear `W_ear : u → v` has single-player marginal increment `Δ₁`, rerouting all
   `L = |Vis|` visitors of `u` simultaneously onto `W_ear` empties every `Vis`-exclusive outgoing
   branch edge `W_excl ⊆ P_ab` to load `0` and satisfies
   `Φ(τ) - Φ(σ) ≤ L · Δ₁ - (L - H_L) · walkEdgeCost W_ear - (H_L - 1) · walkEdgeCost W_excl`.
   Since `H_L ≤ L / 2` for all `L ≥ 5`, across any finite potential-nonincreasing trajectory from
   `σ_opt`, the cumulative cost of all improving (`Δ₁ ≤ 0`) subtree-ear activations at load
   `L ≥ max(5, 2 · H_n)` is bounded by `G.socialCost σ_opt`.

4. **Internal Steiner-Branch Descendant-Closed Full-Ball Absorption
   (`steinerBranchTourChainAbsorbProfile`, `steinerBranchTourChainAbsorb_edgeLoad_eq_zero`,
   `rosenthalPotential_steinerBranchTourChainAbsorb_sub_le`,
   `scheduled_steinerBranch_abandon_or_absorb`)**:
   Upgrades `scheduled_descendantBall_abandon_or_absorb` from terminal-factoring groups to internal
   Steiner branching vertices `w_br t` (`P_br_pre t : src (q t) → w_br t` of cost
   `≤ (1 / 32) · walkEdgeCost W_mid`), reversing `P_br_pre t` inside `supp(σ_fr)` with zero new
   external edges, deleting every `(range K).biUnion D`-exclusive Steiner super-edge to load `0`,
   and achieving strict potential drop `Φ(τ_abs) - Φ(σ_act) < -(3 / 8) · M · walkEdgeCost W_mid`
   for all `M = ∑_{t < K} |D t| ≥ K ≥ 25`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

/-! ## 1. Harmonic Inequalities & Upstream Coalesced Super-Edge Shortcut Elimination -/

section UpstreamCoalescedShortcut

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private lemma walk_toFinset_subset_edgeFinset_sbc
    {u v : V} (w : G.graph.Walk u v) :
    w.edges.toFinset ⊆ G.graph.edgeFinset := by
  intro e he
  rw [mem_edgeFinset]
  exact Walk.edges_subset_edgeSet w (List.mem_toFinset.mp he)

private lemma harmonicSum_add_le_sbc (b : ℕ) :
    ∀ s : ℕ, harmonicSum (b + s) ≤ harmonicSum b + harmonicSum s
  | 0 => by
      have h0 : harmonicSum 0 = 0 := rfl
      simp [h0]
  | s + 1 => by
      have ih := harmonicSum_add_le_sbc b s
      have hlhs :
          harmonicSum (b + (s + 1)) = harmonicSum (b + s) + 1 / ((b + s + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]; rfl
      have hrhs :
          harmonicSum (s + 1) = harmonicSum s + 1 / ((s + 1 : ℕ) : ℝ) := rfl
      have hinv : 1 / ((b + s + 1 : ℕ) : ℝ) ≤ 1 / ((s + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : s + 1 ≤ b + s + 1))
      linarith

private lemma harmonicSum_sub_ge_div_sbc {b : ℕ} :
    ∀ {r L : ℕ}, b + r ≤ L → (r : ℝ) / (L : ℝ) ≤ harmonicSum L - harmonicSum b
  | 0, L, hbr => by
      simp only [Nat.add_zero] at hbr
      have hm : harmonicSum b ≤ harmonicSum L := harmonicSum_mono hbr
      simp only [Nat.cast_zero, zero_div]
      linarith
  | r + 1, L, hbr => by
      have ih := harmonicSum_sub_ge_div_sbc (r := r) (L := b + r) le_rfl
      have hbr_le_L : ((b + r : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : b + r ≤ L)
      have h1 : (r : ℝ) / (L : ℝ) ≤ harmonicSum (b + r) - harmonicSum b := by
        by_cases hr0 : r = 0
        · subst hr0; simp
        · have hbr_pos : (0 : ℝ) < ((b + r : ℕ) : ℝ) := by
            have : 0 < b + r := by omega
            positivity
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg r) hbr_pos hbr_le_L).trans ih
      have hstep :
          harmonicSum (b + (r + 1)) - harmonicSum (b + r) = 1 / ((b + r + 1 : ℕ) : ℝ) := by
        have heq : harmonicSum (b + (r + 1)) = harmonicSum (b + r) + 1 / ((b + r + 1 : ℕ) : ℝ) := by
          rw [← Nat.add_assoc]; rfl
        linarith
      have hinv : 1 / (L : ℝ) ≤ 1 / ((b + r + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbr)
      have hmono : harmonicSum (b + (r + 1)) ≤ harmonicSum L := harmonicSum_mono hbr
      have hadd_div : ((r + 1 : ℕ) : ℝ) / (L : ℝ) = (r : ℝ) / (L : ℝ) + 1 / (L : ℝ) := by
        push_cast; rw [add_div]
      linarith

private lemma harmonicSum_add_sub_le_div_succ_sbc (a : ℕ) :
    ∀ d : ℕ, harmonicSum (a + d) - harmonicSum a ≤ (d : ℝ) / ((a + 1 : ℕ) : ℝ)
  | 0 => by simp
  | d + 1 => by
      have ih := harmonicSum_add_sub_le_div_succ_sbc a d
      have hsucc :
          harmonicSum (a + (d + 1)) = harmonicSum (a + d) + 1 / ((a + d + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]; rfl
      have hinv : 1 / ((a + d + 1 : ℕ) : ℝ) ≤ 1 / ((a + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : a + 1 ≤ a + d + 1))
      have hdiv :
          ((d + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) =
            (d : ℝ) / ((a + 1 : ℕ) : ℝ) + 1 / ((a + 1 : ℕ) : ℝ) := by
        push_cast; rw [add_div]
      linarith

private lemma harmonicSum_add_sub_antitone_sbc {a b : ℕ} (hab : a ≤ b) :
    ∀ d : ℕ, harmonicSum (b + d) - harmonicSum b ≤ harmonicSum (a + d) - harmonicSum a
  | 0 => by simp
  | d + 1 => by
      have ih := harmonicSum_add_sub_antitone_sbc hab d
      have hb1 :
          harmonicSum (b + (d + 1)) = harmonicSum (b + d) + 1 / ((b + d + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]; rfl
      have ha1 :
          harmonicSum (a + (d + 1)) = harmonicSum (a + d) + 1 / ((a + d + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]; rfl
      have hinv : 1 / ((b + d + 1 : ℕ) : ℝ) ≤ 1 / ((a + d + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : a + d + 1 ≤ b + d + 1))
      linarith

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] in
/-- For all `1 ≤ L₁ ≤ L₂`, `harmonicSum (L₂ + L₁) - harmonicSum L₂ ≤ 1`. -/
lemma harmonicSum_add_sub_le_one_of_le {L₁ L₂ : ℕ} (h1 : 1 ≤ L₁) (h12 : L₁ ≤ L₂) :
    harmonicSum (L₂ + L₁) - harmonicSum L₂ ≤ 1 := by
  have hant := harmonicSum_add_sub_antitone_sbc h12 L₁
  have hdiv := harmonicSum_add_sub_le_div_succ_sbc L₁ L₁
  have hle1 : (L₁ : ℝ) / ((L₁ + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : L₁ ≤ L₁ + 1)
  have _ := h1
  linarith

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] in
/-- For every `L ≥ 5`, `harmonicSum L ≤ (L : ℝ) / 2`. -/
lemma harmonicSum_le_half_of_five_le {L : ℕ} (hL : 5 ≤ L) :
    harmonicSum L ≤ (L : ℝ) / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction d with
  | zero =>
      have h5 : harmonicSum 5 = 1 + 1 / 2 + 1 / 3 + 1 / 4 + 1 / 5 := by
        dsimp [harmonicSum]
        simp
      simp only [Nat.add_zero]
      rw [h5]
      norm_num
  | succ k ih =>
      have hsucc :
          harmonicSum (5 + (k + 1)) = harmonicSum (5 + k) + 1 / ((5 + k + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]; rfl
      have hinv : 1 / ((5 + k + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 5 + k + 1))
      have hcast : ((5 + (k + 1) : ℕ) : ℝ) / 2 = ((5 + k : ℕ) : ℝ) / 2 + 1 / 2 := by
        push_cast; ring
      have ih' := ih (by omega)
      linarith

/-- Upstream-to-downstream shortcut profile: reroutes every `p ∈ Vis` from its prefix
`P_in p : src p → w₁` directly across connector `P_conn : w₁ → w₂` onto its downstream tail
`P_down p : w₂ → dst p`, leaving all `p ∉ Vis` unchanged. -/
noncomputable def upstreamSuperEdgeShortcutProfile
    (σ : G.Profile) (Vis : Finset Player) {w₁ w₂ : V}
    (P_in : ∀ p ∈ Vis, G.graph.Walk (G.src p) w₁)
    (P_conn : G.graph.Walk w₁ w₂)
    (P_down : ∀ p ∈ Vis, G.graph.Walk w₂ (G.dst p)) : G.Profile :=
  fun p ↦
    if hp : p ∈ Vis then
      ((P_in p hp).append (P_conn.append (P_down p hp))).toPath
    else
      σ p

lemma mem_pathEdgeFinset_upstreamSuperEdgeShortcut
    {w₁ w₂ : V} {p : Player}
    (W_in : G.graph.Walk (G.src p) w₁)
    (P_conn : G.graph.Walk w₁ w₂)
    (W_down : G.graph.Walk w₂ (G.dst p))
    {e : Sym2 V}
    (he : e ∈ G.pathEdgeFinset ((W_in.append (P_conn.append W_down)).toPath)) :
    e ∈ W_in.edges.toFinset ∨ e ∈ P_conn.edges.toFinset ∨ e ∈ W_down.edges.toFinset := by
  have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset _ e).mp he)
  rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at hsub
  rcases hsub with h1 | (h2 | h3)
  · exact Or.inl (List.mem_toFinset.mpr h1)
  · exact Or.inr (Or.inl (List.mem_toFinset.mpr h2))
  · exact Or.inr (Or.inr (List.mem_toFinset.mpr h3))

lemma eoptConfined_upstreamSuperEdgeShortcutProfile
    (E_opt : Set (Sym2 V)) (σ : G.Profile) (Vis : Finset Player) {w₁ w₂ : V}
    (P_in : ∀ p ∈ Vis, G.graph.Walk (G.src p) w₁)
    (P_conn : G.graph.Walk w₁ w₂)
    (P_down : ∀ p ∈ Vis, G.graph.Walk w₂ (G.dst p))
    (hin_sub : ∀ p (hp : p ∈ Vis), (P_in p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hdown_sub : ∀ p (hp : p ∈ Vis), (P_down p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hconn_safe : ∀ e ∈ P_conn.edges,
      (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt) :
    G.EoptConfined E_opt σ
      (G.upstreamSuperEdgeShortcutProfile σ Vis P_in P_conn P_down) := by
  intro p e he
  unfold upstreamSuperEdgeShortcutProfile at he
  by_cases hp : p ∈ Vis
  · simp only [hp, ↓reduceDIte] at he
    rcases G.mem_pathEdgeFinset_upstreamSuperEdgeShortcut (P_in p hp) P_conn (P_down p hp) he with
      h1 | (h2 | h3)
    · exact Or.inl ⟨p, hin_sub p hp h1⟩
    · exact hconn_safe e (List.mem_toFinset.mp h2)
    · exact Or.inl ⟨p, hdown_sub p hp h3⟩
  · simp only [hp, ↓reduceDIte] at he
    exact Or.inl ⟨p, he⟩

/-- Every `Vis`-exclusive edge avoiding `P_in`, `P_conn`, and `P_down` drops to exact load `0`. -/
theorem upstreamSuperEdgeShortcut_edgeLoad_eq_zero
    (σ : G.Profile) (Vis : Finset Player) {w₁ w₂ : V}
    (P_in : ∀ p ∈ Vis, G.graph.Walk (G.src p) w₁)
    (P_conn : G.graph.Walk w₁ w₂)
    (P_down : ∀ p ∈ Vis, G.graph.Walk w₂ (G.dst p))
    {e : Sym2 V}
    (hexcl : ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) → p ∈ Vis)
    (hnot_in : ∀ p (hp : p ∈ Vis), e ∉ (P_in p hp).edges.toFinset)
    (hnot_conn : e ∉ P_conn.edges.toFinset)
    (hnot_down : ∀ p (hp : p ∈ Vis), e ∉ (P_down p hp).edges.toFinset) :
    G.edgeLoad (G.upstreamSuperEdgeShortcutProfile σ Vis P_in P_conn P_down) e = 0 := by
  unfold ShapleyNetworkGame.edgeLoad
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ hep
  unfold upstreamSuperEdgeShortcutProfile at hep
  by_cases hp : p ∈ Vis
  · simp only [hp, ↓reduceDIte] at hep
    rcases G.mem_pathEdgeFinset_upstreamSuperEdgeShortcut (P_in p hp) P_conn (P_down p hp) hep with
      h1 | (h2 | h3)
    · exact hnot_in p hp h1
    · exact hnot_conn h2
    · exact hnot_down p hp h3
  · simp only [hp, ↓reduceDIte] at hep
    exact hp (hexcl p hep)

/-- **Upstream-to-Downstream Coalesced Super-Edge Shortcut Potential Theorem**:
In any multi-source multi-sink game `G`, if an upstream walk `W_up : w₁ → u₁` is used exclusively
by `Vis` and is edge-disjoint from each `P_in p` and `P_down p` (`p ∈ Vis`), rerouting `Vis` along
any connector `P_conn : w₁ → w₂` onto `P_down p` (with **no** disjointness assumptions on `P_conn`)
satisfies
`Φ(τ) - Φ(σ) ≤ harmonicSum Vis.card * (walkEdgeCost P_conn - walkEdgeCost W_up)`. -/
theorem rosenthalPotential_upstreamSuperEdgeShortcut_sub_le
    (σ : G.Profile) (Vis : Finset Player) {w₁ u₁ w₂ : V}
    (W_up : G.graph.Walk w₁ u₁)
    (P_in : ∀ p ∈ Vis, G.graph.Walk (G.src p) w₁)
    (P_conn : G.graph.Walk w₁ w₂)
    (P_down : ∀ p ∈ Vis, G.graph.Walk w₂ (G.dst p))
    (hin_sub : ∀ p (hp : p ∈ Vis), (P_in p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hdown_sub : ∀ p (hp : p ∈ Vis), (P_down p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hWup_iff : ∀ e ∈ W_up.edges.toFinset, ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) ↔ p ∈ Vis)
    (hdisj_in : ∀ p (hp : p ∈ Vis), Disjoint W_up.edges.toFinset (P_in p hp).edges.toFinset)
    (hdisj_down : ∀ p (hp : p ∈ Vis), Disjoint W_up.edges.toFinset (P_down p hp).edges.toFinset) :
    G.rosenthalPotential (G.upstreamSuperEdgeShortcutProfile σ Vis P_in P_conn P_down) -
        G.rosenthalPotential σ ≤
      harmonicSum Vis.card * (G.walkEdgeCost P_conn - G.walkEdgeCost W_up) := by
  let τ := G.upstreamSuperEdgeShortcutProfile σ Vis P_in P_conn P_down
  have hload_Wup : ∀ e ∈ W_up.edges.toFinset, G.edgeLoad σ e = Vis.card := by
    intro e he
    unfold ShapleyNetworkGame.edgeLoad
    have hset : (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) = Vis := by
      ext p; simp [hWup_iff e he p]
    rw [hset]
  have hnot_conn_le :
      ∀ e : Sym2 V, e ∉ P_conn.edges.toFinset → G.edgeLoad τ e ≤ G.edgeLoad σ e := by
    intro e hnot_c
    apply card_le_card
    intro p hp
    have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
    rw [mem_filter]
    refine ⟨mem_univ p, ?_⟩
    dsimp only [τ, upstreamSuperEdgeShortcutProfile] at hep
    by_cases hpV : p ∈ Vis
    · simp only [hpV, ↓reduceDIte] at hep
      rcases G.mem_pathEdgeFinset_upstreamSuperEdgeShortcut (P_in p hpV) P_conn (P_down p hpV)
          hep with h1 | (h2 | h3)
      · exact hin_sub p hpV h1
      · exact absurd h2 hnot_c
      · exact hdown_sub p hpV h3
    · simp only [hpV, ↓reduceDIte] at hep
      exact hep
  have hadd_le : ∀ e : Sym2 V, G.edgeLoad τ e ≤ G.edgeLoad σ e + Vis.card := by
    intro e
    have hsub :
        univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (τ p)) ⊆
          (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) ∪ Vis := by
      intro p hp
      have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
      by_cases hpV : p ∈ Vis
      · exact mem_union_right _ hpV
      · dsimp only [τ, upstreamSuperEdgeShortcutProfile] at hep
        simp only [hpV, ↓reduceDIte] at hep
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ p, hep⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hedge :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e) ≤
          harmonicSum Vis.card *
            ((if e ∈ P_conn.edges.toFinset then (1 : ℝ) else 0) -
              (if e ∈ W_up.edges.toFinset then (1 : ℝ) else 0)) := by
    intro e _
    by_cases heW : e ∈ W_up.edges.toFinset
    · by_cases heC : e ∈ P_conn.edges.toFinset
      · have hle_V : G.edgeLoad τ e ≤ Vis.card := by
          have hsub :
              univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (τ p)) ⊆ Vis := by
            intro p hp
            have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
            by_contra hnotV
            dsimp only [τ, upstreamSuperEdgeShortcutProfile] at hep
            simp only [hnotV, ↓reduceDIte] at hep
            exact hnotV ((hWup_iff e heW p).mp hep)
          exact card_le_card hsub
        have hm := harmonicSum_mono (hle_V.trans_eq (hload_Wup e heW).symm)
        simp only [heC, heW, ↓reduceIte, sub_self, mul_zero]
        linarith
      · have hz : G.edgeLoad τ e = 0 :=
          G.upstreamSuperEdgeShortcut_edgeLoad_eq_zero σ Vis P_in P_conn P_down
            (fun p hp ↦ (hWup_iff e heW p).mp hp)
            (fun p hp ↦ Finset.disjoint_left.mp (hdisj_in p hp) heW)
            heC
            (fun p hp ↦ Finset.disjoint_left.mp (hdisj_down p hp) heW)
        rw [hz, hload_Wup e heW]
        have h0 : harmonicSum 0 = 0 := rfl
        simp only [h0, heC, heW, ↓reduceIte]
        ring_nf
        exact le_rfl
    · by_cases heC : e ∈ P_conn.edges.toFinset
      · have h1 := (harmonicSum_mono (hadd_le e)).trans
          (harmonicSum_add_le_sbc (G.edgeLoad σ e) Vis.card)
        simp only [heC, heW, ↓reduceIte, sub_zero, mul_one]
        linarith
      · have hm := harmonicSum_mono (hnot_conn_le e heC)
        simp only [heC, heW, ↓reduceIte, sub_self, mul_zero]
        linarith
  have hpot_diff :
      G.rosenthalPotential τ - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro e _; ring
  have hwalk_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        G.walkEdgeCost W =
          ∑ e ∈ G.graph.edgeFinset, if e ∈ W.edges.toFinset then G.cost e else 0 := by
    intro x y W
    unfold ShapleyNetworkGame.walkEdgeCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sbc W)]
  rw [hpot_diff]
  calc (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e)))
      ≤ ∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (harmonicSum Vis.card *
              ((if e ∈ P_conn.edges.toFinset then (1 : ℝ) else 0) -
                (if e ∈ W_up.edges.toFinset then (1 : ℝ) else 0))) :=
        sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hedge e he) (G.cost_nonneg e)
    _ = harmonicSum Vis.card * (G.walkEdgeCost P_conn - G.walkEdgeCost W_up) := by
        rw [hwalk_eq P_conn, hwalk_eq W_up, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl; intro e _; split_ifs <;> ring

end UpstreamCoalescedShortcut


/-! ## 2. Sibling Coalesced Super-Edge Group Absorption -/

section SiblingCoalescedAbsorption

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Sibling coalesced super-edge absorption profile: reroutes every `p ∈ Vis₁` (`G.dst p = r`)
along `P_in p : src p → w₁`, `P_conn : w₁ → w₂`, `W₂ : w₂ → u₂`, and `P_suf₂ : u₂ → r`. -/
noncomputable def siblingSuperEdgeAbsorbProfile
    (σ : G.Profile) (Vis₁ : Finset Player) {w₁ w₂ u₂ r : V}
    (hdst : ∀ p ∈ Vis₁, G.dst p = r)
    (P_in : ∀ p ∈ Vis₁, G.graph.Walk (G.src p) w₁)
    (P_conn : G.graph.Walk w₁ w₂)
    (W₂ : G.graph.Walk w₂ u₂)
    (P_suf₂ : G.graph.Walk u₂ r) : G.Profile :=
  G.upstreamSuperEdgeShortcutProfile σ Vis₁ P_in P_conn
    (fun p hp ↦ W₂.append (G.castDstWalk (hdst p hp).symm P_suf₂))

lemma eoptConfined_siblingSuperEdgeAbsorbProfile
    (E_opt : Set (Sym2 V)) (σ : G.Profile) (Vis₁ : Finset Player) {w₁ w₂ u₂ r : V}
    (hdst : ∀ p ∈ Vis₁, G.dst p = r)
    (P_in : ∀ p ∈ Vis₁, G.graph.Walk (G.src p) w₁)
    (P_conn : G.graph.Walk w₁ w₂)
    (W₂ : G.graph.Walk w₂ u₂)
    (P_suf₂ : G.graph.Walk u₂ r)
    (hin_sub : ∀ p (hp : p ∈ Vis₁), (P_in p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hW₂_act : ∀ e ∈ W₂.edges.toFinset, ∃ q' : Player, e ∈ G.pathEdgeFinset (σ q'))
    (hsuf₂_act : ∀ e ∈ P_suf₂.edges.toFinset, ∃ q' : Player, e ∈ G.pathEdgeFinset (σ q'))
    (hconn_safe : ∀ e ∈ P_conn.edges,
      (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt) :
    G.EoptConfined E_opt σ
      (G.siblingSuperEdgeAbsorbProfile σ Vis₁ hdst P_in P_conn W₂ P_suf₂) := by
  intro p e he
  unfold siblingSuperEdgeAbsorbProfile upstreamSuperEdgeShortcutProfile at he
  by_cases hp : p ∈ Vis₁
  · simp only [hp, ↓reduceDIte] at he
    rcases G.mem_pathEdgeFinset_upstreamSuperEdgeShortcut (P_in p hp) P_conn
        (W₂.append (G.castDstWalk (hdst p hp).symm P_suf₂)) he with h1 | (h2 | h3)
    · exact Or.inl ⟨p, hin_sub p hp h1⟩
    · exact hconn_safe e (List.mem_toFinset.mp h2)
    · have hm := List.mem_toFinset.mp h3
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hm
      rcases hm with hW | hS
      · exact Or.inl (hW₂_act e (List.mem_toFinset.mpr hW))
      · exact Or.inl (hsuf₂_act e (List.mem_toFinset.mpr hS))
  · simp only [hp, ↓reduceDIte] at he
    exact Or.inl ⟨p, he⟩

/-- Every `Vis₁`-exclusive edge avoiding `P_in`, `P_conn`, `W₂`, and `P_suf₂` drops to load `0`. -/
theorem siblingSuperEdgeAbsorb_edgeLoad_eq_zero
    (σ : G.Profile) (Vis₁ : Finset Player) {w₁ w₂ u₂ r : V}
    (hdst : ∀ p ∈ Vis₁, G.dst p = r)
    (P_in : ∀ p ∈ Vis₁, G.graph.Walk (G.src p) w₁)
    (P_conn : G.graph.Walk w₁ w₂)
    (W₂ : G.graph.Walk w₂ u₂)
    (P_suf₂ : G.graph.Walk u₂ r)
    {e : Sym2 V}
    (hexcl : ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) → p ∈ Vis₁)
    (hnot_in : ∀ p (hp : p ∈ Vis₁), e ∉ (P_in p hp).edges.toFinset)
    (hnot_conn : e ∉ P_conn.edges.toFinset)
    (hnot_W₂ : e ∉ W₂.edges.toFinset)
    (hnot_suf₂ : e ∉ P_suf₂.edges.toFinset) :
    G.edgeLoad (G.siblingSuperEdgeAbsorbProfile σ Vis₁ hdst P_in P_conn W₂ P_suf₂) e = 0 := by
  refine G.upstreamSuperEdgeShortcut_edgeLoad_eq_zero σ Vis₁ P_in P_conn
    (fun p hp ↦ W₂.append (G.castDstWalk (hdst p hp).symm P_suf₂))
    hexcl hnot_in hnot_conn ?_
  intro p hp hmem
  have hm := List.mem_toFinset.mp hmem
  rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hm
  rcases hm with hW | hS
  · exact hnot_W₂ (List.mem_toFinset.mpr hW)
  · exact hnot_suf₂ (List.mem_toFinset.mpr hS)

/-- **Sibling Coalesced Super-Edge Group Absorption Potential Theorem**:
Without constructing LCAs or assuming `P_conn`-disjointness, rerouting nonempty visitor group
`Vis₁` (`L₁ = Vis₁.card ≥ 1`) from exclusive super-edge `W₁ : w₁ → u₁` and shared suffix
`P_suf₁ : u₁ → r` across `P_conn : w₁ → w₂` onto a disjoint sibling super-edge `W₂ : w₂ → u₂`
(with current load `≥ L₂` on `W₂` and active suffix `P_suf₂ : u₂ → r`) changes Rosenthal's
potential by at most
`-H_{L₁} · walkEdgeCost W₁ + (H_{L₂ + L₁} - H_{L₂}) · walkEdgeCost W₂`
`  + L₁ · (Pay_σ(P_suf₂) - Pay_σ(P_suf₁)) + H_{L₁} · walkEdgeCost P_conn`. -/
theorem rosenthalPotential_siblingSuperEdgeAbsorb_sub_le
    (σ : G.Profile) (Vis₁ : Finset Player) {w₁ u₁ w₂ u₂ r : V}
    (hVis₁_pos : 1 ≤ Vis₁.card)
    (hdst : ∀ p ∈ Vis₁, G.dst p = r)
    (P_in : ∀ p ∈ Vis₁, G.graph.Walk (G.src p) w₁)
    (W₁ : G.graph.Walk w₁ u₁)
    (P_suf₁ : G.graph.Walk u₁ r)
    (P_conn : G.graph.Walk w₁ w₂)
    (W₂ : G.graph.Walk w₂ u₂)
    (P_suf₂ : G.graph.Walk u₂ r)
    (L₂ : ℕ)
    (hin_sub : ∀ p (hp : p ∈ Vis₁), (P_in p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hW₁_iff : ∀ e ∈ W₁.edges.toFinset, ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) ↔ p ∈ Vis₁)
    (hsuf₁_sub : ∀ p ∈ Vis₁, P_suf₁.edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hdisj_W₁_in : ∀ p (hp : p ∈ Vis₁), Disjoint W₁.edges.toFinset (P_in p hp).edges.toFinset)
    (hdisj_W₁_suf₁ : Disjoint W₁.edges.toFinset P_suf₁.edges.toFinset)
    (hdisj_suf₁_in : ∀ p (hp : p ∈ Vis₁),
      Disjoint P_suf₁.edges.toFinset (P_in p hp).edges.toFinset)
    (hdisj_W₁_W₂ : Disjoint W₁.edges.toFinset W₂.edges.toFinset)
    (hdisj_W₁_suf₂ : Disjoint W₁.edges.toFinset P_suf₂.edges.toFinset)
    (hdisj_W₂_suf₂ : Disjoint W₂.edges.toFinset P_suf₂.edges.toFinset)
    (hW₂_disj_Vis₁ : ∀ p ∈ Vis₁, Disjoint W₂.edges.toFinset (G.pathEdgeFinset (σ p)))
    (hW₂_load_ge : ∀ e ∈ W₂.edges.toFinset, L₂ ≤ G.edgeLoad σ e)
    (hsuf₂_pos : ∀ e ∈ P_suf₂.edges.toFinset, 0 < G.edgeLoad σ e) :
    let L₁ := Vis₁.card
    G.rosenthalPotential (G.siblingSuperEdgeAbsorbProfile σ Vis₁ hdst P_in P_conn W₂ P_suf₂) -
        G.rosenthalPotential σ ≤
      -harmonicSum L₁ * G.walkEdgeCost W₁ +
        (harmonicSum (L₂ + L₁) - harmonicSum L₂) * G.walkEdgeCost W₂ +
        (L₁ : ℝ) *
          ((∑ e ∈ P_suf₂.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
            (∑ e ∈ P_suf₁.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
        harmonicSum L₁ * G.walkEdgeCost P_conn := by
  let L₁ : ℕ := Vis₁.card
  let τ := G.siblingSuperEdgeAbsorbProfile σ Vis₁ hdst P_in P_conn W₂ P_suf₂
  have hHL₁_ge_one : 1 ≤ harmonicSum L₁ := harmonicSum_pos_of_pos (by omega)
  have hHL₁_nn : 0 ≤ harmonicSum L₁ := harmonicSum_nonneg L₁
  have hload_W₁ : ∀ e ∈ W₁.edges.toFinset, G.edgeLoad σ e = L₁ := by
    intro e he
    unfold ShapleyNetworkGame.edgeLoad
    have hset : (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) = Vis₁ := by
      ext p; simp [hW₁_iff e he p]
    rw [hset]
  have hload_suf₁_ge : ∀ e ∈ P_suf₁.edges.toFinset, L₁ ≤ G.edgeLoad σ e := by
    intro e he
    unfold ShapleyNetworkGame.edgeLoad
    exact card_le_card fun p hp ↦ mem_filter.mpr ⟨mem_univ p, hsuf₁_sub p hp he⟩
  have hW₂_disj_suf₁ : Disjoint W₂.edges.toFinset P_suf₁.edges.toFinset := by
    obtain ⟨p₀, hp₀⟩ := card_pos.mp (by omega : 0 < Vis₁.card)
    exact (hW₂_disj_Vis₁ p₀ hp₀).mono_right (hsuf₁_sub p₀ hp₀)
  have hadd_le : ∀ e : Sym2 V, G.edgeLoad τ e ≤ G.edgeLoad σ e + L₁ := by
    intro e
    have hsub :
        univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (τ p)) ⊆
          (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) ∪ Vis₁ := by
      intro p hp
      have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
      by_cases hpV : p ∈ Vis₁
      · exact mem_union_right _ hpV
      · dsimp only [τ, siblingSuperEdgeAbsorbProfile, upstreamSuperEdgeShortcutProfile] at hep
        simp only [hpV, ↓reduceDIte] at hep
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ p, hep⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hstay_le :
      ∀ e : Sym2 V,
        e ∉ P_conn.edges.toFinset →
        e ∉ W₂.edges.toFinset →
        e ∉ P_suf₂.edges.toFinset →
        G.edgeLoad τ e ≤ G.edgeLoad σ e := by
    intro e hnc hnW₂ hnS₂
    apply card_le_card
    intro p hp
    have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
    rw [mem_filter]
    refine ⟨mem_univ p, ?_⟩
    dsimp only [τ, siblingSuperEdgeAbsorbProfile, upstreamSuperEdgeShortcutProfile] at hep
    by_cases hpV : p ∈ Vis₁
    · simp only [hpV, ↓reduceDIte] at hep
      rcases G.mem_pathEdgeFinset_upstreamSuperEdgeShortcut (P_in p hpV) P_conn
          (W₂.append (G.castDstWalk (hdst p hpV).symm P_suf₂)) hep with h1 | (h2 | h3)
      · exact hin_sub p hpV h1
      · exact absurd h2 hnc
      · have hm := List.mem_toFinset.mp h3
        rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hm
        rcases hm with hW | hS
        · exact absurd (List.mem_toFinset.mpr hW) hnW₂
        · exact absurd (List.mem_toFinset.mpr hS) hnS₂
    · simp only [hpV, ↓reduceDIte] at hep
      exact hep
  have hsuf₁_stay_le :
      ∀ e ∈ P_suf₁.edges.toFinset, G.edgeLoad τ e ≤ G.edgeLoad σ e := by
    intro e heS₁
    apply card_le_card
    intro p hp
    have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
    rw [mem_filter]
    refine ⟨mem_univ p, ?_⟩
    by_cases hpV : p ∈ Vis₁
    · exact hsuf₁_sub p hpV heS₁
    · dsimp only [τ, siblingSuperEdgeAbsorbProfile, upstreamSuperEdgeShortcutProfile] at hep
      simp only [hpV, ↓reduceDIte] at hep
      exact hep
  have hsuf₁_drop_le :
      ∀ e ∈ P_suf₁.edges.toFinset,
        e ∉ P_conn.edges.toFinset →
        e ∉ P_suf₂.edges.toFinset →
        G.edgeLoad τ e + L₁ ≤ G.edgeLoad σ e := by
    intro e heS₁ hnc hnS₂
    have hnW₂ : e ∉ W₂.edges.toFinset := Finset.disjoint_right.mp hW₂_disj_suf₁ heS₁
    have hdisj :
        Disjoint (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (τ p)) Vis₁ := by
      rw [Finset.disjoint_left]
      intro p hp_τ hpV
      have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp_τ).2
      dsimp only [τ, siblingSuperEdgeAbsorbProfile, upstreamSuperEdgeShortcutProfile] at hep
      simp only [hpV, ↓reduceDIte] at hep
      rcases G.mem_pathEdgeFinset_upstreamSuperEdgeShortcut (P_in p hpV) P_conn
          (W₂.append (G.castDstWalk (hdst p hpV).symm P_suf₂)) hep with h1 | (h2 | h3)
      · exact Finset.disjoint_left.mp (hdisj_suf₁_in p hpV) heS₁ h1
      · exact hnc h2
      · have hm := List.mem_toFinset.mp h3
        rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hm
        rcases hm with hW | hS
        · exact hnW₂ (List.mem_toFinset.mpr hW)
        · exact hnS₂ (List.mem_toFinset.mpr hS)
    have hsub :
        (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (τ p)) ∪ Vis₁ ⊆
          univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p) := by
      intro p hp
      rw [mem_filter]
      refine ⟨mem_univ p, ?_⟩
      rcases mem_union.mp hp with hp_τ | hpV
      · have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp_τ).2
        by_cases hpV' : p ∈ Vis₁
        · exact hsuf₁_sub p hpV' heS₁
        · dsimp only [τ, siblingSuperEdgeAbsorbProfile, upstreamSuperEdgeShortcutProfile] at hep
          simp only [hpV', ↓reduceDIte] at hep
          exact hep
      · exact hsuf₁_sub p hpV heS₁
    unfold ShapleyNetworkGame.edgeLoad
    dsimp only [L₁]
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card hsub
  have hedge :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e) ≤
          -harmonicSum L₁ * (if e ∈ W₁.edges.toFinset then (1 : ℝ) else 0) +
            (harmonicSum (L₂ + L₁) - harmonicSum L₂) *
              (if e ∈ W₂.edges.toFinset then (1 : ℝ) else 0) +
            (L₁ : ℝ) *
              ((if e ∈ P_suf₂.edges.toFinset then 1 / (G.edgeLoad σ e : ℝ) else 0) -
                (if e ∈ P_suf₁.edges.toFinset then 1 / (G.edgeLoad σ e : ℝ) else 0)) +
            harmonicSum L₁ * (if e ∈ P_conn.edges.toFinset then (1 : ℝ) else 0) := by
    intro e _
    by_cases heW₁ : e ∈ W₁.edges.toFinset
    · have hnS₁ : e ∉ P_suf₁.edges.toFinset := Finset.disjoint_left.mp hdisj_W₁_suf₁ heW₁
      have hnW₂ : e ∉ W₂.edges.toFinset := Finset.disjoint_left.mp hdisj_W₁_W₂ heW₁
      have hnS₂ : e ∉ P_suf₂.edges.toFinset := Finset.disjoint_left.mp hdisj_W₁_suf₂ heW₁
      by_cases heC : e ∈ P_conn.edges.toFinset
      · have hle_V : G.edgeLoad τ e ≤ L₁ := by
          apply card_le_card
          intro p hp
          have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
          by_contra hnotV
          dsimp only [τ, siblingSuperEdgeAbsorbProfile, upstreamSuperEdgeShortcutProfile] at hep
          simp only [hnotV, ↓reduceDIte] at hep
          exact hnotV ((hW₁_iff e heW₁ p).mp hep)
        have hm := harmonicSum_mono (hle_V.trans_eq (hload_W₁ e heW₁).symm)
        simp only [heW₁, hnW₂, hnS₂, hnS₁, heC, ↓reduceIte]
        linarith
      · have hz : G.edgeLoad τ e = 0 :=
          G.siblingSuperEdgeAbsorb_edgeLoad_eq_zero σ Vis₁ hdst P_in P_conn W₂ P_suf₂
            (fun p hp ↦ (hW₁_iff e heW₁ p).mp hp)
            (fun p hp ↦ Finset.disjoint_left.mp (hdisj_W₁_in p hp) heW₁)
            heC hnW₂ hnS₂
        rw [hz, hload_W₁ e heW₁]
        have h0 : harmonicSum 0 = 0 := rfl
        simp only [h0, heW₁, hnW₂, hnS₂, hnS₁, heC, ↓reduceIte]
        linarith
    · by_cases heW₂ : e ∈ W₂.edges.toFinset
      · have hnS₂ : e ∉ P_suf₂.edges.toFinset := Finset.disjoint_left.mp hdisj_W₂_suf₂ heW₂
        have hnS₁ : e ∉ P_suf₁.edges.toFinset := Finset.disjoint_left.mp hW₂_disj_suf₁ heW₂
        have h1 :
            harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e) ≤
              harmonicSum (L₂ + L₁) - harmonicSum L₂ :=
          ((sub_le_sub_right (harmonicSum_mono (hadd_le e)) _).trans
            (harmonicSum_add_sub_antitone_sbc (hW₂_load_ge e heW₂) L₁))
        have hC_nn :
            0 ≤ harmonicSum L₁ * (if e ∈ P_conn.edges.toFinset then (1 : ℝ) else 0) := by
          apply mul_nonneg hHL₁_nn; split_ifs <;> positivity
        simp only [heW₁, heW₂, hnS₂, hnS₁, ↓reduceIte]
        linarith
      · by_cases heS₁ : e ∈ P_suf₁.edges.toFinset
        · have hm_stay := harmonicSum_mono (hsuf₁_stay_le e heS₁)
          have hL_ge := hload_suf₁_ge e heS₁
          have hdiv_le_one : (L₁ : ℝ) * (1 / (G.edgeLoad σ e : ℝ)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by exact_mod_cast (by omega : 0 < G.edgeLoad σ e))]
            exact_mod_cast hL_ge
          by_cases heS₂ : e ∈ P_suf₂.edges.toFinset
          · have hC_nn :
                0 ≤ harmonicSum L₁ * (if e ∈ P_conn.edges.toFinset then (1 : ℝ) else 0) := by
              apply mul_nonneg hHL₁_nn; split_ifs <;> positivity
            simp only [heW₁, heW₂, heS₂, heS₁, ↓reduceIte, sub_self, mul_zero]
            linarith
          · by_cases heC : e ∈ P_conn.edges.toFinset
            · simp only [heW₁, heW₂, heS₂, heS₁, heC, ↓reduceIte, zero_sub, mul_neg, mul_one]
              linarith
            · have hdrop := harmonicSum_sub_ge_div_sbc (hsuf₁_drop_le e heS₁ heC heS₂)
              have hdiv_eq :
                  (L₁ : ℝ) * (1 / (G.edgeLoad σ e : ℝ)) = (L₁ : ℝ) / (G.edgeLoad σ e : ℝ) :=
                mul_one_div _ _
              simp only [heW₁, heW₂, heS₂, heS₁, heC, ↓reduceIte, zero_sub, mul_neg, mul_zero]
              linarith
        · by_cases heS₂ : e ∈ P_suf₂.edges.toFinset
          · have hC_nn :
                0 ≤ harmonicSum L₁ * (if e ∈ P_conn.edges.toFinset then (1 : ℝ) else 0) := by
              apply mul_nonneg hHL₁_nn; split_ifs <;> positivity
            have hL_pos : 0 < G.edgeLoad σ e := hsuf₂_pos e heS₂
            have hL_r_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) := by exact_mod_cast hL_pos
            have h1 :
                harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e) ≤
                  (L₁ : ℝ) / ((G.edgeLoad σ e + 1 : ℕ) : ℝ) :=
              (sub_le_sub_right (harmonicSum_mono (hadd_le e)) _).trans
                (harmonicSum_add_sub_le_div_succ_sbc (G.edgeLoad σ e) L₁)
            have h2 :
                (L₁ : ℝ) / ((G.edgeLoad σ e + 1 : ℕ) : ℝ) ≤
                  (L₁ : ℝ) * (1 / (G.edgeLoad σ e : ℝ)) := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg L₁) hL_r_pos
                (by exact_mod_cast (by omega : G.edgeLoad σ e ≤ G.edgeLoad σ e + 1))
            simp only [heW₁, heW₂, heS₂, heS₁, ↓reduceIte, sub_zero]
            linarith
          · by_cases heC : e ∈ P_conn.edges.toFinset
            · have h1 := (harmonicSum_mono (hadd_le e)).trans
                (harmonicSum_add_le_sbc (G.edgeLoad σ e) L₁)
              simp only [heW₁, heW₂, heS₂, heS₁, heC, ↓reduceIte, sub_self, mul_zero, mul_one]
              linarith
            · have hm := harmonicSum_mono (hstay_le e heC heW₂ heS₂)
              simp only [heW₁, heW₂, heS₂, heS₁, heC, ↓reduceIte, sub_self, mul_zero]
              linarith
  have hpot_diff :
      G.rosenthalPotential τ - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro e _; ring
  have hwalk_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        G.walkEdgeCost W =
          ∑ e ∈ G.graph.edgeFinset, if e ∈ W.edges.toFinset then G.cost e else 0 := by
    intro x y W
    unfold ShapleyNetworkGame.walkEdgeCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sbc W)]
  have hpay_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        (∑ e ∈ W.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
          ∑ e ∈ G.graph.edgeFinset,
            if e ∈ W.edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro x y W
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sbc W)]
  rw [hpot_diff]
  calc (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e)))
      ≤ ∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (-harmonicSum L₁ * (if e ∈ W₁.edges.toFinset then (1 : ℝ) else 0) +
              (harmonicSum (L₂ + L₁) - harmonicSum L₂) *
                (if e ∈ W₂.edges.toFinset then (1 : ℝ) else 0) +
              (L₁ : ℝ) *
                ((if e ∈ P_suf₂.edges.toFinset then 1 / (G.edgeLoad σ e : ℝ) else 0) -
                  (if e ∈ P_suf₁.edges.toFinset then 1 / (G.edgeLoad σ e : ℝ) else 0)) +
              harmonicSum L₁ * (if e ∈ P_conn.edges.toFinset then (1 : ℝ) else 0)) :=
        sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hedge e he) (G.cost_nonneg e)
    _ = -harmonicSum L₁ * G.walkEdgeCost W₁ +
          (harmonicSum (L₂ + L₁) - harmonicSum L₂) * G.walkEdgeCost W₂ +
          (L₁ : ℝ) *
            ((∑ e ∈ P_suf₂.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
              (∑ e ∈ P_suf₁.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
          harmonicSum L₁ * G.walkEdgeCost P_conn := by
        rw [hwalk_eq W₁, hwalk_eq W₂, hwalk_eq P_conn, hpay_eq P_suf₂, hpay_eq P_suf₁,
          ← sum_sub_distrib, mul_sum, mul_sum, mul_sum, mul_sum,
          ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        split_ifs <;> ring

/-- **Smaller-Load Cheaper-Suffix Sibling Coalesced Absorption Corollary**:
Whenever `1 ≤ Vis₁.card ≤ L₂` and `Pay_σ(P_suf₂) ≤ Pay_σ(P_suf₁)`, absorbing `Vis₁` from `W₁`
onto `W₂` across `P_conn` changes Rosenthal's potential by at most
`walkEdgeCost W₂ + harmonicSum Vis₁.card * (walkEdgeCost P_conn - walkEdgeCost W₁)`
(where for `26 ≤ Vis₁.card`, `harmonicSum Vis₁.card > 3.85` dominates the coefficient `1` on `W₂`). -/
theorem siblingSuperEdgeAbsorb_potential_drop_of_le_card
    (σ : G.Profile) (Vis₁ : Finset Player) {w₁ u₁ w₂ u₂ r : V}
    (hVis₁_pos : 1 ≤ Vis₁.card)
    (hdst : ∀ p ∈ Vis₁, G.dst p = r)
    (P_in : ∀ p ∈ Vis₁, G.graph.Walk (G.src p) w₁)
    (W₁ : G.graph.Walk w₁ u₁)
    (P_suf₁ : G.graph.Walk u₁ r)
    (P_conn : G.graph.Walk w₁ w₂)
    (W₂ : G.graph.Walk w₂ u₂)
    (P_suf₂ : G.graph.Walk u₂ r)
    (L₂ : ℕ) (hL₁_le_L₂ : Vis₁.card ≤ L₂)
    (hin_sub : ∀ p (hp : p ∈ Vis₁), (P_in p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hW₁_iff : ∀ e ∈ W₁.edges.toFinset, ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) ↔ p ∈ Vis₁)
    (hsuf₁_sub : ∀ p ∈ Vis₁, P_suf₁.edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hdisj_W₁_in : ∀ p (hp : p ∈ Vis₁), Disjoint W₁.edges.toFinset (P_in p hp).edges.toFinset)
    (hdisj_W₁_suf₁ : Disjoint W₁.edges.toFinset P_suf₁.edges.toFinset)
    (hdisj_suf₁_in : ∀ p (hp : p ∈ Vis₁),
      Disjoint P_suf₁.edges.toFinset (P_in p hp).edges.toFinset)
    (hdisj_W₁_W₂ : Disjoint W₁.edges.toFinset W₂.edges.toFinset)
    (hdisj_W₁_suf₂ : Disjoint W₁.edges.toFinset P_suf₂.edges.toFinset)
    (hdisj_W₂_suf₂ : Disjoint W₂.edges.toFinset P_suf₂.edges.toFinset)
    (hW₂_disj_Vis₁ : ∀ p ∈ Vis₁, Disjoint W₂.edges.toFinset (G.pathEdgeFinset (σ p)))
    (hW₂_load_ge : ∀ e ∈ W₂.edges.toFinset, L₂ ≤ G.edgeLoad σ e)
    (hsuf₂_pos : ∀ e ∈ P_suf₂.edges.toFinset, 0 < G.edgeLoad σ e)
    (hpay_le :
      (∑ e ∈ P_suf₂.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) ≤
        ∑ e ∈ P_suf₁.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) :
    G.rosenthalPotential (G.siblingSuperEdgeAbsorbProfile σ Vis₁ hdst P_in P_conn W₂ P_suf₂) -
        G.rosenthalPotential σ ≤
      G.walkEdgeCost W₂ +
        harmonicSum Vis₁.card * (G.walkEdgeCost P_conn - G.walkEdgeCost W₁) := by
  have hmain :=
    G.rosenthalPotential_siblingSuperEdgeAbsorb_sub_le σ Vis₁ hVis₁_pos hdst P_in W₁ P_suf₁
      P_conn W₂ P_suf₂ L₂ hin_sub hW₁_iff hsuf₁_sub hdisj_W₁_in hdisj_W₁_suf₁ hdisj_suf₁_in
      hdisj_W₁_W₂ hdisj_W₁_suf₂ hdisj_W₂_suf₂ hW₂_disj_Vis₁ hW₂_load_ge hsuf₂_pos
  have hH_le : harmonicSum (L₂ + Vis₁.card) - harmonicSum L₂ ≤ 1 :=
    harmonicSum_add_sub_le_one_of_le hVis₁_pos hL₁_le_L₂
  have hW₂_term :
      (harmonicSum (L₂ + Vis₁.card) - harmonicSum L₂) * G.walkEdgeCost W₂ ≤ G.walkEdgeCost W₂ := by
    nlinarith [G.walkEdgeCost_nonneg W₂]
  have hsuf_term :
      (Vis₁.card : ℝ) *
        ((∑ e ∈ P_suf₂.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
          (∑ e ∈ P_suf₁.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
  linarith

end SiblingCoalescedAbsorption


/-! ## 3. Subtree-Coalesced Simultaneous Zero-Load Ear Activation & High-Load Trajectory Budget -/

section SubtreeEarSimultaneousActivation

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Subtree-coalesced ear activation profile: simultaneously reroutes every `p ∈ Vis` from its
retained prefix `P_in p : src p → u` onto a newly activated ear `W_ear : u → v`, downstream link
`P_gain : v → z`, and retained tail `P_tail p : z → dst p` (valid for general multi-source
multi-sink undirected games). -/
noncomputable def subtreeEarRerouteProfile
    (σ : G.Profile) (Vis : Finset Player) {u v z : V}
    (P_in : ∀ p ∈ Vis, G.graph.Walk (G.src p) u)
    (W_ear : G.graph.Walk u v)
    (P_gain : G.graph.Walk v z)
    (P_tail : ∀ p ∈ Vis, G.graph.Walk z (G.dst p)) : G.Profile :=
  G.upstreamSuperEdgeShortcutProfile σ Vis P_in (W_ear.append P_gain) P_tail

/-- Every `Vis`-exclusive edge avoiding `P_in`, `W_ear`, `P_gain`, and `P_tail` (in particular
the outgoing tree super-edge `W_excl ⊆ P_ab` at `u`) drops immediately to load `0`. -/
theorem subtreeEarReroute_edgeLoad_eq_zero
    (σ : G.Profile) (Vis : Finset Player) {u v z : V}
    (P_in : ∀ p ∈ Vis, G.graph.Walk (G.src p) u)
    (W_ear : G.graph.Walk u v)
    (P_gain : G.graph.Walk v z)
    (P_tail : ∀ p ∈ Vis, G.graph.Walk z (G.dst p))
    {e : Sym2 V}
    (hexcl : ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) → p ∈ Vis)
    (hnot_in : ∀ p (hp : p ∈ Vis), e ∉ (P_in p hp).edges.toFinset)
    (hnot_ear : e ∉ W_ear.edges.toFinset)
    (hnot_gain : e ∉ P_gain.edges.toFinset)
    (hnot_tail : ∀ p (hp : p ∈ Vis), e ∉ (P_tail p hp).edges.toFinset) :
    G.edgeLoad (G.subtreeEarRerouteProfile σ Vis P_in W_ear P_gain P_tail) e = 0 := by
  refine G.upstreamSuperEdgeShortcut_edgeLoad_eq_zero σ Vis P_in (W_ear.append P_gain) P_tail
    hexcl hnot_in ?_ hnot_tail
  intro hm
  have h1 := List.mem_toFinset.mp hm
  rw [Walk.edges_append, List.mem_append] at h1
  rcases h1 with hE | hG
  · exact hnot_ear (List.mem_toFinset.mpr hE)
  · exact hnot_gain (List.mem_toFinset.mpr hG)

/-- **Subtree-Coalesced Simultaneous Zero-Load Ear Activation Potential Theorem**:
When a zero-load ear `W_ear : u → v` (`∀ e ∈ W_ear, edgeLoad σ e = 0`) connects `u` to `v` and
`Vis` (`L = Vis.card ≥ 1`) shares an abandoned segment `P_ab : u → z` (`W_excl ⊆ P_ab` used
exclusively by `Vis`), simultaneously rerouting all `L` players in `Vis` onto
`P_in p ++ W_ear ++ P_gain ++ P_tail p` changes Rosenthal's potential by at most
`L · Δ₁ - (L - H_L) · walkEdgeCost W_ear - (H_L - 1) · (∑ e ∈ W_excl, cost e)`, where
`Δ₁ = walkEdgeCost W_ear + (∑ e ∈ P_gain, cost e / (edgeLoad σ e + 1)) - (∑ e ∈ P_ab, cost e / edgeLoad σ e)`
is the single-player marginal increment. -/
theorem rosenthalPotential_subtreeEarReroute_sub_le
    (σ : G.Profile) (Vis : Finset Player) {u v z : V}
    (hVis_pos : 1 ≤ Vis.card)
    (P_in : ∀ p ∈ Vis, G.graph.Walk (G.src p) u)
    (W_ear : G.graph.Walk u v)
    (P_ab : G.graph.Walk u z)
    (W_excl : Finset (Sym2 V))
    (P_gain : G.graph.Walk v z)
    (P_tail : ∀ p ∈ Vis, G.graph.Walk z (G.dst p))
    (hin_sub : ∀ p (hp : p ∈ Vis), (P_in p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (htail_sub : ∀ p (hp : p ∈ Vis), (P_tail p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hab_sub : ∀ p ∈ Vis, P_ab.edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hWexcl_sub : W_excl ⊆ P_ab.edges.toFinset)
    (hWexcl_iff : ∀ e ∈ W_excl, ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) ↔ p ∈ Vis)
    (hWear_zero : ∀ e ∈ W_ear.edges.toFinset, G.edgeLoad σ e = 0)
    (hdisj_ear_gain : Disjoint W_ear.edges.toFinset P_gain.edges.toFinset)
    (hdisj_ab_gain : Disjoint P_ab.edges.toFinset P_gain.edges.toFinset)
    (hdisj_ab_in : ∀ p (hp : p ∈ Vis), Disjoint P_ab.edges.toFinset (P_in p hp).edges.toFinset)
    (hdisj_ab_tail : ∀ p (hp : p ∈ Vis),
      Disjoint P_ab.edges.toFinset (P_tail p hp).edges.toFinset) :
    let L := Vis.card
    let Δ₁ :=
      G.walkEdgeCost W_ear +
        (∑ e ∈ P_gain.edges.toFinset, G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ)) -
        (∑ e ∈ P_ab.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))
    G.rosenthalPotential (G.subtreeEarRerouteProfile σ Vis P_in W_ear P_gain P_tail) -
        G.rosenthalPotential σ ≤
      (L : ℝ) * Δ₁ -
        ((L : ℝ) - harmonicSum L) * G.walkEdgeCost W_ear -
        (harmonicSum L - 1) * (∑ e ∈ W_excl, G.cost e) := by
  let L : ℕ := Vis.card
  let τ := G.subtreeEarRerouteProfile σ Vis P_in W_ear P_gain P_tail
  have hHL_ge_one : 1 ≤ harmonicSum L := harmonicSum_pos_of_pos (by omega)
  have hdisj_ear_ab : Disjoint W_ear.edges.toFinset P_ab.edges.toFinset := by
    obtain ⟨p₀, hp₀⟩ := card_pos.mp (by omega : 0 < Vis.card)
    rw [Finset.disjoint_left]
    intro e heE heA
    have hpos := G.edgeLoad_pos_of_mem (hab_sub p₀ hp₀ heA)
    have hz := hWear_zero e heE
    omega
  have hadd_le : ∀ e : Sym2 V, G.edgeLoad τ e ≤ G.edgeLoad σ e + L := by
    intro e
    have hsub :
        univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (τ p)) ⊆
          (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) ∪ Vis := by
      intro p hp
      have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
      by_cases hpV : p ∈ Vis
      · exact mem_union_right _ hpV
      · dsimp only [τ, subtreeEarRerouteProfile, upstreamSuperEdgeShortcutProfile] at hep
        simp only [hpV, ↓reduceDIte] at hep
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ p, hep⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hab_drop_le : ∀ e ∈ P_ab.edges.toFinset, G.edgeLoad τ e + L ≤ G.edgeLoad σ e := by
    intro e heA
    have hnE : e ∉ W_ear.edges.toFinset := Finset.disjoint_right.mp hdisj_ear_ab heA
    have hnG : e ∉ P_gain.edges.toFinset := Finset.disjoint_left.mp hdisj_ab_gain heA
    have hdisj : Disjoint (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (τ p)) Vis := by
      rw [Finset.disjoint_left]
      intro p hp_τ hpV
      have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp_τ).2
      dsimp only [τ, subtreeEarRerouteProfile, upstreamSuperEdgeShortcutProfile] at hep
      simp only [hpV, ↓reduceDIte] at hep
      rcases G.mem_pathEdgeFinset_upstreamSuperEdgeShortcut (P_in p hpV)
          (W_ear.append P_gain) (P_tail p hpV) hep with h1 | (h2 | h3)
      · exact Finset.disjoint_left.mp (hdisj_ab_in p hpV) heA h1
      · have hm := List.mem_toFinset.mp h2
        rw [Walk.edges_append, List.mem_append] at hm
        rcases hm with hE | hG
        · exact hnE (List.mem_toFinset.mpr hE)
        · exact hnG (List.mem_toFinset.mpr hG)
      · exact Finset.disjoint_left.mp (hdisj_ab_tail p hpV) heA h3
    have hsub :
        (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (τ p)) ∪ Vis ⊆
          univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p) := by
      intro p hp
      rw [mem_filter]
      refine ⟨mem_univ p, ?_⟩
      rcases mem_union.mp hp with hp_τ | hpV
      · have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp_τ).2
        by_cases hpV' : p ∈ Vis
        · exact hab_sub p hpV' heA
        · dsimp only [τ, subtreeEarRerouteProfile, upstreamSuperEdgeShortcutProfile] at hep
          simp only [hpV', ↓reduceDIte] at hep
          exact hep
      · exact hab_sub p hpV heA
    unfold ShapleyNetworkGame.edgeLoad
    dsimp only [L]
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card hsub
  have hstay_le :
      ∀ e : Sym2 V,
        e ∉ W_ear.edges.toFinset →
        e ∉ P_gain.edges.toFinset →
        G.edgeLoad τ e ≤ G.edgeLoad σ e := by
    intro e hnE hnG
    apply card_le_card
    intro p hp
    have hep : e ∈ G.pathEdgeFinset (τ p) := (mem_filter.mp hp).2
    rw [mem_filter]
    refine ⟨mem_univ p, ?_⟩
    dsimp only [τ, subtreeEarRerouteProfile, upstreamSuperEdgeShortcutProfile] at hep
    by_cases hpV : p ∈ Vis
    · simp only [hpV, ↓reduceDIte] at hep
      rcases G.mem_pathEdgeFinset_upstreamSuperEdgeShortcut (P_in p hpV)
          (W_ear.append P_gain) (P_tail p hpV) hep with h1 | (h2 | h3)
      · exact hin_sub p hpV h1
      · have hm := List.mem_toFinset.mp h2
        rw [Walk.edges_append, List.mem_append] at hm
        rcases hm with hE | hG
        · exact absurd (List.mem_toFinset.mpr hE) hnE
        · exact absurd (List.mem_toFinset.mpr hG) hnG
      · exact htail_sub p hpV h3
    · simp only [hpV, ↓reduceDIte] at hep
      exact hep
  have hedge :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e) ≤
          (L : ℝ) *
              ((if e ∈ W_ear.edges.toFinset then (1 : ℝ) else 0) +
                (if e ∈ P_gain.edges.toFinset then 1 / ((G.edgeLoad σ e + 1 : ℕ) : ℝ) else 0) -
                (if e ∈ P_ab.edges.toFinset then 1 / (G.edgeLoad σ e : ℝ) else 0)) -
            ((L : ℝ) - harmonicSum L) * (if e ∈ W_ear.edges.toFinset then (1 : ℝ) else 0) -
            (harmonicSum L - 1) * (if e ∈ W_excl then (1 : ℝ) else 0) := by
    intro e _
    by_cases heE : e ∈ W_ear.edges.toFinset
    · have hnG : e ∉ P_gain.edges.toFinset := Finset.disjoint_left.mp hdisj_ear_gain heE
      have hnA : e ∉ P_ab.edges.toFinset := Finset.disjoint_left.mp hdisj_ear_ab heE
      have hnX : e ∉ W_excl := fun hX ↦ hnA (hWexcl_sub hX)
      have hz_old : G.edgeLoad σ e = 0 := hWear_zero e heE
      have hle_L : G.edgeLoad τ e ≤ L := by
        have h := hadd_le e; omega
      have hm : harmonicSum (G.edgeLoad τ e) ≤ harmonicSum L := harmonicSum_mono hle_L
      have h0 : harmonicSum 0 = 0 := rfl
      rw [hz_old, h0]
      simp only [heE, hnG, hnA, hnX, ↓reduceIte]
      linarith
    · by_cases heA : e ∈ P_ab.edges.toFinset
      · have hnG : e ∉ P_gain.edges.toFinset := Finset.disjoint_left.mp hdisj_ab_gain heA
        by_cases heX : e ∈ W_excl
        · have hload_X : G.edgeLoad σ e = L := by
            unfold ShapleyNetworkGame.edgeLoad
            have hset : (univ.filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) = Vis := by
              ext p; simp [hWexcl_iff e heX p]
            rw [hset]
          have hdrop := hab_drop_le e heA
          have hz_new : G.edgeLoad τ e = 0 := by omega
          have h0 : harmonicSum 0 = 0 := rfl
          have hLr_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
          have hdiv1 : (L : ℝ) * -(1 / (L : ℝ)) = -1 := by field_simp [hLr_ne]
          rw [hz_new, hload_X, h0]
          simp only [heE, hnG, heA, heX, ↓reduceIte, zero_add, zero_sub]
          linarith
        · have hdrop := harmonicSum_sub_ge_div_sbc (hab_drop_le e heA)
          have hdiv_eq :
              (L : ℝ) * (1 / (G.edgeLoad σ e : ℝ)) = (L : ℝ) / (G.edgeLoad σ e : ℝ) :=
            mul_one_div _ _
          simp only [heE, hnG, heA, heX, ↓reduceIte, zero_add, zero_sub, mul_neg, mul_zero]
          linarith
      · have hnX : e ∉ W_excl := fun hX ↦ heA (hWexcl_sub hX)
        by_cases heG : e ∈ P_gain.edges.toFinset
        · have h1 :
              harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e) ≤
                (L : ℝ) / ((G.edgeLoad σ e + 1 : ℕ) : ℝ) :=
            (sub_le_sub_right (harmonicSum_mono (hadd_le e)) _).trans
              (harmonicSum_add_sub_le_div_succ_sbc (G.edgeLoad σ e) L)
          have hdiv_eq :
              (L : ℝ) * (1 / ((G.edgeLoad σ e + 1 : ℕ) : ℝ)) =
                (L : ℝ) / ((G.edgeLoad σ e + 1 : ℕ) : ℝ) :=
            mul_one_div _ _
          simp only [heE, heG, heA, hnX, ↓reduceIte, zero_add, sub_zero, mul_zero]
          linarith
        · have hm := harmonicSum_mono (hstay_le e heE heG)
          simp only [heE, heG, heA, hnX, ↓reduceIte, add_zero, sub_self, mul_zero]
          linarith
  have hpot_diff :
      G.rosenthalPotential τ - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro e _; ring
  have hwalk_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        G.walkEdgeCost W =
          ∑ e ∈ G.graph.edgeFinset, if e ∈ W.edges.toFinset then G.cost e else 0 := by
    intro x y W
    unfold ShapleyNetworkGame.walkEdgeCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sbc W)]
  have hWexcl_fin : W_excl ⊆ G.graph.edgeFinset :=
    hWexcl_sub.trans (G.walk_toFinset_subset_edgeFinset_sbc P_ab)
  have hexcl_eq :
      (∑ e ∈ W_excl, G.cost e) =
        ∑ e ∈ G.graph.edgeFinset, if e ∈ W_excl then G.cost e else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hWexcl_fin]
  have hgain_eq :
      (∑ e ∈ P_gain.edges.toFinset, G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ)) =
        ∑ e ∈ G.graph.edgeFinset,
          if e ∈ P_gain.edges.toFinset then G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sbc P_gain)]
  have hab_eq :
      (∑ e ∈ P_ab.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
        ∑ e ∈ G.graph.edgeFinset,
          if e ∈ P_ab.edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sbc P_ab)]
  rw [hpot_diff]
  calc (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad τ e) - harmonicSum (G.edgeLoad σ e)))
      ≤ ∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((L : ℝ) *
                ((if e ∈ W_ear.edges.toFinset then (1 : ℝ) else 0) +
                  (if e ∈ P_gain.edges.toFinset then 1 / ((G.edgeLoad σ e + 1 : ℕ) : ℝ) else 0) -
                  (if e ∈ P_ab.edges.toFinset then 1 / (G.edgeLoad σ e : ℝ) else 0)) -
              ((L : ℝ) - harmonicSum L) * (if e ∈ W_ear.edges.toFinset then (1 : ℝ) else 0) -
              (harmonicSum L - 1) * (if e ∈ W_excl then (1 : ℝ) else 0)) :=
        sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hedge e he) (G.cost_nonneg e)
    _ = (L : ℝ) *
          (G.walkEdgeCost W_ear +
            (∑ e ∈ P_gain.edges.toFinset, G.cost e / ((G.edgeLoad σ e + 1 : ℕ) : ℝ)) -
            (∑ e ∈ P_ab.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) -
          ((L : ℝ) - harmonicSum L) * G.walkEdgeCost W_ear -
          (harmonicSum L - 1) * (∑ e ∈ W_excl, G.cost e) := by
        rw [hwalk_eq W_ear, hgain_eq, hab_eq, hexcl_eq,
          ← sum_add_distrib, ← sum_sub_distrib,
          mul_sum, mul_sum, mul_sum,
          ← sum_sub_distrib, ← sum_sub_distrib]
        apply sum_congr rfl
        intro e _
        split_ifs <;> ring

/-- **High-Load Subtree-Ear Trajectory Total-Cost Bound (`≤ socialCost σ₀`)**:
Along any finite potential-nonincreasing trajectory `σ 0, σ 1, …, σ T` (`0 < card Player`, e.g.,
starting from `σ 0 = σ_opt` in any multi-source multi-sink game), for every subset `S_high ⊆ range T`
of steps `t` that perform a subtree-ear activation of edge-cost `c_ear t ≥ 0` at visitor load
`L_step t ≥ 5` with `2 * H_n ≤ L_step t` and `Φ(σ (t + 1)) - Φ(σ t) ≤ -(L_step t - H_{L_step t}) * c_ear t`,
the cumulative cost `∑ t ∈ S_high, c_ear t` of **all** such high-load ear activations across the
entire trajectory is at most `G.socialCost (σ 0)`! -/
theorem highLoad_subtreeEar_trajectory_cost_le_socialCost
    (hcard_pos : 0 < Fintype.card Player)
    (T : ℕ) (σ : ℕ → G.Profile)
    (hmono : ∀ t < T, G.rosenthalPotential (σ (t + 1)) ≤ G.rosenthalPotential (σ t))
    (S_high : Finset ℕ) (hS_sub : S_high ⊆ range T)
    (L_step : ℕ → ℕ) (c_ear : ℕ → ℝ)
    (hc_nn : ∀ t ∈ S_high, 0 ≤ c_ear t)
    (hL5 : ∀ t ∈ S_high, 5 ≤ L_step t)
    (hL_Hn : ∀ t ∈ S_high, 2 * harmonicSum (Fintype.card Player) ≤ (L_step t : ℝ))
    (hdrop : ∀ t ∈ S_high,
      G.rosenthalPotential (σ (t + 1)) - G.rosenthalPotential (σ t) ≤
        -((L_step t : ℝ) - harmonicSum (L_step t)) * c_ear t) :
    (∑ t ∈ S_high, c_ear t) ≤ G.socialCost (σ 0) := by
  let n := Fintype.card Player
  have hHn_pos : 0 < harmonicSum n := lt_of_lt_of_le zero_lt_one (harmonicSum_pos_of_pos hcard_pos)
  have hstep_bound :
      ∀ t ∈ S_high, harmonicSum n * c_ear t ≤
        G.rosenthalPotential (σ t) - G.rosenthalPotential (σ (t + 1)) := by
    intro t ht
    have hhalf := harmonicSum_le_half_of_five_le (hL5 t ht)
    have hLH : harmonicSum n ≤ (L_step t : ℝ) - harmonicSum (L_step t) := by
      linarith [hL_Hn t ht]
    have hmul :
        harmonicSum n * c_ear t ≤ ((L_step t : ℝ) - harmonicSum (L_step t)) * c_ear t :=
      mul_le_mul_of_nonneg_right hLH (hc_nn t ht)
    linarith [hdrop t ht]
  have htele :
      ∀ k : ℕ, k ≤ T →
        (∑ t ∈ range k, (G.rosenthalPotential (σ t) - G.rosenthalPotential (σ (t + 1)))) =
          G.rosenthalPotential (σ 0) - G.rosenthalPotential (σ k) := by
    intro k _
    induction k with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih (by omega)]
      ring
  have hsum_drop :
      harmonicSum n * (∑ t ∈ S_high, c_ear t) ≤ G.rosenthalPotential (σ 0) := by
    rw [mul_sum]
    have h1 :
        (∑ t ∈ S_high, harmonicSum n * c_ear t) ≤
          ∑ t ∈ S_high, (G.rosenthalPotential (σ t) - G.rosenthalPotential (σ (t + 1))) :=
      sum_le_sum hstep_bound
    have h2 :
        (∑ t ∈ S_high, (G.rosenthalPotential (σ t) - G.rosenthalPotential (σ (t + 1)))) ≤
          ∑ t ∈ range T, (G.rosenthalPotential (σ t) - G.rosenthalPotential (σ (t + 1))) :=
      sum_le_sum_of_subset_of_nonneg hS_sub fun t ht _ ↦ by
        linarith [hmono t (mem_range.mp ht)]
    have hpot_T_nn : 0 ≤ G.rosenthalPotential (σ T) :=
      sum_nonneg fun e _ ↦ mul_nonneg (G.cost_nonneg e) (harmonicSum_nonneg _)
    rw [htele T le_rfl] at h2
    linarith
  have hpot0_le : G.rosenthalPotential (σ 0) ≤ harmonicSum n * G.socialCost (σ 0) := by
    unfold ShapleyNetworkGame.rosenthalPotential ShapleyNetworkGame.socialCost
    rw [mul_sum]
    have hfilt :
        (∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad (σ 0) e),
            harmonicSum n * G.cost e) =
          ∑ e ∈ G.graph.edgeFinset,
            if 0 < G.edgeLoad (σ 0) e then harmonicSum n * G.cost e else 0 :=
      sum_filter _ _
    rw [hfilt]
    refine sum_le_sum fun e _ ↦ ?_
    by_cases hpos : 0 < G.edgeLoad (σ 0) e
    · simp only [hpos, ↓reduceIte]
      have hle_n : G.edgeLoad (σ 0) e ≤ n := card_le_univ _
      have hm := harmonicSum_mono hle_n
      nlinarith [G.cost_nonneg e]
    · have hz : G.edgeLoad (σ 0) e = 0 := by omega
      have h0 : harmonicSum 0 = 0 := rfl
      simp [hz, h0]
  have hcomb : harmonicSum n * (∑ t ∈ S_high, c_ear t) ≤ harmonicSum n * G.socialCost (σ 0) :=
    hsum_drop.trans hpot0_le
  exact le_of_mul_le_mul_left hcomb hHn_pos

end SubtreeEarSimultaneousActivation


/-! ## 4. Internal Steiner-Branch Descendant-Closed Full-Ball Absorption -/

section InternalSteinerBranchAbsorption

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private lemma harmonicSum_le_natCast_sbc :
    ∀ m : ℕ, harmonicSum m ≤ (m : ℝ)
  | 0 => by
      have h0 : harmonicSum 0 = 0 := rfl
      simp [h0]
  | m + 1 => by
      have ih := harmonicSum_le_natCast_sbc m
      have hsucc : harmonicSum (m + 1) = harmonicSum m + 1 / ((m + 1 : ℕ) : ℝ) := rfl
      have hinv : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : 1 ≤ m + 1)
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      linarith

private lemma harmonicSum_sum_le_sum_sbc (S : Finset ℕ) (f : ℕ → ℕ) :
    harmonicSum (∑ t ∈ S, f t) ≤ ∑ t ∈ S, harmonicSum (f t) := by
  induction S using Finset.induction_on with
  | empty =>
      have h0 : harmonicSum 0 = 0 := rfl
      simp [h0]
  | @insert t₀ S hnot ih =>
      rw [sum_insert hnot, sum_insert hnot]
      exact (harmonicSum_add_le_sbc (f t₀) (∑ t ∈ S, f t)).trans (add_le_add le_rfl ih)

private lemma harmonicSum_core_ineq_sbc {L' b r s M L : ℕ}
    (hL' : L' ≤ b + s) (hsM : s ≤ M) (hrM : r ≤ M) (hbr : b + r ≤ L) (hL : 0 < L) :
    harmonicSum L' - harmonicSum L ≤ ((M : ℝ) - (r : ℝ)) / (L : ℝ) := by
  have hm1 : harmonicSum L' ≤ harmonicSum (b + M) :=
    harmonicSum_mono (hL'.trans (Nat.add_le_add_left hsM b))
  by_cases hle : b + M ≤ L
  · have hm2 : harmonicSum (b + M) ≤ harmonicSum L := harmonicSum_mono hle
    have hnn : 0 ≤ ((M : ℝ) - (r : ℝ)) / (L : ℝ) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hrM)) (Nat.cast_nonneg L)
    linarith
  · have hlt : L ≤ b + M := by omega
    have hstep : harmonicSum (b + M) - harmonicSum L ≤ ((b + M - L : ℕ) : ℝ) / (L : ℝ) := by
      have h1 := harmonicSum_add_sub_le_div_succ_sbc (L - 1) (b + M - L)
      have hL1 : L - 1 + 1 = L := by omega
      have hadd : (L - 1) + (b + M - L) = (b + M) - 1 := by omega
      -- Simpler direct bound using `harmonicSum_add_sub_le_div_succ_sbc`:
      clear h1 hL1 hadd
      have hd :
          ∀ d : ℕ, harmonicSum (L + d) - harmonicSum L ≤ (d : ℝ) / (L : ℝ) := by
        intro d
        have h2 := harmonicSum_add_sub_le_div_succ_sbc L d
        have h3 : (d : ℝ) / ((L + 1 : ℕ) : ℝ) ≤ (d : ℝ) / (L : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by exact_mod_cast hL)
            (by exact_mod_cast (by omega : L ≤ L + 1))
        exact h2.trans h3
      have h4 := hd (b + M - L)
      rwa [Nat.add_sub_of_le hlt] at h4
    have hnat : b + M - L ≤ M - r := by omega
    have hcast : ((b + M - L : ℕ) : ℝ) ≤ (M : ℝ) - (r : ℝ) := by
      calc ((b + M - L : ℕ) : ℝ)
          ≤ ((M - r : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (M : ℝ) - (r : ℝ) := Nat.cast_sub hrM
    have hdiv : ((b + M - L : ℕ) : ℝ) / (L : ℝ) ≤ ((M : ℝ) - (r : ℝ)) / (L : ℝ) :=
      div_le_div_of_nonneg_right hcast (Nat.cast_nonneg L)
    linarith

private lemma harmonicSum_mid_ineq_sbc {L' b r s M L : ℕ}
    (hL' : L' ≤ b + s) (hb : 1 ≤ b) (hsM : s ≤ M) (hbr : b + r ≤ L) :
    harmonicSum L' - harmonicSum L ≤
      (harmonicSum (M + 1) - 1) - (r : ℝ) / (L : ℝ) := by
  have h1 : harmonicSum L' - harmonicSum b ≤ harmonicSum (M + 1) - 1 := by
    have hm1 : harmonicSum L' ≤ harmonicSum (b + s) := harmonicSum_mono hL'
    have hant := harmonicSum_add_sub_antitone_sbc hb s
    have h1s : harmonicSum (1 + s) - harmonicSum 1 = harmonicSum (s + 1) - 1 := by
      have hH1 : harmonicSum 1 = 1 := by
        dsimp [harmonicSum]; simp
      rw [Nat.add_comm 1 s, hH1]
    have hm2 : harmonicSum (s + 1) ≤ harmonicSum (M + 1) :=
      harmonicSum_mono (Nat.add_le_add_right hsM 1)
    linarith
  have h2 := harmonicSum_sub_ge_div_sbc hbr
  linarith

private lemma harmonicSum_noncore_ineq_sbc {L' b r s L : ℕ}
    (hL' : L' ≤ b + s) (hbr : b + r ≤ L) :
    harmonicSum L' - harmonicSum L ≤ harmonicSum s - (r : ℝ) / (L : ℝ) := by
  have hm := harmonicSum_mono hL'
  have ha := harmonicSum_add_le_sbc b s
  have h2 := harmonicSum_sub_ge_div_sbc hbr
  linarith

/-- **Internal Steiner-Branch Descendant-Closed Tour-Chain Absorption Profile**:
Reroutes every upstream visitor `p ∈ D t` (`t < K`) from its prefix `P_in t ht p hp : src p → w_br t`
backward along `(P_br_pre t).reverse : w_br t → src (q t)` (entirely inside `σ (q t)`), then along
`backChainWalk Q_conn (t + 1) : src (q t) → src i` onto `(W_pre, W_mid, P_suf)`. -/
noncomputable def steinerBranchTourChainAbsorbProfile
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player) (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t))
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t)) : G.Profile :=
  G.descendantTourChainAbsorbProfile σ W_pre W_mid P_suf K q Q_conn D hdst
    (fun t ht p hp ↦ (P_in t ht p hp).append (P_br_pre t).reverse)

/-- Because `(P_br_pre t).reverse` uses only edges already in `σ (q t)`,
`steinerBranchTourChainAbsorbProfile` introduces **zero** new edges outside `supp(σ) ∪ E_opt`. -/
lemma eoptConfined_steinerBranchTourChainAbsorbProfile
    (E_opt : Set (Sym2 V)) (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player) (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t))
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hin_sub : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hbr_pre_sub : ∀ t < K, (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ (q t)))
    (hQ_safe : ∀ h < K, ∀ e ∈ (Q_conn h).edges,
      (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt) :
    G.EoptConfined E_opt σ
      (G.steinerBranchTourChainAbsorbProfile σ W_pre W_mid P_suf K q w_br P_br_pre
        Q_conn D hdst P_in) := by
  intro p e he
  unfold steinerBranchTourChainAbsorbProfile descendantTourChainAbsorbProfile at he
  by_cases hex : ∃ t < K, p ∈ D t
  · simp only [hex, ↓reduceDIte] at he
    let t := Nat.find hex
    have ht : t < K := (Nat.find_spec hex).1
    have hp : p ∈ D t := (Nat.find_spec hex).2
    rcases G.mem_pathEdgeFinset_descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t
        (hdst t ht p hp) ((P_in t ht p hp).append (P_br_pre t).reverse) he with
      hL | (hC | (hPre | (hMid | hSuf)))
    · have hm := List.mem_toFinset.mp hL
      rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hm
      rcases hm with hIn | hBr
      · exact Or.inl ⟨p, hin_sub t ht p hp (List.mem_toFinset.mpr hIn)⟩
      · exact Or.inl ⟨q t, hbr_pre_sub t ht (List.mem_toFinset.mpr hBr)⟩
    · obtain ⟨h, hlt, hm⟩ := mem_edges_backChainWalk Q_conn (t + 1) (List.mem_toFinset.mp hC)
      exact hQ_safe h (by omega) e hm
    · exact Or.inl ⟨i, hWpre_i hPre⟩
    · exact Or.inl ⟨i, hWmid_i hMid⟩
    · exact Or.inl ⟨i, hPsuf_i hSuf⟩
  · simp only [hex, ↓reduceDIte] at he
    exact Or.inl ⟨p, he⟩

/-- **Complete `load → 0` Steiner-Branch Deletion Theorem**:
Every edge `e` (in particular every edge of an absorbed internal Steiner super-edge `W_old(w_br t)`)
whose users in `σ` all belong to `⋃_{t < K} D t` and that avoids `P_in`, `P_br_pre`, `Q_conn`, and
`(W_pre, W_mid, P_suf)` drops immediately to load `0` in `steinerBranchTourChainAbsorbProfile`,
even when `D t` includes arbitrarily many upstream visitors from terminals outside the ball. -/
theorem steinerBranchTourChainAbsorb_edgeLoad_eq_zero
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player) (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t))
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    {e : Sym2 V}
    (hexcl : ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) → ∃ t < K, p ∈ D t)
    (hnot_in : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      e ∉ (P_in t ht p hp).edges.toFinset)
    (hnot_br_pre : ∀ t < K, e ∉ (P_br_pre t).edges.toFinset)
    (hnot_Q : ∀ h < K, e ∉ (Q_conn h).edges.toFinset)
    (hnot_pre : e ∉ W_pre.edges.toFinset)
    (hnot_mid : e ∉ W_mid.edges.toFinset)
    (hnot_suf : e ∉ P_suf.edges.toFinset) :
    G.edgeLoad
      (G.steinerBranchTourChainAbsorbProfile σ W_pre W_mid P_suf K q w_br P_br_pre
        Q_conn D hdst P_in) e = 0 := by
  refine G.descendantTourChainAbsorb_edgeLoad_eq_zero σ W_pre W_mid P_suf K q Q_conn D hdst
    (fun t ht p hp ↦ (P_in t ht p hp).append (P_br_pre t).reverse)
    hexcl ?_ hnot_Q hnot_pre hnot_mid hnot_suf
  intro t ht p hp hm
  have h1 := List.mem_toFinset.mp hm
  rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at h1
  rcases h1 with hIn | hBr
  · exact hnot_in t ht p hp (List.mem_toFinset.mpr hIn)
  · exact hnot_br_pre t ht (List.mem_toFinset.mpr hBr)


omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] in
private lemma steinerBall_connector_cost_le_sbc
    (m : ℕ) (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    {α j₁ K : ℕ} (hjK : j₁ + K ≤ m)
    (hval : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + K))
    (D : ℕ → Finset Player)
    (hD_pos : ∀ t < K, 1 ≤ (D t).card)
    (w_conn : ℕ → ℝ)
    (hw_nn : ∀ h < K, 0 ≤ w_conn h)
    (hw_le : ∀ h < K, w_conn h ≤ c_step (j₁ + h)) :
    (∑ h ∈ range K, harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h) ≤
      ((∑ t ∈ range K, (D t).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) := by
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let M : ℕ := ∑ t ∈ range K, (D t).card
  let F_act := (range K).filter fun h ↦ j₁ + h ∈ Ref
  have hconn_filt :
      (∑ h ∈ range K, harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h) ≤
        ∑ h ∈ F_act, harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h) := by
    have hsplit :
        (∑ h ∈ range K, harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h) =
          ∑ h ∈ range K,
            if j₁ + h ∈ Ref then harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h
            else 0 := by
      refine sum_congr rfl fun h hh ↦ ?_
      have hlt : h < K := mem_range.mp hh
      by_cases href : j₁ + h ∈ Ref
      · simp [href]
      · simp only [href, ↓reduceIte]
        have hlt_m : j₁ + h < m := by omega
        have hnot_pos : ¬ (0 < c_step (j₁ + h)) := fun hp ↦
          href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩)
        have hc0 : c_step (j₁ + h) = 0 :=
          le_antisymm (le_of_not_gt hnot_pos) (hc_nn (j₁ + h) hlt_m)
        have hw0 : w_conn h = 0 :=
          le_antisymm ((hw_le h hlt).trans_eq hc0) (hw_nn h hlt)
        rw [hw0, mul_zero]
    rw [hsplit, ← sum_filter]
    refine sum_le_sum fun h hh ↦ ?_
    have hlt : h < K := mem_range.mp (mem_of_mem_filter _ hh)
    exact mul_le_mul_of_nonneg_left (hw_le h hlt) (harmonicSum_nonneg _)
  have hmaps : ∀ h ∈ F_act, cls (j₁ + h) ∈ range (α - 1) := by
    intro h hh
    rcases mem_filter.mp hh with ⟨hrK, href⟩
    have hlt : h < K := mem_range.mp hrK
    have hico : j₁ + h ∈ Ico j₁ (j₁ + K) := mem_Ico.mpr ⟨by omega, by omega⟩
    have hcls2 : cls (j₁ + h) + 2 ≤ α := hval.2.1 (j₁ + h) (mem_inter.mpr ⟨hico, href⟩)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps
    (fun h ↦ harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h))] at hconn_filt
  have hconn_fib :
      (∑ β ∈ range (α - 1),
          ∑ h ∈ F_act.filter (fun x ↦ cls (j₁ + x) = β),
            harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h)) ≤
        (M : ℝ) *
          (∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun β _ ↦ ?_
    let F_β := F_act.filter fun x ↦ cls (j₁ + x) = β
    have h1 :
        (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h)) ≤
          (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K, (D t).card)) * (256 : ℝ) ^ (β + 1) := by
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
    have hFβ_sub : F_β ⊆ range K := (filter_subset _ _).trans (filter_subset _ _)
    have h2 := sum_harmonicSum_descendant_tail_le_mul_sq K D hD_pos F_β hFβ_sub
    change (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K, (D t).card)) ≤
      (M : ℝ) * (harmonicSum F_β.card) ^ 2 at h2
    have hcard_le :
        F_β.card ≤ (((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card := by
      have himg_sub :
          F_β.image (fun x ↦ j₁ + x) ⊆
            ((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β := by
        intro s hs
        rcases mem_image.mp hs with ⟨x, hx, rfl⟩
        rcases mem_filter.mp hx with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨hrK, href⟩
        have hlt := mem_range.mp hrK
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩, hcls_eq⟩
      have hinj_add : Set.InjOn (fun x ↦ j₁ + x) ↑F_β := by
        intro x₁ _ x₂ _ h; dsimp only at h; omega
      rw [← card_image_of_injOn hinj_add]
      exact card_le_card himg_sub
    have hH_sq_le :
        (harmonicSum F_β.card) ^ 2 ≤
          (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (harmonicSum_nonneg F_β.card) (harmonicSum_mono hcard_le)
    have hpow_β : (0 : ℝ) ≤ (256 : ℝ) ^ (β + 1) := pow_nonneg (by norm_num) _
    have hMr_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hle_prod := mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le hMr_nn)) hpow_β
    exact h1.trans (by linarith)
  have hbud_half :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  exact hconn_filt.trans (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud_half (Nat.cast_nonneg M)))

/-- **Internal Steiner-Branch Descendant-Closed Absorption Potential Theorem**:
When each slot `t < K` splits `σ (q t)` at an internal Steiner branch vertex `w_br t` into a short
prefix `P_br_pre t : src (q t) → w_br t` and a shared branch suffix `E_br_suf t`
(`pathEdgeFinset (σ (q t)) ⊆ (P_br_pre t).edges ∪ E_br_suf t`), and every upstream visitor
`p ∈ D t` traverses `P_in t ht p hp : src p → w_br t` disjoint from `E_br_suf t ⊆ σ p`,
`steinerBranchTourChainAbsorbProfile` changes Rosenthal's potential by at most
`∑_{t < K} |D t| · (Pay_σ(P_suf) - C_{q_t}(σ))`
`  + ∑_{t < K} (|D t| + H_{|D t|}) · walkEdgeCost(P_br_pre t)`
`  + ∑_{h < K} H_{∑_{t ∈ [h, K)} |D t|} · walkEdgeCost(Q_conn h)`
`  + H_M · walkEdgeCost(W_pre) + (H_{M + 1} - 1) · walkEdgeCost(W_mid)`. -/
theorem rosenthalPotential_steinerBranchTourChainAbsorb_sub_le
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player) (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t))
    (E_br_suf : ℕ → Finset (Sym2 V))
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    (hD_disj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂))
    (hi_not_D : ∀ t < K, i ∉ D t)
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hqt_decomp : ∀ t < K,
      G.pathEdgeFinset (σ (q t)) ⊆ (P_br_pre t).edges.toFinset ∪ E_br_suf t)
    (hin_sub : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hsuf_sub : ∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
      E_br_suf t ⊆ G.pathEdgeFinset (σ p))
    (hin_disj : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) :
    let M := ∑ t ∈ range K, (D t).card
    G.rosenthalPotential
        (G.steinerBranchTourChainAbsorbProfile σ W_pre W_mid P_suf K q w_br P_br_pre
          Q_conn D hdst P_in) -
        G.rosenthalPotential σ ≤
      (∑ t ∈ range K,
          ((D t).card : ℝ) *
            ((∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
              G.playerCost σ (q t))) +
        (∑ t ∈ range K,
          (((D t).card : ℝ) + harmonicSum (D t).card) * G.walkEdgeCost (P_br_pre t)) +
        (∑ h ∈ range K,
          harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h)) +
        harmonicSum M * G.walkEdgeCost W_pre +
        (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid := by
  let M : ℕ := ∑ t ∈ range K, (D t).card
  let σ' :=
    G.steinerBranchTourChainAbsorbProfile σ W_pre W_mid P_suf K q w_br P_br_pre Q_conn D hdst P_in
  let S_all : Finset Player := (range K).biUnion D
  have hpw_disj : (↑(range K) : Set ℕ).PairwiseDisjoint D := by
    intro t₁ ht₁ t₂ ht₂ hne
    exact hD_disj (mem_range.mp (mem_coe.mp ht₁)) (mem_range.mp (mem_coe.mp ht₂)) hne
  have hS_all_card : S_all.card = M := card_biUnion hpw_disj
  have hi_not_S : i ∉ S_all := by
    intro hiS
    rcases mem_biUnion.mp hiS with ⟨t, ht, hiD⟩
    exact hi_not_D t (mem_range.mp ht) hiD
  let isInEdge : Sym2 V → Player → Prop := fun e p ↦
    ∃ (t : ℕ) (ht : t < K) (hp : p ∈ D t), e ∈ (P_in t ht p hp).edges.toFinset
  let B_out : Sym2 V → Finset Player := fun e ↦
    (univ \ S_all).filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)
  let B_in : Sym2 V → Finset Player := fun e ↦ S_all.filter (isInEdge e)
  let B_stay : Sym2 V → Finset Player := fun e ↦ B_out e ∪ B_in e
  let R_tail : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ E_br_suf t then D t else ∅
  let B_new_edges : ℕ → Finset (Sym2 V) := fun t ↦
    (P_br_pre t).edges.toFinset ∪ (backChainWalk Q_conn (t + 1)).edges.toFinset ∪
      W_pre.edges.toFinset ∪ W_mid.edges.toFinset ∪ P_suf.edges.toFinset
  let S_new : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ B_new_edges t then D t else ∅
  let b : Sym2 V → ℕ := fun e ↦ (B_stay e).card
  let r : Sym2 V → ℕ := fun e ↦ (R_tail e).card
  let s : Sym2 V → ℕ := fun e ↦ (S_new e).card
  have hR_sub_S : ∀ e : Sym2 V, R_tail e ⊆ S_all := by
    intro e p hp
    rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
    by_cases heq : e ∈ E_br_suf t
    · simp only [heq, ↓reduceIte] at hpt; exact mem_biUnion.mpr ⟨t, ht, hpt⟩
    · simp [heq] at hpt
  have hr_le_M : ∀ e : Sym2 V, r e ≤ M := fun e ↦
    (card_le_card (hR_sub_S e)).trans_eq hS_all_card
  have hs_le_M : ∀ e : Sym2 V, s e ≤ M := by
    intro e
    have hsub : S_new e ⊆ S_all := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
      by_cases hec : e ∈ B_new_edges t
      · simp only [hec, ↓reduceIte] at hpt; exact mem_biUnion.mpr ⟨t, ht, hpt⟩
      · simp [hec] at hpt
    exact (card_le_card hsub).trans_eq hS_all_card
  have hr_eq_sum :
      ∀ e : Sym2 V,
        r e = ∑ t ∈ range K, if e ∈ E_br_suf t then (D t).card else 0 := by
    intro e
    dsimp only [r, R_tail]
    have hpw_r :
        (↑(range K) : Set ℕ).PairwiseDisjoint
          (fun t ↦ if e ∈ E_br_suf t then D t else ∅) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine (hpw_disj ht₁ ht₂ hne).mono ?_ ?_
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
    rw [card_biUnion hpw_r]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  have hbr_le_load : ∀ e : Sym2 V, b e + r e ≤ G.edgeLoad σ e := by
    intro e
    have hdisj_br : Disjoint (B_stay e) (R_tail e) := by
      rw [disjoint_union_left]
      refine ⟨disjoint_sdiff_self_left.mono (filter_subset _ _) (hR_sub_S e), ?_⟩
      rw [Finset.disjoint_left]
      intro p hp_bi hp_rt
      rcases (mem_filter.mp hp_bi).2 with ⟨t₁, ht₁, hp₁, he_in⟩
      rcases mem_biUnion.mp hp_rt with ⟨t₂, ht₂_r, hp_ite⟩
      have ht₂ : t₂ < K := mem_range.mp ht₂_r
      by_cases he_br : e ∈ E_br_suf t₂
      · simp only [he_br, ↓reduceIte] at hp_ite
        have hteq : t₁ = t₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hD_disj ht₁ ht₂ hne) hp₁ hp_ite
        subst hteq
        exact Finset.disjoint_left.mp (hin_disj t₁ ht₁ p hp₁) he_in he_br
      · simp [he_br] at hp_ite
    have hsub_load :
        B_stay e ∪ R_tail e ⊆ univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) := by
      intro p hp
      rw [mem_filter]
      refine ⟨mem_univ p, ?_⟩
      rcases mem_union.mp hp with hp_bs | hp_rt
      · rcases mem_union.mp hp_bs with hp_out | hp_bi
        · exact (mem_filter.mp hp_out).2
        · rcases (mem_filter.mp hp_bi).2 with ⟨t, ht, hp_D, he_in⟩
          exact hin_sub t ht p hp_D he_in
      · rcases mem_biUnion.mp hp_rt with ⟨t, ht_r, hp_ite⟩
        have ht : t < K := mem_range.mp ht_r
        by_cases he_br : e ∈ E_br_suf t
        · simp only [he_br, ↓reduceIte] at hp_ite
          exact hsuf_sub t ht p hp_ite he_br
        · simp [he_br] at hp_ite
    dsimp only [b, r]
    unfold ShapleyNetworkGame.edgeLoad
    rw [← card_union_of_disjoint hdisj_br]
    exact card_le_card hsub_load
  have hload_σ'_le : ∀ e : Sym2 V, G.edgeLoad σ' e ≤ b e + s e := by
    intro e
    have hsub' :
        univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) ⊆
          B_stay e ∪ S_new e := by
      intro p hp
      have hep : e ∈ G.pathEdgeFinset (σ' p) := (mem_filter.mp hp).2
      dsimp only [σ', steinerBranchTourChainAbsorbProfile] at hep
      by_cases hpS : p ∈ S_all
      · rcases mem_biUnion.mp hpS with ⟨t, ht_r, hp_D⟩
        have ht : t < K := mem_range.mp ht_r
        rw [G.descendantTourChainAbsorbProfile_apply_mem σ W_pre W_mid P_suf K q Q_conn D hdst
          (fun t' ht' p' hp' ↦ (P_in t' ht' p' hp').append (P_br_pre t').reverse)
          hD_disj ht hp_D] at hep
        rcases G.mem_pathEdgeFinset_descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t
            (hdst t ht p hp_D) ((P_in t ht p hp_D).append (P_br_pre t).reverse) hep with
          hL | (hC | (hPre | (hMid | hSuf)))
        · have hm := List.mem_toFinset.mp hL
          rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hm
          rcases hm with hIn | hBr
          · exact mem_union_left _ (mem_union_right _
              (mem_filter.mpr ⟨hpS, ⟨t, ht, hp_D, List.mem_toFinset.mpr hIn⟩⟩))
          · have he_bn : e ∈ B_new_edges t :=
              mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
                (List.mem_toFinset.mpr hBr))))
            exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bn, hp_D]⟩)
        · have he_bn : e ∈ B_new_edges t :=
            mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hC)))
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bn, hp_D]⟩)
        · have he_bn : e ∈ B_new_edges t :=
            mem_union_left _ (mem_union_left _ (mem_union_right _ hPre))
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bn, hp_D]⟩)
        · have he_bn : e ∈ B_new_edges t :=
            mem_union_left _ (mem_union_right _ hMid)
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bn, hp_D]⟩)
        · have he_bn : e ∈ B_new_edges t := mem_union_right _ hSuf
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bn, hp_D]⟩)
      · have hnotD : ∀ t < K, p ∉ D t := fun t ht hpD ↦
          hpS (mem_biUnion.mpr ⟨t, mem_range.mpr ht, hpD⟩)
        rw [G.descendantTourChainAbsorbProfile_apply_not_mem σ W_pre W_mid P_suf K q Q_conn D hdst
          (fun t' ht' p' hp' ↦ (P_in t' ht' p' hp').append (P_br_pre t').reverse) hnotD] at hep
        exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ p, hpS⟩, hep⟩))
    exact (card_le_card hsub').trans (card_union_le _ _)
  have hH_succ_ge_one : 0 ≤ harmonicSum (M + 1) - 1 := by
    have h1 := harmonicSum_pos_of_pos (Nat.succ_pos M)
    linarith
  have hedge_bound :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e) ≤
          ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) - (r e : ℝ)) /
              (G.edgeLoad σ e : ℝ) +
            (harmonicSum (M + 1) - 1) *
              (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) +
            harmonicSum M *
              (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) +
            (∑ t ∈ range K,
              harmonicSum (D t).card *
                (if e ∈ (P_br_pre t).edges.toFinset then (1 : ℝ) else 0)) +
            (∑ h ∈ range K,
              harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0)) := by
    intro e _
    have hMid_nn :
        0 ≤ (harmonicSum (M + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg hH_succ_ge_one; split_ifs <;> positivity
    have hPre_nn :
        0 ≤ harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg (harmonicSum_nonneg M); split_ifs <;> positivity
    have hBr_nn :
        0 ≤ ∑ t ∈ range K,
          harmonicSum (D t).card *
            (if e ∈ (P_br_pre t).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro t _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    have hQ_nn :
        0 ≤ ∑ h ∈ range K,
          harmonicSum (∑ t ∈ Ico h K, (D t).card) *
            (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro h _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    by_cases hps : e ∈ P_suf.edges.toFinset
    · have hpos : 0 < G.edgeLoad σ e := G.edgeLoad_pos_of_mem (hPsuf_i hps)
      have h1 := harmonicSum_core_ineq_sbc
        (hload_σ'_le e) (hs_le_M e) (hr_le_M e) (hbr_le_load e) hpos
      simp only [hps, ↓reduceIte]
      linarith
    · by_cases hwm : e ∈ W_mid.edges.toFinset
      · have hi_out : i ∈ B_out e :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hWmid_i hwm⟩
        have hb_pos : 1 ≤ b e := card_pos.mpr ⟨i, mem_union_left _ hi_out⟩
        have h1 := harmonicSum_mid_ineq_sbc
          (hload_σ'_le e) hb_pos (hs_le_M e) (hbr_le_load e)
        simp only [hps, hwm, ↓reduceIte, zero_sub, neg_div, mul_one]
        linarith
      · by_cases hwp : e ∈ W_pre.edges.toFinset
        · have h1 := harmonicSum_noncore_ineq_sbc (hload_σ'_le e) (hbr_le_load e)
          have h2 : harmonicSum (s e) ≤ harmonicSum M := harmonicSum_mono (hs_le_M e)
          simp only [hps, hwm, hwp, ↓reduceIte, zero_sub, neg_div, mul_one, mul_zero]
          linarith
        · have h1 := harmonicSum_noncore_ineq_sbc (hload_σ'_le e) (hbr_le_load e)
          let S_rev : Finset Player :=
            (range K).biUnion fun t ↦
              if e ∈ (P_br_pre t).edges.toFinset then D t else ∅
          let S_Q : Finset Player :=
            (range K).biUnion fun t ↦
              if e ∈ (backChainWalk Q_conn (t + 1)).edges.toFinset then D t else ∅
          have hs_sub_union : S_new e ⊆ S_rev ∪ S_Q := by
            intro p hp
            rcases mem_biUnion.mp hp with ⟨t, ht_r, hpt⟩
            by_cases hec : e ∈ B_new_edges t
            · simp only [hec, ↓reduceIte] at hpt
              dsimp only [B_new_edges] at hec
              rcases mem_union.mp hec with he1234 | heSuf
              · rcases mem_union.mp he1234 with he123 | heMid
                · rcases mem_union.mp he123 with he12 | hePre
                  · rcases mem_union.mp he12 with heBr | heC
                    · exact mem_union_left _ (mem_biUnion.mpr ⟨t, ht_r, by simp [heBr, hpt]⟩)
                    · exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [heC, hpt]⟩)
                  · exact absurd hePre hwp
                · exact absurd heMid hwm
              · exact absurd heSuf hps
            · simp [hec] at hpt
          have hs_split :
              harmonicSum (s e) ≤ harmonicSum S_rev.card + harmonicSum S_Q.card :=
            (harmonicSum_mono ((card_le_card hs_sub_union).trans (card_union_le _ _))).trans
              (harmonicSum_add_le_sbc S_rev.card S_Q.card)
          have hSrev_le :
              harmonicSum S_rev.card ≤
                ∑ t ∈ range K,
                  harmonicSum (D t).card *
                    (if e ∈ (P_br_pre t).edges.toFinset then (1 : ℝ) else 0) := by
            have hpw_rev :
                (↑(range K) : Set ℕ).PairwiseDisjoint
                  (fun t ↦ if e ∈ (P_br_pre t).edges.toFinset then D t else ∅) := by
              intro t₁ ht₁ t₂ ht₂ hne
              refine (hpw_disj ht₁ ht₂ hne).mono ?_ ?_
              · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
              · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
            have hc_rev :
                S_rev.card =
                  ∑ t ∈ range K,
                    if e ∈ (P_br_pre t).edges.toFinset then (D t).card else 0 := by
              dsimp only [S_rev]
              rw [card_biUnion hpw_rev]
              refine sum_congr rfl fun t _ ↦ ?_
              split_ifs <;> simp
            rw [hc_rev]
            refine (harmonicSum_sum_le_sum_sbc (range K) _).trans ?_
            refine sum_le_sum fun t _ ↦ ?_
            have h0 : harmonicSum 0 = 0 := rfl
            split_ifs <;> simp [h0]
          have hSQ_le :
              harmonicSum S_Q.card ≤
                ∑ h ∈ range K,
                  harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                    (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
            by_cases hsQ0 : S_Q.card = 0
            · rw [hsQ0, show harmonicSum 0 = 0 from rfl]; exact hQ_nn
            · obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hsQ0)
              have hex_h : ∃ h < K, e ∈ (Q_conn h).edges.toFinset := by
                rcases mem_biUnion.mp hp₀ with ⟨t, ht_r, hpt⟩
                have ht : t < K := mem_range.mp ht_r
                by_cases heC : e ∈ (backChainWalk Q_conn (t + 1)).edges.toFinset
                · obtain ⟨h, hlt, hm⟩ :=
                    mem_edges_backChainWalk Q_conn (t + 1) (List.mem_toFinset.mp heC)
                  exact ⟨h, by omega, List.mem_toFinset.mpr hm⟩
                · simp [heC] at hpt
              let h₀ := Nat.find hex_h
              have hh₀_lt : h₀ < K := (Nat.find_spec hex_h).1
              have hh₀_mem : e ∈ (Q_conn h₀).edges.toFinset := (Nat.find_spec hex_h).2
              have hSQ_sub_ico : S_Q ⊆ (Ico h₀ K).biUnion D := by
                intro p hp
                rcases mem_biUnion.mp hp with ⟨t, ht_r, hpt⟩
                have ht : t < K := mem_range.mp ht_r
                by_cases heC : e ∈ (backChainWalk Q_conn (t + 1)).edges.toFinset
                · simp only [heC, ↓reduceIte] at hpt
                  obtain ⟨h, hlt, hm⟩ :=
                    mem_edges_backChainWalk Q_conn (t + 1) (List.mem_toFinset.mp heC)
                  have hh_ge : h₀ ≤ h :=
                    Nat.find_min' hex_h ⟨by omega, List.mem_toFinset.mpr hm⟩
                  exact mem_biUnion.mpr ⟨t, mem_Ico.mpr ⟨by omega, ht⟩, hpt⟩
                · simp [heC] at hpt
              have hpw_ico : (↑(Ico h₀ K) : Set ℕ).PairwiseDisjoint D := by
                intro t₁ ht₁ t₂ ht₂ hne
                exact hD_disj (mem_Ico.mp (mem_coe.mp ht₁)).2 (mem_Ico.mp (mem_coe.mp ht₂)).2 hne
              have hsQ_le_ico : S_Q.card ≤ ∑ t ∈ Ico h₀ K, (D t).card :=
                (card_le_card hSQ_sub_ico).trans_eq (card_biUnion hpw_ico)
              have hterm_le :
                  harmonicSum (∑ t ∈ Ico h₀ K, (D t).card) ≤
                    ∑ h ∈ range K,
                      harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                        (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
                have hval_h₀ :
                    harmonicSum (∑ t ∈ Ico h₀ K, (D t).card) =
                      harmonicSum (∑ t ∈ Ico h₀ K, (D t).card) *
                        (if e ∈ (Q_conn h₀).edges.toFinset then (1 : ℝ) else 0) := by
                  simp [hh₀_mem]
                rw [hval_h₀]
                exact single_le_sum
                  (f := fun h ↦ harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                    (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))
                  (fun h _ ↦ by
                    apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity)
                  (mem_range.mpr hh₀_lt)
              exact (harmonicSum_mono hsQ_le_ico).trans hterm_le
          simp only [hps, hwm, hwp, ↓reduceIte, zero_sub, neg_div, mul_zero]
          linarith
  have hpot_diff :
      G.rosenthalPotential σ' - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro e _; ring
  have hwalk_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        G.walkEdgeCost W =
          ∑ e ∈ G.graph.edgeFinset, if e ∈ W.edges.toFinset then G.cost e else 0 := by
    intro x y W
    unfold ShapleyNetworkGame.walkEdgeCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sbc W)]
  have hps_eq :
      (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
        ∑ e ∈ G.graph.edgeFinset,
          if e ∈ P_suf.edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sbc P_suf)]
  have hplayer_eq :
      ∀ p : Player,
        G.playerCost σ p =
          ∑ e ∈ G.graph.edgeFinset,
            if e ∈ G.pathEdgeFinset (σ p) then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro p
    unfold ShapleyNetworkGame.playerCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ p))]
  have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
    Nat.cast_sum (range K) (fun t ↦ (D t).card)
  have hqt_point :
      ∀ t ∈ range K, ∀ e ∈ G.graph.edgeFinset,
        (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) -
            (if e ∈ (P_br_pre t).edges.toFinset then G.cost e else 0) ≤
          if e ∈ E_br_suf t then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro t ht e _
    have ht_lt : t < K := mem_range.mp ht
    have hc_nn := G.cost_nonneg e
    have hdiv_nn : 0 ≤ G.cost e / (G.edgeLoad σ e : ℝ) :=
      div_nonneg hc_nn (Nat.cast_nonneg _)
    by_cases heq : e ∈ G.pathEdgeFinset (σ (q t))
    · have hl_pos : 0 < G.edgeLoad σ e := G.edgeLoad_pos_of_mem heq
      have hdiv_le_c : G.cost e / (G.edgeLoad σ e : ℝ) ≤ G.cost e := by
        have h1 : (1 : ℝ) ≤ (G.edgeLoad σ e : ℝ) := by exact_mod_cast hl_pos
        calc G.cost e / (G.edgeLoad σ e : ℝ)
            ≤ G.cost e / 1 := div_le_div_of_nonneg_left hc_nn zero_lt_one h1
          _ = G.cost e := div_one _
      by_cases heBr : e ∈ (P_br_pre t).edges.toFinset
      · simp only [heq, heBr, ↓reduceIte]
        split_ifs <;> linarith
      · have heSuf : e ∈ E_br_suf t :=
          (mem_union.mp (hqt_decomp t ht_lt heq)).resolve_left heBr
        simp [heq, heBr, heSuf]
    · simp only [heq, ↓reduceIte, zero_sub]
      split_ifs <;> linarith
  have hneg_r_le :
      ∀ e ∈ G.graph.edgeFinset,
        -G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ)) ≤
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((if e ∈ (P_br_pre t).edges.toFinset then G.cost e else 0) -
                (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) := by
    intro e he
    have hr_cast :
        (r e : ℝ) =
          ∑ t ∈ range K, if e ∈ E_br_suf t then ((D t).card : ℝ) else 0 := by
      rw [hr_eq_sum e, Nat.cast_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    have h1 :
        G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ)) =
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              (if e ∈ E_br_suf t then G.cost e / (G.edgeLoad σ e : ℝ) else 0) := by
      rw [hr_cast, div_eq_mul_inv, sum_mul, mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    have h2 :
        (∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) -
                (if e ∈ (P_br_pre t).edges.toFinset then G.cost e else 0))) ≤
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              (if e ∈ E_br_suf t then G.cost e / (G.edgeLoad σ e : ℝ) else 0) := by
      refine sum_le_sum fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_left (hqt_point t ht e he) (Nat.cast_nonneg _)
    have hneg_eq :
        -(∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) -
                (if e ∈ (P_br_pre t).edges.toFinset then G.cost e else 0))) =
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((if e ∈ (P_br_pre t).edges.toFinset then G.cost e else 0) -
                (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun t _ ↦ by ring
    linarith
  have hsum_le :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e))) ≤
        ∑ e ∈ G.graph.edgeFinset,
          (G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
              (G.edgeLoad σ e : ℝ)) +
            (∑ t ∈ range K,
              ((D t).card : ℝ) *
                ((if e ∈ (P_br_pre t).edges.toFinset then G.cost e else 0) -
                  (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ)
                   else 0))) +
            G.cost e *
              ((harmonicSum (M + 1) - 1) *
                (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (∑ t ∈ range K,
                harmonicSum (D t).card *
                  (if e ∈ (P_br_pre t).edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (∑ h ∈ range K,
                harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                  (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))) := by
    refine sum_le_sum fun e he ↦ ?_
    have hb1 := mul_le_mul_of_nonneg_left (hedge_bound e he) (G.cost_nonneg e)
    have hb2 := hneg_r_le e he
    have hsplit_div :
        G.cost e *
            (((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) - (r e : ℝ)) /
              (G.edgeLoad σ e : ℝ)) =
          G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
              (G.edgeLoad σ e : ℝ)) +
            (-G.cost e * ((r e : ℝ) / (G.edgeLoad σ e : ℝ))) := by ring
    linarith
  have hpart_ps :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
            (G.edgeLoad σ e : ℝ))) =
        ∑ t ∈ range K,
          ((D t).card : ℝ) *
            (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
    rw [← sum_mul, ← hM_cast, hps_eq, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_qt :
      (∑ e ∈ G.graph.edgeFinset,
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((if e ∈ (P_br_pre t).edges.toFinset then G.cost e else 0) -
                (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ)
                 else 0))) =
        (∑ t ∈ range K, ((D t).card : ℝ) * G.walkEdgeCost (P_br_pre t)) -
          (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t)) := by
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hwalk_eq (P_br_pre t), hplayer_eq (q t), mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ ↦ by ring
  have hpart_mid :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((harmonicSum (M + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0))) =
        (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid := by
    rw [hwalk_eq W_mid, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_pre :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0))) =
        harmonicSum M * G.walkEdgeCost W_pre := by
    rw [hwalk_eq W_pre, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_br :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ t ∈ range K,
              harmonicSum (D t).card *
                (if e ∈ (P_br_pre t).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ t ∈ range K, harmonicSum (D t).card * G.walkEdgeCost (P_br_pre t) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hwalk_eq (P_br_pre t), mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_Q :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K,
              harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range K,
          harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [hwalk_eq (Q_conn h), mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  rw [hpot_diff]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    hpart_ps, hpart_qt, hpart_mid, hpart_pre, hpart_br, hpart_Q] at hsum_le
  have hcore_diff :
      (∑ t ∈ range K,
          ((D t).card : ℝ) *
            (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) -
        (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t)) =
      ∑ t ∈ range K,
        ((D t).card : ℝ) *
          ((∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
            G.playerCost σ (q t)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro t _; ring
  have hbr_comb :
      (∑ t ∈ range K, ((D t).card : ℝ) * G.walkEdgeCost (P_br_pre t)) +
        (∑ t ∈ range K, harmonicSum (D t).card * G.walkEdgeCost (P_br_pre t)) =
      ∑ t ∈ range K,
        (((D t).card : ℝ) + harmonicSum (D t).card) * G.walkEdgeCost (P_br_pre t) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro t _; ring
  linarith

/-- **Scheduled Internal Steiner-Branch Descendant-Closed Abandon-or-Absorb Theorem**:
Starting from *any* post-activation profile `σ_act` (`∀ p ≠ i, pathEdgeFinset (σ_act p) ⊆ E_base`),
leak-free base-frozen homogenization reaches `σ_fr` (`Φ(σ_fr) ≤ Φ(σ_act)`) preserving `σ_fr i = σ_act i`
and load `1` on `W_mid`, at which **either**:
1. activator `i` solo-abandons `W_mid` back into `E_base` (`Φ(τ_ab) < Φ(σ_act)` and `W_mid` drops to
   load `0`), **or**
2. for *every* internal Steiner-branch visitor decomposition `(w_br, P_br_pre, E_br_suf, D, P_in)`
   with `walkEdgeCost (P_br_pre t) ≤ (1 / 32) * walkEdgeCost W_mid` (`t < K`, `M = ∑_{t < K} |D t| ≥ K ≥ 25`),
   `steinerBranchTourChainAbsorbProfile` keeps all paths in `E_base ∪ pathEdgeFinset (σ_act i)`,
   deletes every `(range K).biUnion D`-exclusive Steiner super-edge immediately to load `0`, and
   strictly decreases Rosenthal's potential by more than `(3 / 8) * M * walkEdgeCost W_mid`! -/
theorem scheduled_steinerBranch_abandon_or_absorb
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V))
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player →
      a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₁ K : ℕ} (hα : 2 ≤ α) (hK25 : 25 ≤ K) (hK_lt : K < Fintype.card Player)
    (hjK : j₁ + K ≤ 2 * Fintype.card Player)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + K))
    (σ_act : G.Profile)
    (hact_base : ∀ p : Player, p ≠ a (j₁ % Fintype.card Player) →
      ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base)
    {w v_head : V}
    (W_pre : G.graph.Walk (G.src (a (j₁ % Fintype.card Player))) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst (a (j₁ % Fintype.card Player))))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hdisj_mid_suf : Disjoint W_mid.edges.toFinset P_suf.edges.toFinset)
    (hWmid_not_base : ∀ e ∈ W_mid.edges.toFinset, e ∉ E_base)
    (hmid_cls : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid)
    (hpre_le : G.walkEdgeCost W_pre ≤ 2 * G.walkEdgeCost W_mid) :
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
    (∃ σ_fr : G.Profile,
      G.BaseConfinedExcept E_base (a (j₁ % Fintype.card Player)) σ_act σ_fr ∧
      G.IsBaseFrozenLocalMin E_base (a (j₁ % Fintype.card Player)) σ_fr ∧
      G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act ∧
      ∀ (w_br : ℕ → V)
        (P_br_pre : ∀ t : ℕ,
          G.graph.Walk (G.src (a (((j₁ + t) + 1) % Fintype.card Player))) (w_br t))
        (E_br_suf : ℕ → Finset (Sym2 V))
        (D : ℕ → Finset Player)
        (P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t)),
        (∀ t < K, 1 ≤ (D t).card) →
        (∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂)) →
        (∀ t < K, a (j₁ % Fintype.card Player) ∉ D t) →
        (∀ t < K, (P_br_pre t).edges.toFinset ⊆
          G.pathEdgeFinset (σ_fr (a (((j₁ + t) + 1) % Fintype.card Player)))) →
        (∀ t < K, G.walkEdgeCost (P_br_pre t) ≤ (1 / 32 : ℝ) * G.walkEdgeCost W_mid) →
        (∀ t < K,
          G.pathEdgeFinset (σ_fr (a (((j₁ + t) + 1) % Fintype.card Player))) ⊆
            (P_br_pre t).edges.toFinset ∪ E_br_suf t) →
        (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
          (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr p)) →
        (∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
          E_br_suf t ⊆ G.pathEdgeFinset (σ_fr p)) →
        (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
          Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) →
        ∃ τ_abs : G.Profile,
          (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
            e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player)))) ∧
          (∀ e : Sym2 V,
            (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K, p ∈ D t) →
            (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
              e ∉ (P_in t ht p hp).edges.toFinset) →
            (∀ t < K, e ∉ (P_br_pre t).edges.toFinset) →
            (∀ h < K, e ∉ (Q_step (j₁ + h)).edges.toFinset) →
            e ∉ W_pre.edges.toFinset →
            e ∉ W_mid.edges.toFinset →
            e ∉ P_suf.edges.toFinset →
            G.edgeLoad τ_abs e = 0) ∧
          G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
            -(3 / 8 : ℝ) * ((∑ t ∈ range K, (D t).card : ℕ) : ℝ) * G.walkEdgeCost W_mid) := by
  let n : ℕ := Fintype.card Player
  let m : ℕ := 2 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let i : Player := a (j₁ % n)
  let q : ℕ → Player := fun t ↦ a (((j₁ + t) + 1) % n)
  have hcard : 0 < n := by omega
  have hq_ne_i : ∀ t < K, q t ≠ i := by
    intro t ht heq
    have hmod := hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    change ((j₁ + t) + 1) % Fintype.card Player = j₁ % Fintype.card Player at hmod
    have hd1 := Nat.div_add_mod ((j₁ + t) + 1) (Fintype.card Player)
    have hd2 := Nat.div_add_mod j₁ (Fintype.card Player)
    rw [hmod] at hd1
    have hle_div : j₁ / Fintype.card Player ≤ ((j₁ + t) + 1) / Fintype.card Player :=
      Nat.div_le_div_right (by omega)
    rcases eq_or_lt_of_le hle_div with hdiv_eq | hdiv_lt
    · rw [← hdiv_eq] at hd1
      omega
    · have hmul :
          Fintype.card Player * (j₁ / Fintype.card Player + 1) ≤
            Fintype.card Player * (((j₁ + t) + 1) / Fintype.card Player) :=
        Nat.mul_le_mul_left _ hdiv_lt
      have hexp :
          Fintype.card Player * (j₁ / Fintype.card Player + 1) =
            Fintype.card Player * (j₁ / Fintype.card Player) + Fintype.card Player := by ring
      omega
  obtain ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, hsole_fr⟩ :=
    G.exists_isBaseFrozenLocalMin_preserving_soleUser E_base i σ_act hact_base
  have hother_base : ∀ p : Player, p ≠ i → ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base :=
    hbc_fr.2
  have hload1_fr : ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad σ_fr e = 1 :=
    fun e he ↦ hsole_fr e (hWmid_i he) (hWmid_not_base e he)
  have hWpre_fr : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hWpre_i
  have hWmid_fr : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hWmid_i
  have hPsuf_fr : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hPsuf_i
  let q₀ : Player := q 0
  have hq₀_ne_i : q₀ ≠ i := hq_ne_i 0 (by omega)
  let p_ab : G.graph.Path (G.src i) (G.dst i) :=
    ((Q_step j₁).append
      (G.castDstWalk ((hmulticast q₀).trans (hmulticast i).symm) (σ_fr q₀).1)).toPath
  let τ_ab : G.Profile := Function.update σ_fr i p_ab
  have hτ_ab_base : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base := by
    intro p e he
    by_cases hpi : p = i
    · subst hpi
      dsimp only [τ_ab] at he
      rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hQ | hq₀
      · exact hQ_base j₁ (by omega) e hQ
      · exact hother_base q₀ hq₀_ne_i e ((G.mem_pathEdgeFinset (σ_fr q₀) e).mpr hq₀)
    · dsimp only [τ_ab] at he
      rw [Function.update_of_ne hpi] at he
      exact hother_base p hpi e he
  have hτ_ab_zero : ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0 := by
    intro e he
    unfold ShapleyNetworkGame.edgeLoad
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hep
    exact hWmid_not_base e he (hτ_ab_base p e hep)
  by_cases habandon : G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr
  · exact Or.inl ⟨τ_ab, hτ_ab_base, hτ_ab_zero, lt_of_lt_of_le habandon hpot_fr_le⟩
  · refine Or.inr ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, ?_⟩
    have hpot_ge : G.rosenthalPotential σ_fr ≤ G.rosenthalPotential τ_ab :=
      le_of_not_gt habandon
    have hpc_le_ab : G.playerCost σ_fr i ≤ G.playerCost τ_ab i := by
      have hex := G.rosenthalPotential_update_sub σ_fr i p_ab
      change G.rosenthalPotential τ_ab - G.rosenthalPotential σ_fr =
        G.playerCost τ_ab i - G.playerCost σ_fr i at hex
      linarith
    have hpc_ab_upper :
        G.playerCost τ_ab i ≤ G.walkEdgeCost (Q_step j₁) + G.playerCost σ_fr q₀ := by
      have hsub_ab :
          G.pathEdgeFinset (τ_ab i) ⊆
            (Q_step j₁).edges.toFinset ∪ G.pathEdgeFinset (σ_fr q₀) := by
        intro e he
        dsimp only [τ_ab] at he
        rw [Function.update_self] at he
        have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
        rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
        rcases hsub with hQ | hq₀
        · exact mem_union_left _ (List.mem_toFinset.mpr hQ)
        · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ_fr q₀) e).mpr hq₀)
      have hpoint_ab :
          ∀ e ∈ G.pathEdgeFinset (τ_ab i),
            G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤
              (if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then
                  G.cost e / (G.edgeLoad σ_fr e : ℝ) else 0) := by
        intro e he
        have hl_ab_pos : 0 < G.edgeLoad τ_ab e := G.edgeLoad_pos_of_mem he
        by_cases heq₀ : e ∈ G.pathEdgeFinset (σ_fr q₀)
        · have hl_ge : G.edgeLoad σ_fr e ≤ G.edgeLoad τ_ab e := by
            apply card_le_card
            intro p hp
            rw [mem_filter] at hp ⊢
            refine ⟨mem_univ p, ?_⟩
            by_cases hpi : p = i
            · rwa [hpi]
            · dsimp only [τ_ab]; rw [Function.update_of_ne hpi]; exact hp.2
          have hl_σ_pos : (0 : ℝ) < (G.edgeLoad σ_fr e : ℝ) :=
            Nat.cast_pos.mpr (card_pos.mpr ⟨q₀, mem_filter.mpr ⟨mem_univ q₀, heq₀⟩⟩)
          have hdiv_le :
              G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
            div_le_div_of_nonneg_left (G.cost_nonneg e) hl_σ_pos (by exact_mod_cast hl_ge)
          have hQ_nn : 0 ≤ (if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) := by
            split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
          simp only [heq₀, ↓reduceIte]
          linarith
        · have heQ : e ∈ (Q_step j₁).edges.toFinset :=
            (mem_union.mp (hsub_ab he)).resolve_right heq₀
          have hdiv1 : G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e := by
            have h1r : (1 : ℝ) ≤ (G.edgeLoad τ_ab e : ℝ) := by exact_mod_cast hl_ab_pos
            calc G.cost e / (G.edgeLoad τ_ab e : ℝ)
                ≤ G.cost e / 1 :=
                  div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1r
              _ = G.cost e := div_one _
          simp only [heQ, heq₀, ↓reduceIte, add_zero]
          exact hdiv1
      unfold ShapleyNetworkGame.playerCost
      calc (∑ e ∈ G.pathEdgeFinset (τ_ab i), G.cost e / (G.edgeLoad τ_ab e : ℝ))
          ≤ ∑ e ∈ G.pathEdgeFinset (τ_ab i),
              ((if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum hpoint_ab
        _ ≤ ∑ e ∈ G.graph.edgeFinset,
              ((if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum_of_subset_of_nonneg (G.pathEdgeFinset_subset_edgeFinset _)
              (fun e _ _ ↦ by
                apply add_nonneg
                · split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
                · split_ifs <;> [exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _); exact le_rfl])
        _ = G.walkEdgeCost (Q_step j₁) +
              ∑ e ∈ G.pathEdgeFinset (σ_fr q₀), G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
            rw [sum_add_distrib]
            congr 1
            · unfold ShapleyNetworkGame.walkEdgeCost
              rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sbc (Q_step j₁))]
            · rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ_fr q₀))]
    have hQj₁_le : G.walkEdgeCost (Q_step j₁) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
      have hj₁_lt_m : j₁ < m := by omega
      have h1 := hQ_cost j₁ hj₁_lt_m
      by_cases hpos_j₁ : 0 < c_step j₁
      · have href_j₁ : j₁ ∈ Ico j₁ (j₁ + K) ∩ Ref :=
          mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩,
            mem_filter.mpr ⟨mem_range.mpr hj₁_lt_m, hpos_j₁⟩⟩
        have hcls_j₁ : cls j₁ + 2 ≤ α := hval.2.1 j₁ href_j₁
        have hone_j₁ : 1 ≤ c_step j₁ := hc_one j₁ hj₁_lt_m hpos_j₁
        have hlt_pow : c_step j₁ < (256 : ℝ) ^ (cls j₁ + 1) := (dyadicClass256_spec hone_j₁).2
        have hpow_le : (256 : ℝ) ^ (cls j₁ + 1) ≤ (256 : ℝ) ^ (α - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          have hα1 : α = (α - 1) + 1 := by omega
          conv_rhs => rw [hα1, pow_succ]
          ring
        linarith
      · have hc0 : c_step j₁ ≤ 0 := le_of_not_gt hpos_j₁
        have hpow_nn : (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
        linarith
    have hhom_qt :
        ∀ t ∈ range K,
          G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α := by
      intro t ht
      have ht_lt : t < K := mem_range.mp ht
      have hval_t : IsValidHarmonicRange Ref cls α (j₁ + 1) ((j₁ + 1) + t) :=
        isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right _ t) (by omega) hval
      have hne_fr : ∀ x ≤ ((j₁ + 1) + t) - (j₁ + 1), a (((j₁ + 1) + x) % n) ≠ i := by
        intro x hx
        have hxK : x < K := by omega
        have heq_qx : a (((j₁ + 1) + x) % n) = q x := by
          dsimp only [q]; congr 2; omega
        rw [heq_qx]
        exact hq_ne_i x hxK
      have habs_t :=
        G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le hmulticast hcard hmin_fr
          a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
          (j_L := j₁ + 1) (j_R := (j₁ + 1) + t) (by omega) (by omega) hne_fr hval_t
      have hq_t_eq : a (((j₁ + 1) + t) % n) = q t := by
        dsimp only [q]; congr 2; omega
      change |G.playerCost σ_fr q₀ - G.playerCost σ_fr (a (((j₁ + 1) + t) % n))| ≤
        (256 : ℝ) ^ α / 32 at habs_t
      rw [hq_t_eq] at habs_t
      linarith [(abs_le.mp habs_t).2]
    let Q_conn : ∀ h : ℕ,
        G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h)
      | 0 => (Q_step j₁).reverse
      | h' + 1 => (Q_step (j₁ + (h' + 1))).reverse
    have hQ_conn_edges :
        ∀ h < K, (Q_conn h).edges.toFinset = (Q_step (j₁ + h)).edges.toFinset := by
      intro h _
      have hrev_fs : ∀ {x y : V} (P : G.graph.Walk x y),
          P.reverse.edges.toFinset = P.edges.toFinset := by
        intro x y P; ext e; simp [Walk.edges_reverse]
      cases h with
      | zero => exact hrev_fs (Q_step j₁)
      | succ h' => exact hrev_fs (Q_step (j₁ + (h' + 1)))
    have hQ_conn_cost :
        ∀ h < K, G.walkEdgeCost (Q_conn h) = G.walkEdgeCost (Q_step (j₁ + h)) := by
      intro h hh; unfold walkEdgeCost; rw [hQ_conn_edges h hh]
    have hQ_conn_base :
        ∀ h < K, ∀ e ∈ (Q_conn h).edges,
          (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_fr q')) ∨ e ∈ E_base := by
      intro h hh e he
      have hmem : e ∈ (Q_step (j₁ + h)).edges :=
        List.mem_toFinset.mp ((hQ_conn_edges h hh) ▸ List.mem_toFinset.mpr he)
      exact Or.inr (hQ_base (j₁ + h) (by omega) e hmem)
    intro w_br P_br_pre E_br_suf D P_in hD_pos hD_disj hi_not_D hbr_pre_sub hbr_pre_cost
      hqt_decomp hin_sub hsuf_sub hin_disj
    let M : ℕ := ∑ t ∈ range K, (D t).card
    have hK_le_M : K ≤ M := by
      calc K = ∑ _t ∈ range K, 1 := by simp
        _ ≤ ∑ t ∈ range K, (D t).card := sum_le_sum fun t ht ↦ hD_pos t (mem_range.mp ht)
    have hM25 : 25 ≤ M := hK25.trans hK_le_M
    have hdst_D : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i :=
      fun _ _ p _ ↦ (hmulticast p).trans (hmulticast i).symm
    let τ_abs :=
      G.steinerBranchTourChainAbsorbProfile σ_fr W_pre W_mid P_suf K q w_br P_br_pre
        Q_conn D hdst_D P_in
    have hconf_abs : G.EoptConfined E_base σ_fr τ_abs :=
      G.eoptConfined_steinerBranchTourChainAbsorbProfile E_base σ_fr W_pre W_mid P_suf K q w_br
        P_br_pre Q_conn D hdst_D P_in hWpre_fr hWmid_fr hPsuf_fr hin_sub hbr_pre_sub hQ_conn_base
    have hτ_abs_supp :
        ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
          e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i) := by
      intro p e he
      rcases hconf_abs p e he with ⟨q', hq'⟩ | hbase_e
      · by_cases hq'i : q' = i
        · subst hq'i; rw [hbc_fr.1] at hq'; exact Or.inr hq'
        · exact Or.inl (hother_base q' hq'i e hq')
      · exact Or.inl hbase_e
    have hτ_abs_zero :
        ∀ e : Sym2 V,
          (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K, p ∈ D t) →
          (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
            e ∉ (P_in t ht p hp).edges.toFinset) →
          (∀ t < K, e ∉ (P_br_pre t).edges.toFinset) →
          (∀ h < K, e ∉ (Q_step (j₁ + h)).edges.toFinset) →
          e ∉ W_pre.edges.toFinset →
          e ∉ W_mid.edges.toFinset →
          e ∉ P_suf.edges.toFinset →
          G.edgeLoad τ_abs e = 0 := by
      intro e hexcl hnot_in hnot_br_pre hnot_Qstep hnot_pre hnot_mid hnot_suf
      refine G.steinerBranchTourChainAbsorb_edgeLoad_eq_zero σ_fr W_pre W_mid P_suf K q w_br
        P_br_pre Q_conn D hdst_D P_in hexcl hnot_in hnot_br_pre ?_ hnot_pre hnot_mid hnot_suf
      intro h hh
      rw [hQ_conn_edges h hh]
      exact hnot_Qstep h hh
    have habs :=
      G.rosenthalPotential_steinerBranchTourChainAbsorb_sub_le σ_fr W_pre W_mid P_suf K q w_br
        P_br_pre E_br_suf Q_conn D hdst_D P_in hD_disj hi_not_D hWmid_fr hPsuf_fr hqt_decomp
        hin_sub hsuf_sub hin_disj
    have hconn_total :
        (∑ h ∈ range K,
            harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h)) ≤
          (M : ℝ) * ((256 : ℝ) ^ α / 32) :=
      steinerBall_connector_cost_le_sbc m c_step hc_nn hc_one hjK hval D hD_pos
        (fun h ↦ G.walkEdgeCost (Q_conn h))
        (fun h _ ↦ G.walkEdgeCost_nonneg _)
        (fun h hh ↦ (hQ_conn_cost h hh).le.trans (hQ_cost (j₁ + h) (by omega)))
    have hbr_total :
        (∑ t ∈ range K,
            (((D t).card : ℝ) + harmonicSum (D t).card) * G.walkEdgeCost (P_br_pre t)) ≤
          (M : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) := by
      have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
        Nat.cast_sum (range K) (fun t ↦ (D t).card)
      calc (∑ t ∈ range K,
              (((D t).card : ℝ) + harmonicSum (D t).card) * G.walkEdgeCost (P_br_pre t))
          ≤ ∑ t ∈ range K,
              (2 * ((D t).card : ℝ)) * ((1 / 32 : ℝ) * G.walkEdgeCost W_mid) := by
            refine sum_le_sum fun t ht ↦ ?_
            have ht_lt : t < K := mem_range.mp ht
            have hH_le := harmonicSum_le_natCast_sbc (D t).card
            have hc_le := hbr_pre_cost t ht_lt
            exact mul_le_mul (by linarith) hc_le (G.walkEdgeCost_nonneg _)
              (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ = (M : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) := by
            have h1 :
                (∑ t ∈ range K, (2 * ((D t).card : ℝ)) * ((1 / 32 : ℝ) * G.walkEdgeCost W_mid)) =
                  (∑ t ∈ range K, ((D t).card : ℝ)) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) := by
              rw [sum_mul]
              refine sum_congr rfl fun t _ ↦ by ring
            rw [h1, hM_cast]
    let S_pay : ℝ := ∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)
    have hpc_i_ge : G.walkEdgeCost W_mid + S_pay ≤ G.playerCost σ_fr i := by
      unfold ShapleyNetworkGame.playerCost
      have hunion_sub : W_mid.edges.toFinset ∪ P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) :=
        union_subset hWmid_fr hPsuf_fr
      have hle :=
        sum_le_sum_of_subset_of_nonneg
          (f := fun e ↦ G.cost e / (G.edgeLoad σ_fr e : ℝ))
          hunion_sub
          (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
      rw [sum_union hdisj_mid_suf] at hle
      have hmid_eq :
          (∑ e ∈ W_mid.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) =
            G.walkEdgeCost W_mid := by
        unfold ShapleyNetworkGame.walkEdgeCost
        refine sum_congr rfl fun e he ↦ ?_
        rw [hload1_fr e he, Nat.cast_one, div_one]
      rwa [hmid_eq] at hle
    have hcore_le :
        (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t))) ≤
          (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
      have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
        Nat.cast_sum (range K) (fun t ↦ (D t).card)
      calc (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t)))
          ≤ ∑ t ∈ range K,
              ((D t).card : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
            refine sum_le_sum fun t ht ↦ ?_
            exact mul_le_mul_of_nonneg_left (by linarith [hhom_qt t ht, hpc_i_ge])
              (Nat.cast_nonneg _)
        _ = (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
            rw [← sum_mul, ← hM_cast]
    have hM_amort := arbitrary_k_ge_25_bridge_amortization hM25
    have hmid_pos : 0 < G.walkEdgeCost W_mid :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (256 : ℝ) ^ α) hmid_cls
    have hpre_term :
        harmonicSum M * G.walkEdgeCost W_pre + (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid <
          (M : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) := by
      have h1 : harmonicSum M * G.walkEdgeCost W_pre ≤
          harmonicSum M * (2 * G.walkEdgeCost W_mid) :=
        mul_le_mul_of_nonneg_left hpre_le (harmonicSum_nonneg M)
      have h2 :
          (2 * harmonicSum M + (harmonicSum (M + 1) - 1)) * G.walkEdgeCost W_mid <
            ((M : ℝ) * (21 / 50 : ℝ)) * G.walkEdgeCost W_mid :=
        mul_lt_mul_of_pos_right hM_amort hmid_pos
      linarith
    have hdrop_act :
        G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
          -(3 / 8 : ℝ) * (M : ℝ) * G.walkEdgeCost W_mid := by
      have hMr_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hprod_pos : 0 < (M : ℝ) * G.walkEdgeCost W_mid := mul_pos hMr_pos hmid_pos
      have hpow_mul :
          (M : ℝ) * (256 : ℝ) ^ α ≤ (M : ℝ) * G.walkEdgeCost W_mid :=
        mul_le_mul_of_nonneg_left hmid_cls (le_of_lt hMr_pos)
      have hcomb :
          (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) +
            (M : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) +
            (M : ℝ) * ((256 : ℝ) ^ α / 32) +
            (M : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) =
          -(414 / 800 : ℝ) * ((M : ℝ) * G.walkEdgeCost W_mid) +
            (17 / 256 : ℝ) * ((M : ℝ) * (256 : ℝ) ^ α) := by ring
      have hrhs_eq :
          -(3 / 8 : ℝ) * (M : ℝ) * G.walkEdgeCost W_mid =
            -(3 / 8 : ℝ) * ((M : ℝ) * G.walkEdgeCost W_mid) := by ring
      change G.rosenthalPotential τ_abs - G.rosenthalPotential σ_fr ≤
        (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t))) +
          (∑ t ∈ range K,
            (((D t).card : ℝ) + harmonicSum (D t).card) * G.walkEdgeCost (P_br_pre t)) +
          (∑ h ∈ range K,
            harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h)) +
          harmonicSum M * G.walkEdgeCost W_pre +
          (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid at habs
      linarith
    exact ⟨τ_abs, hτ_abs_supp, hτ_abs_zero, hdrop_act⟩

end InternalSteinerBranchAbsorption

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
