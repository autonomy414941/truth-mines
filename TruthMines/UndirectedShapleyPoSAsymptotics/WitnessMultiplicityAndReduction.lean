/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.SuperEdgeForest
import TruthMines.UndirectedShapleyPoSAsymptotics.TerminalTour
import TruthMines.UndirectedShapleyPoSAsymptotics.EulerTourCharging
import TruthMines.UndirectedShapleyPoSAsymptotics.StaticHarmonicTour

/-!
# Active-Tree Witness Multiplicity (`≤ 512`), Uniform Super-Edge Loads, and Master `PoS` Reduction

This module enriches the degree-`2` super-edge forest decomposition of pure Nash equilibria in
strictly positive-cost undirected multicast games (`SuperEdgeForest.lean`) and connects it to the
optimal terminal-shortcut tour (`TerminalTour.lean`), bounded-load / high-load equilibrium bounds
(`EulerTourCharging.lean`), and crowded static harmonic tour charging (`StaticHarmonicTour.lean`):

1. **Enriched Super-Edge Forest (`traceInternal`, `exists_multicast_posCost_enriched_superEdge_forest`)**:
   Every super-edge `W u` (`u ∈ B`) in a pure Nash equilibrium `σ` of a strictly positive-cost
   multicast game is a non-empty simple path (`(W u).IsPath`), pairwise edge-disjoint across
   `u ∈ B` (`B.card ≤ G.graph.edgeFinset.card`), has **uniform user set and load**
   `G.edgeLoad σ e = (visitors u).card` across every edge `e ∈ (W u).edges`, appears verbatim as
   the prefix of `(σ i).1.dropUntil u` for every visitor `i` of `u`, and admits an active witness
   player `witness u` achieving `d_tree u = G.walkCost ((σ (witness u)).1.takeUntil u _)`.
2. **Active-Tree Witness Multiplicity Bound (`witness_same_class_close_superEdges_card_le_512`)**:
   For **every** player `i : Player` and **every** dyadic class `α : ℕ`, at most `512` super-edges
   `u ∈ B` with `d_tree u ≤ 2 * G.walkCost (W u)` and `256^α ≤ G.walkCost (W u) < 256^(α + 1)` can
   have `i` witness `G.walkCost ((σ i).1.takeUntil u _) ≤ 2 * G.walkCost (W u)`.
3. **Bounded-Load (`≤ 25`), Full-Load (`= n`), and Small-Super-Edge (`< 256²`) Reduction
   (`multicast_posCost_socialCost_le_of_witness_ball_crowding`,
   `multicast_priceOfStability_le_of_posCost_witness_ball_crowding`)**:
   Combines `bounded_load_edges_cost_le_of_nash` (`L = 25`, `≤ 1300 * OPT`), full-load potential
   bounding (`≤ OPT`), rescaled small-super-edge counting (`B.card ≤ |E|`, `≤ OPT`), factor-`9`
   active-tree contraction (`1 + 9 = 10`), doubled optimal terminal-shortcut tour padding
   (`∑_{s ∈ Ref} c_ref s ≤ 5 * OPT`), and `multiscale_crowded_harmonic_tour_charging_bound` with
   crowding `512 * M₀`, reducing an unconditional `O(1)` Price of Stability bound for all
   nonnegative-cost undirected multicast games to the single `M₀`-witness-crowding equilibrium
   existence property on strictly positive-cost multicast games.
-/

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section EnrichedSuperEdgeForest

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- List of source endpoints `z` of directed edges `z → next z` traversed by `traceSuperEdge`. -/
noncomputable def traceInternal
    (G : ShapleyNetworkGame V Player) (B : Finset V) (r : V) (next : V → V) :
    ℕ → V → List V
  | 0, _ => []
  | fuel + 1, x =>
      if G.graph.Adj x (next x) then
        if next x ∈ B ∨ next x = r then
          [x]
        else
          x :: G.traceInternal B r next fuel (next x)
      else
        []

/-- Fuel-stabilization of `traceInternal` once `fuel > #{y : π y < π x}`. -/
lemma traceInternal_fuel_eq
    (G : ShapleyNetworkGame V Player) (B : Finset V) (r : V) (next : V → V)
    (π : V → ℝ)
    (hdec : ∀ x : V, G.graph.Adj x (next x) → π (next x) < π x) :
    ∀ (n : ℕ) (x : V),
      (univ.filter fun y : V ↦ π y < π x).card ≤ n →
      ∀ {f₁ f₂ : ℕ}, n < f₁ → n < f₂ →
        G.traceInternal B r next f₁ x = G.traceInternal B r next f₂ x
  | 0, x, hcard, f₁, f₂, hf₁, hf₂ => by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0) with ⟨k₁, rfl⟩
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0) with ⟨k₂, rfl⟩
      have hnot_adj : ¬ G.graph.Adj x (next x) := by
        intro hadj
        have hlt := hdec x hadj
        have hmem : next x ∈ univ.filter (fun y : V ↦ π y < π x) :=
          mem_filter.mpr ⟨mem_univ _, hlt⟩
        have hpos : 0 < (univ.filter fun y : V ↦ π y < π x).card := card_pos.mpr ⟨_, hmem⟩
        omega
      simp [traceInternal, hnot_adj]
  | n + 1, x, hcard, f₁, f₂, hf₁, hf₂ => by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0) with ⟨k₁, rfl⟩
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0) with ⟨k₂, rfl⟩
      dsimp only [traceInternal]
      by_cases hadj : G.graph.Adj x (next x)
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadj),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hadj)]
        by_cases hstop : next x ∈ B ∨ next x = r
        · simp [hstop]
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hstop h),
              ite_eq_right_iff.mpr fun h ↦ False.elim (hstop h)]
          have hlt := hdec x hadj
          have hssub :
              (univ.filter fun y : V ↦ π y < π (next x)) ⊂
                (univ.filter fun y : V ↦ π y < π x) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun y hy ↦ mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hy).2 hlt⟩, ?_⟩
            intro heq
            have hm : next x ∈ univ.filter (fun y : V ↦ π y < π x) :=
              mem_filter.mpr ⟨mem_univ _, hlt⟩
            rw [← heq, mem_filter] at hm
            exact lt_irrefl _ hm.2
          have hcard_next : (univ.filter fun y : V ↦ π y < π (next x)).card ≤ n := by
            have hc := card_lt_card hssub
            omega
          rw [traceInternal_fuel_eq G B r next π hdec n (next x) hcard_next (f₁ := k₁) (f₂ := k₂) (by omega) (by omega)]
      · simp [hadj]

/-- One-step unfolding of `traceInternal` at fuel `Fintype.card V`. -/
lemma traceInternal_card_unfold
    (G : ShapleyNetworkGame V Player) (B : Finset V) (r : V) (next : V → V)
    (π : V → ℝ)
    (hdec : ∀ x : V, G.graph.Adj x (next x) → π (next x) < π x) (x : V) :
    G.traceInternal B r next (Fintype.card V) x =
      if G.graph.Adj x (next x) then
        if next x ∈ B ∨ next x = r then
          [x]
        else
          x :: G.traceInternal B r next (Fintype.card V) (next x)
      else
        [] := by
  have hsub : (univ.filter fun y : V ↦ π y < π x) ⊂ (univ : Finset V) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨subset_univ _, ?_⟩
    intro heq
    have hm : x ∈ (univ : Finset V) := mem_univ x
    rw [← heq, mem_filter] at hm
    exact lt_irrefl _ hm.2
  have hlt : (univ.filter fun y : V ↦ π y < π x).card < Fintype.card V := by
    simpa using card_lt_card hsub
  have heq :=
    G.traceInternal_fuel_eq B r next π hdec
      (Fintype.card V - 1) x (by omega)
      (f₁ := Fintype.card V) (f₂ := Fintype.card V + 1) (by omega) (by omega)
  exact heq

/-- Every edge of `(traceSuperEdge B r next f x).1.2` equals `s(z, next z)` for some
`z ∈ traceInternal B r next f x` with `G.graph.Adj z (next z)`. -/
lemma mem_edges_traceSuperEdge_iff
    (G : ShapleyNetworkGame V Player) (B : Finset V) (r : V) (next : V → V) :
    ∀ (f : ℕ) (x : V) (e : Sym2 V),
      e ∈ (G.traceSuperEdge B r next f x).1.2.edges ↔
        ∃ z ∈ G.traceInternal B r next f x, G.graph.Adj z (next z) ∧ s(z, next z) = e
  | 0, x, e => by simp [traceSuperEdge, traceInternal]
  | f + 1, x, e => by
      dsimp only [traceSuperEdge, traceInternal]
      by_cases hadj : G.graph.Adj x (next x)
      · rw [dite_eq_left_of_eq_true (eq_true hadj),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hadj)]
        by_cases hstop : next x ∈ B ∨ next x = r
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hstop),
              ite_eq_left_of_eq_true _ _ (eq_true hstop)]
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
          constructor
          · intro he; exact ⟨x, rfl, hadj, he.symm⟩
          · rintro ⟨z, rfl, _, hze⟩; exact hze.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hstop),
              ite_eq_right_of_eq_false _ _ (eq_false hstop)]
          dsimp only
          rw [Walk.edges_cons, List.mem_cons, mem_edges_traceSuperEdge_iff G B r next f (next x) e]
          constructor
          · rintro (he | ⟨z, hz, hadj_z, hze⟩)
            · exact ⟨x, List.mem_cons_self, hadj, he.symm⟩
            · exact ⟨z, List.mem_cons_of_mem x hz, hadj_z, hze⟩
          · rintro ⟨z, hz, hadj_z, hze⟩
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inl hze.symm
            · exact Or.inr ⟨z, hz', hadj_z, hze⟩
      · rw [dite_eq_right_of_eq_false (eq_false hadj),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hadj h)]
        simp
/-- Every `z ∈ traceInternal B r next f x` satisfies `G.graph.Adj z (next z)`, and either `z = x`
or (`z ∉ B ∧ z ≠ r` and there exists `y ∈ traceInternal B r next f x` with `next y = z`). -/
lemma traceInternal_pred_or_eq
    (G : ShapleyNetworkGame V Player) (B : Finset V) (r : V) (next : V → V) :
    ∀ (f : ℕ) (x z : V),
      z ∈ G.traceInternal B r next f x →
        G.graph.Adj z (next z) ∧
        (z = x ∨
          (z ∉ B ∧ z ≠ r ∧
            ∃ y ∈ G.traceInternal B r next f x, G.graph.Adj y (next y) ∧ next y = z))
  | 0, x, z, hz => by simp [traceInternal] at hz
  | f + 1, x, z, hz => by
      dsimp only [traceInternal] at hz
      by_cases hadj : G.graph.Adj x (next x)
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadj)] at hz
        by_cases hstop : next x ∈ B ∨ next x = r
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hstop), List.mem_singleton] at hz
          subst hz
          exact ⟨hadj, Or.inl rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hstop), List.mem_cons] at hz
          have hnotB : next x ∉ B := fun hb ↦ hstop (Or.inl hb)
          have hner : next x ≠ r := fun hr ↦ hstop (Or.inr hr)
          rcases hz with rfl | hz'
          · exact ⟨hadj, Or.inl rfl⟩
          · rcases traceInternal_pred_or_eq G B r next f (next x) z hz' with
              ⟨hadj_z, hzx | ⟨hzB, hzr, y, hy, hadj_y, hny⟩⟩
            · refine ⟨hadj_z, Or.inr ⟨hzx ▸ hnotB, hzx ▸ hner, x, ?_, hadj, hzx.symm⟩⟩
              dsimp only [traceInternal]
              rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadj),
                  ite_eq_right_of_eq_false _ _ (eq_false hstop)]
              exact List.mem_cons_self
            · refine ⟨hadj_z, Or.inr ⟨hzB, hzr, y, ?_, hadj_y, hny⟩⟩
              dsimp only [traceInternal]
              rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadj),
                  ite_eq_right_of_eq_false _ _ (eq_false hstop)]
              exact List.mem_cons_of_mem x hy
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadj h)] at hz
        simp at hz

/-- Every vertex in `(traceSuperEdge B r next f x).1.2.support` is either the start `x`, the
endpoint `(traceSuperEdge B r next f x).1.1`, or an internal vertex `z ∉ B`. -/
lemma mem_support_traceSuperEdge_not_B_or_endpoints
    (G : ShapleyNetworkGame V Player) (B : Finset V) (r : V) (next : V → V) :
    ∀ (f : ℕ) (x v : V),
      v ∈ (G.traceSuperEdge B r next f x).1.2.support →
        v = x ∨ v = (G.traceSuperEdge B r next f x).1.1 ∨ v ∉ B
  | 0, x, v, hv => by
      simp only [traceSuperEdge, Walk.support_nil, List.mem_singleton] at hv
      exact Or.inl hv
  | f + 1, x, v, hv => by
      dsimp only [traceSuperEdge] at hv ⊢
      by_cases hadj : G.graph.Adj x (next x)
      · rw [dite_eq_left_of_eq_true (eq_true hadj)] at hv ⊢
        by_cases hstop : next x ∈ B ∨ next x = r
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hstop)] at hv ⊢
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hstop)] at hv ⊢
          dsimp only at hv ⊢
          rw [Walk.support_cons, List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact Or.inl rfl
          · rcases mem_support_traceSuperEdge_not_B_or_endpoints G B r next f (next x) v hv' with
              h1 | h2 | h3
            · exact Or.inr (Or.inr (h1 ▸ fun hb ↦ hstop (Or.inl hb)))
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
      · rw [dite_eq_right_of_eq_false (eq_false hadj)] at hv ⊢
        simp only [Walk.support_nil, List.mem_singleton] at hv
        exact Or.inl hv

/-- Along any player `i`'s path `(σ i).1` whose suffixes follow `next` at every active step,
`(σ i).1.dropUntil x hx` factors as `(traceSuperEdge B r next f x).1.2` followed by
`(σ i).1.dropUntil (traceSuperEdge B r next f x).1.1`. -/
lemma dropUntil_eq_traceSuperEdge_append
    (G : ShapleyNetworkGame V Player) (B : Finset V) (r : V) (next : V → V)
    (σ : G.Profile) (i : Player)
    (hstep : ∀ {z : V} (hzi : z ∈ (σ i).1.support), G.graph.Adj z (next z) →
      ∃ (hni : next z ∈ (σ i).1.support) (hadj : G.graph.Adj z (next z)),
        (σ i).1.dropUntil z hzi = Walk.cons hadj ((σ i).1.dropUntil (next z) hni)) :
    ∀ (f : ℕ) (x : V) (hxi : x ∈ (σ i).1.support),
      ∃ hpi : (G.traceSuperEdge B r next f x).1.1 ∈ (σ i).1.support,
        (σ i).1.dropUntil x hxi =
          (G.traceSuperEdge B r next f x).1.2.append
            ((σ i).1.dropUntil (G.traceSuperEdge B r next f x).1.1 hpi)
  | 0, x, hxi => ⟨hxi, by simp [traceSuperEdge]⟩
  | f + 1, x, hxi => by
      dsimp only [traceSuperEdge]
      by_cases hadj : G.graph.Adj x (next x)
      · rw [dite_eq_left_of_eq_true (eq_true hadj)]
        obtain ⟨hni, _, hdrop⟩ := hstep hxi hadj
        by_cases hstop : next x ∈ B ∨ next x = r
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hstop)]
          refine ⟨hni, ?_⟩
          dsimp only
          rw [hdrop]
          rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hstop)]
          dsimp only
          obtain ⟨hpi, ih⟩ :=
            dropUntil_eq_traceSuperEdge_append G B r next σ i hstep f (next x) hni
          refine ⟨hpi, ?_⟩
          rw [hdrop, ih]
          rfl
      · rw [dite_eq_right_of_eq_false (eq_false hadj)]
        exact ⟨hxi, by simp⟩

/-- **Enriched Degree-`2` Super-Edge Forest Structure for Strictly Positive-Cost Multicast Games**:
Upgrades `exists_multicast_posCost_pureNash_superEdge_forest` with:
- non-emptiness and simple-path structure `(W u).IsPath` (`walkEdgeCost (W u) = walkCost (W u)`),
- pairwise edge-disjointness of `{ W u | u ∈ B }` (yielding `B.card ≤ G.graph.edgeFinset.card`),
- uniform edge load `∀ e ∈ (W u).edges, G.edgeLoad σ e = (univ.filter (u ∈ (σ ·).1.support)).card`,
- active suffix factorization `(σ i).1.dropUntil u = (W u).append (dropUntil (parent u))` with
  internal vertices of `W u` outside `B`, and
- explicit active witness `witness : V → Player` realizing `d_tree u` on `(σ (witness u)).1`. -/
theorem exists_multicast_posCost_enriched_superEdge_forest
    (G : ShapleyNetworkGame V Player)
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    (r : V) (hmulticast : ∀ i : Player, G.dst i = r)
    {σ : G.Profile} (hnash : G.IsPureNash σ) :
    ∃ (d_tree : V → ℝ) (B : Finset V) (parent : V → V)
      (W : ∀ u : V, G.graph.Walk u (parent u)),
      (∀ u : V, 0 ≤ d_tree u) ∧
      (∀ i : Player, d_tree (G.src i) = 0) ∧
      (∀ u ∈ B, d_tree (parent u) ≤ d_tree u + G.walkCost (W u)) ∧
      (∀ e ∈ G.graph.edgeFinset, 0 < G.edgeLoad σ e → ∃ u ∈ B, e ∈ (W u).edges.toFinset) ∧
      (∀ v ∈ B, (∀ i : Player, G.src i ≠ v) → 2 ≤ (B.filter fun u ↦ parent u = v).card) ∧
      (∀ u ∈ B, (W u).IsPath ∧ ∃ e ∈ G.graph.edgeFinset, e ∈ (W u).edges.toFinset) ∧
      (∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ → Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset) ∧
      (∀ u ∈ B, ∀ e ∈ (W u).edges,
        G.edgeLoad σ e = (univ.filter fun i : Player ↦ u ∈ (σ i).1.support).card) ∧
      (∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
        ∃ hpi : parent u ∈ (σ i).1.support,
          (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi)) ∧
      (∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B) ∧
      (∀ u ∈ B, ∃ (i : Player) (hu : u ∈ (σ i).1.support),
        d_tree u = G.walkCost (((σ i).1).takeUntil u hu)) := by
  let π := G.activeVertexPotential σ
  let next : V → V := fun u ↦
    if h : G.IsActiveVertex σ u ∧ u ≠ r then
      (G.multicast_posCost_unique_next hpos hmulticast hnash h.1 h.2).choose
    else u
  have hnext_spec :
      ∀ {u : V} (h : G.IsActiveVertex σ u ∧ u ≠ r),
        G.graph.Adj u (next u) ∧
        G.IsActiveVertex σ (next u) ∧
        0 < G.edgeLoad σ s(u, next u) ∧
        π (next u) < π u ∧
        ∀ (i : Player) (hui : u ∈ (σ i).1.support),
          ∃ (hvi : next u ∈ (σ i).1.support) (hadj : G.graph.Adj u (next u)),
            (σ i).1.dropUntil u hui = Walk.cons hadj ((σ i).1.dropUntil (next u) hvi) := by
    intro u h
    have hch := (G.multicast_posCost_unique_next hpos hmulticast hnash h.1 h.2).choose_spec.1
    have heq :
        (G.multicast_posCost_unique_next hpos hmulticast hnash h.1 h.2).choose = next u := by
      dsimp only [next]
      rw [dite_eq_left_of_eq_true (eq_true h)]
    change _ ∧ _ ∧ _ ∧ G.activeVertexPotential σ (next u) < G.activeVertexPotential σ u ∧ _
    rwa [heq] at hch
  have hadj_iff : ∀ u : V, G.graph.Adj u (next u) ↔ (G.IsActiveVertex σ u ∧ u ≠ r) := by
    intro u
    constructor
    · intro hadj
      by_contra hnot
      have heq : next u = u := by dsimp only [next]; simp [hnot]
      rw [heq] at hadj
      exact G.graph.ne_of_adj hadj rfl
    · intro h
      exact (hnext_spec h).1
  have hπ_dec : ∀ u : V, G.graph.Adj u (next u) → π (next u) < π u :=
    fun u hadj ↦ (hnext_spec ((hadj_iff u).mp hadj)).2.2.2.1
  let inChildren : V → Finset V := fun v ↦
    univ.filter fun z : V ↦ G.IsActiveVertex σ z ∧ z ≠ r ∧ next z = v
  let B : Finset V :=
    univ.filter fun u : V ↦
      G.IsActiveVertex σ u ∧ u ≠ r ∧
        ((∃ i : Player, G.src i = u) ∨ 2 ≤ (inChildren u).card)
  let visitors : V → Finset Player := fun u ↦
    univ.filter fun i : Player ↦ u ∈ (σ i).1.support
  let d_tree : V → ℝ := fun u ↦
    if h : (visitors u).Nonempty then
      (visitors u).inf' h fun i ↦
        if hui : u ∈ (σ i).1.support then G.walkCost ((σ i).1.takeUntil u hui) else 0
    else 0
  have hd_nn : ∀ u : V, 0 ≤ d_tree u := by
    intro u
    dsimp only [d_tree]
    split_ifs with h
    · rw [le_inf'_iff]
      intro i _
      split_ifs with hui
      · exact G.walkCost_nonneg _
      · exact le_rfl
    · exact le_rfl
  have hd_src : ∀ i : Player, d_tree (G.src i) = 0 := by
    intro i
    apply le_antisymm _ (hd_nn _)
    have hsup : G.src i ∈ (σ i).1.support := Walk.start_mem_support (σ i).1
    have hmem : i ∈ visitors (G.src i) := mem_filter.mpr ⟨mem_univ i, hsup⟩
    have hne : (visitors (G.src i)).Nonempty := ⟨i, hmem⟩
    dsimp only [d_tree]
    simp only [hne, ↓reduceDIte]
    have hle := inf'_le (s := visitors (G.src i))
      (f := fun p ↦
        if hp : G.src i ∈ (σ p).1.support then G.walkCost ((σ p).1.takeUntil (G.src i) hp) else 0)
      hmem
    simp only [hsup, ↓reduceDIte] at hle
    have htake_nil : (σ i).1.takeUntil (G.src i) hsup = Walk.nil := by
      have hnil_gen :
          ∀ {a b : V} (q : G.graph.Walk a b) (ha : a ∈ q.support), q.takeUntil a ha = Walk.nil := by
        intro a b q ha; cases q <;> simp [Walk.takeUntil]
      exact hnil_gen (σ i).1 hsup
    rw [htake_nil, G.walkCost_nil] at hle
    exact hle
  have hd_one_step :
      ∀ u : V, G.graph.Adj u (next u) → d_tree (next u) ≤ d_tree u + G.cost s(u, next u) := by
    intro u hadj_u
    have hact_u := (hadj_iff u).mp hadj_u
    rcases hact_u.1 with ⟨i₀, hui₀⟩
    have hne_vis : (visitors u).Nonempty := ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hui₀⟩⟩
    obtain ⟨i_min, hi_min_mem, hi_min_eq⟩ :=
      exists_mem_eq_inf' hne_vis fun p ↦
        if hp : u ∈ (σ p).1.support then G.walkCost ((σ p).1.takeUntil u hp) else 0
    have hui : u ∈ (σ i_min).1.support := (mem_filter.mp hi_min_mem).2
    have hdu_val : d_tree u = G.walkCost ((σ i_min).1.takeUntil u hui) := by
      dsimp only [d_tree]
      simp only [hne_vis, ↓reduceDIte, hi_min_eq, hui]
    obtain ⟨hvi, hadj', hdrop_i⟩ := (hnext_spec hact_u).2.2.2.2 i_min hui
    have hmem_v : i_min ∈ visitors (next u) := mem_filter.mpr ⟨mem_univ i_min, hvi⟩
    have hne_vis_v : (visitors (next u)).Nonempty := ⟨i_min, hmem_v⟩
    have hdv_le : d_tree (next u) ≤ G.walkCost ((σ i_min).1.takeUntil (next u) hvi) := by
      dsimp only [d_tree]
      simp only [hne_vis_v, ↓reduceDIte]
      have hle := inf'_le (s := visitors (next u))
        (f := fun p ↦
          if hp : next u ∈ (σ p).1.support then
            G.walkCost ((σ p).1.takeUntil (next u) hp)
          else 0) hmem_v
      simp only [hvi, ↓reduceDIte] at hle
      exact hle
    have htot1 :
        G.walkCost (σ i_min).1 =
          G.walkCost ((σ i_min).1.takeUntil u hui) +
            G.walkCost ((σ i_min).1.dropUntil u hui) := by
      conv_lhs => rw [← Walk.take_spec (σ i_min).1 hui]
      exact G.walkCost_append _ _
    have htot2 :
        G.walkCost (σ i_min).1 =
          G.walkCost ((σ i_min).1.takeUntil (next u) hvi) +
            G.walkCost ((σ i_min).1.dropUntil (next u) hvi) := by
      conv_lhs => rw [← Walk.take_spec (σ i_min).1 hvi]
      exact G.walkCost_append _ _
    have hdrop_cost :
        G.walkCost ((σ i_min).1.dropUntil u hui) =
          G.cost s(u, next u) + G.walkCost ((σ i_min).1.dropUntil (next u) hvi) := by
      rw [hdrop_i]
      have hcons_eq :
          Walk.cons hadj' ((σ i_min).1.dropUntil (next u) hvi) =
            (Walk.cons hadj' Walk.nil).append ((σ i_min).1.dropUntil (next u) hvi) := rfl
      rw [hcons_eq, G.walkCost_append]
      have hsingle : G.walkCost (Walk.cons hadj' Walk.nil) = G.cost s(u, next u) := by
        unfold walkCost; simp
      rw [hsingle]
    linarith
  let parent : V → V := fun u ↦ (G.traceSuperEdge B r next (Fintype.card V) u).1.1
  let W : ∀ u : V, G.graph.Walk u (parent u) :=
    fun u ↦ (G.traceSuperEdge B r next (Fintype.card V) u).1.2
  let lastEdge : V → V := fun u ↦ (G.traceSuperEdge B r next (Fintype.card V) u).2
  have hd_step_all : ∀ x : V, d_tree (parent x) ≤ d_tree x + G.walkCost (W x) := by
    have hfuel :
        ∀ (f : ℕ) (x : V),
          d_tree (G.traceSuperEdge B r next f x).1.1 ≤
            d_tree x + G.walkCost (G.traceSuperEdge B r next f x).1.2 := by
      intro f
      induction f with
      | zero => intro x; simp [traceSuperEdge, G.walkCost_nil]
      | succ k ih =>
        intro x
        dsimp only [traceSuperEdge]
        by_cases hadj : G.graph.Adj x (next x)
        · rw [dite_eq_left_of_eq_true (eq_true hadj)]
          have h1 := hd_one_step x hadj
          by_cases hstop : next x ∈ B ∨ next x = r
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hstop)]
            dsimp only
            have hs : G.walkCost (Walk.cons hadj Walk.nil) = G.cost s(x, next x) := by
              unfold walkCost; simp
            rw [hs]; exact h1
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hstop)]
            dsimp only
            have hrec := ih (next x)
            have hc :
                Walk.cons hadj (G.traceSuperEdge B r next k (next x)).1.2 =
                  (Walk.cons hadj Walk.nil).append
                    (G.traceSuperEdge B r next k (next x)).1.2 := rfl
            have hcons :
                G.walkCost (Walk.cons hadj (G.traceSuperEdge B r next k (next x)).1.2) =
                  G.cost s(x, next x) +
                    G.walkCost (G.traceSuperEdge B r next k (next x)).1.2 := by
              rw [hc, G.walkCost_append]
              have hs : G.walkCost (Walk.cons hadj Walk.nil) = G.cost s(x, next x) := by
                unfold walkCost; simp
              rw [hs]
            rw [hcons]; linarith
        · rw [dite_eq_right_of_eq_false (eq_false hadj)]
          dsimp only; rw [G.walkCost_nil, add_zero]
    exact fun x ↦ hfuel (Fintype.card V) x
  -- Witness player on `u ∈ B`
  have hex_witness :
      ∀ u : V, (visitors u).Nonempty →
        ∃ i : Player, ∃ hu : u ∈ (σ i).1.support,
          d_tree u = G.walkCost ((σ i).1.takeUntil u hu) := by
    intro u hne
    obtain ⟨i_min, hi_mem, hi_eq⟩ :=
      exists_mem_eq_inf' hne fun p ↦
        if hp : u ∈ (σ p).1.support then G.walkCost ((σ p).1.takeUntil u hp) else 0
    have hui : u ∈ (σ i_min).1.support := (mem_filter.mp hi_mem).2
    refine ⟨i_min, hui, ?_⟩
    dsimp only [d_tree]
    simp only [hne, ↓reduceDIte, hi_eq, hui]
  -- Every `u ∈ B` is an active vertex, so `(visitors u).Nonempty`!
  have hB_vis_ne : ∀ u ∈ B, (visitors u).Nonempty := by
    intro u huB
    rcases (mem_filter.mp huB).2.1 with ⟨i, hui⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hui⟩⟩
  -- Predecessor helper for any active non-root vertex `z ∉ B`:
  -- Any player `i` visiting `z ∉ B` (`z ≠ r`) entered `z` via an immediate predecessor
  -- `w ∈ inChildren z` with `w ∈ (σ i).1.support` and `π z < π w`!
  have hpred_of_mem_not_B :
      ∀ {z : V} (i : Player), z ∈ (σ i).1.support → z ≠ r → z ∉ B →
        ∃ w ∈ inChildren z, w ∈ (σ i).1.support ∧ π z < π w := by
    intro z i hzi hzr hz_not_B
    have hnot_src : G.src i ≠ z := by
      intro hsrc
      apply hz_not_B
      exact mem_filter.mpr ⟨mem_univ z, ⟨i, hzi⟩, hzr, Or.inl ⟨i, hsrc⟩⟩
    let P := (σ i).1.takeUntil z hzi
    cases hPrev : P.reverse with
    | nil =>
      have hlen0 : P.reverse.length = 0 := by rw [hPrev]; rfl
      rw [Walk.length_reverse] at hlen0
      cases hP : P with
      | nil => exact False.elim (hnot_src rfl)
      | cons _ _ => rw [hP] at hlen0; simp at hlen0
    | @cons _ w _ hadj_zw r_w =>
      have he_rev : s(z, w) ∈ P.reverse.edges := by rw [hPrev]; simp
      have he_P : s(w, z) ∈ P.edges := by
        rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at he_rev
        exact he_rev
      have he_path : s(w, z) ∈ (σ i).1.edges := by
        rw [← Walk.take_spec (σ i).1 hzi, Walk.edges_append]
        exact List.mem_append_left _ he_P
      have hw_P : w ∈ P.support := by
        have hm : w ∈ P.reverse.support := by
          rw [hPrev, Walk.support_cons]
          exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
        rwa [Walk.support_reverse, List.mem_reverse] at hm
      obtain ⟨hwi, hzi', hadj_wz, hdic⟩ := isPath_dropUntil_edge_dichotomy (σ i).2 he_path
      rcases hdic with hfwd | hbwd
      · have hw_act : G.IsActiveVertex σ w := ⟨i, hwi⟩
        have hw_ne_r : w ≠ r := by
          intro hwr
          have hdst_i : w = G.dst i := hwr.trans (hmulticast i).symm
          have hp_dw : ((σ i).1.dropUntil w hwi).IsPath := (σ i).2.dropUntil hwi
          rw [hfwd, Walk.cons_isPath_iff] at hp_dw
          have hend : G.dst i ∈ ((σ i).1.dropUntil z hzi').support := Walk.end_mem_support _
          exact hp_dw.2 (hdst_i.symm ▸ hend)
        obtain ⟨_, hadj_nw, hdrop_nw⟩ := (hnext_spec ⟨hw_act, hw_ne_r⟩).2.2.2.2 i hwi
        have hhead := congrArg (fun p ↦ p.edges.head?) (hdrop_nw.symm.trans hfwd)
        simp only [Walk.edges_cons, List.head?_cons, Option.some.injEq, Sym2.eq_iff] at hhead
        have hnw_eq : next w = z := by
          rcases hhead with ⟨_, h1⟩ | ⟨_, h2⟩
          · exact h1
          · exact False.elim ((G.graph.ne_of_adj hadj_nw) h2.symm)
        have hw_in : w ∈ inChildren z :=
          mem_filter.mpr ⟨mem_univ w, hw_act, hw_ne_r, hnw_eq⟩
        have hπ_lt : π z < π w := by
          rw [← hnw_eq]
          exact (hnext_spec ⟨hw_act, hw_ne_r⟩).2.2.2.1
        exact ⟨w, hw_in, hwi, hπ_lt⟩
      · have hp_eq : hzi = hzi' := Subsingleton.elim _ _
        have hbwd' : (σ i).1.dropUntil z hzi = Walk.cons hadj_wz.symm ((σ i).1.dropUntil w hwi) :=
          hp_eq ▸ hbwd
        have hnodup := (σ i).2.support_nodup
        rw [← Walk.take_spec (σ i).1 hzi, Walk.support_append, hbwd', Walk.support_cons,
          List.tail_cons] at hnodup
        rcases List.nodup_append.mp hnodup with ⟨_, _, hdisj⟩
        exact False.elim (hdisj w hw_P w (Walk.start_mem_support _) rfl)
  -- Uniqueness of `inChildren z` when `z ∉ B` (`z` active, `z ≠ r`): `(inChildren z).card < 2`!
  have hinChild_unique_of_not_B :
      ∀ {z y₁ y₂ : V}, G.IsActiveVertex σ z → z ≠ r → z ∉ B →
        y₁ ∈ inChildren z → y₂ ∈ inChildren z → y₁ = y₂ := by
    intro z y₁ y₂ hz_act hzr hz_not_B hy₁ hy₂
    by_contra hne
    have hlt2 : (inChildren z).card < 2 := by
      by_contra hge2
      push Not at hge2
      exact hz_not_B (mem_filter.mpr ⟨mem_univ z, hz_act, hzr, Or.inr hge2⟩)
    have hsub : ({y₁, y₂} : Finset V) ⊆ inChildren z := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx2
      · exact hy₁
      · rw [mem_singleton.mp hx2]; exact hy₂
    have hcard_pair : ({y₁, y₂} : Finset V).card = 2 := card_pair hne
    have h2le := hcard_pair ▸ card_le_card hsub
    omega
  -- Downward induction on `#{y : π z < π y}` for three simultaneous properties:
  -- (A) `htrace_down`: every active `z ≠ r` is covered by some `u ∈ B` with `parent u = parent z`,
  --     `lastEdge u = lastEdge z`, and `(W z).edges ⊆ (W u).edges`.
  -- (B) `hinternal_unique`: if `u₁, u₂ ∈ B` both have `z ∈ traceInternal B r next (|V|) u_k`,
  --     then `u₁ = u₂`!
  -- (C) `hinternal_visitor`: if `u ∈ B`, `z ∈ traceInternal B r next (|V|) u`, and
  --     `z ∈ (σ i).1.support`, then `u ∈ (σ i).1.support`!
  have htrace_down :
      ∀ {z : V}, G.IsActiveVertex σ z → z ≠ r →
        ∃ u ∈ B,
          parent u = parent z ∧
          lastEdge u = lastEdge z ∧
          ∀ e ∈ (W z).edges, e ∈ (W u).edges := by
    suffices haux :
        ∀ (m : ℕ) {z : V},
          (univ.filter fun y : V ↦ π z < π y).card ≤ m →
          G.IsActiveVertex σ z → z ≠ r →
          ∃ u ∈ B, parent u = parent z ∧ lastEdge u = lastEdge z ∧
            ∀ e ∈ (W z).edges, e ∈ (W u).edges by
      exact fun {z} hz hzr ↦ haux _ le_rfl hz hzr
    intro m
    induction m with
    | zero =>
      intro z hcard hz hzr
      by_cases hzB : z ∈ B
      · exact ⟨z, hzB, rfl, rfl, fun _ h ↦ h⟩
      · rcases hz with ⟨i₀, hzi₀⟩
        obtain ⟨w, _, _, hπ_lt⟩ := hpred_of_mem_not_B i₀ hzi₀ hzr hzB
        have hpos_c : 0 < (univ.filter fun y : V ↦ π z < π y).card :=
          card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hπ_lt⟩⟩
        omega
    | succ k ih =>
      intro z hcard hz hzr
      by_cases hzB : z ∈ B
      · exact ⟨z, hzB, rfl, rfl, fun _ h ↦ h⟩
      · obtain ⟨i₀, hzi₀⟩ := hz
        obtain ⟨w, hw_in, _, hπ_lt⟩ := hpred_of_mem_not_B i₀ hzi₀ hzr hzB
        rcases mem_filter.mp hw_in with ⟨_, hw_act, hwr, hnw_z⟩
        have hssub :
            (univ.filter fun y : V ↦ π w < π y) ⊂ (univ.filter fun y : V ↦ π z < π y) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy ↦ mem_filter.mpr ⟨mem_univ _, lt_trans hπ_lt (mem_filter.mp hy).2⟩, ?_⟩
          intro heq
          have hm : w ∈ univ.filter (fun y : V ↦ π z < π y) :=
            mem_filter.mpr ⟨mem_univ w, hπ_lt⟩
          rw [← heq, mem_filter] at hm
          exact lt_irrefl _ hm.2
        have hcard_w : (univ.filter fun y : V ↦ π w < π y).card ≤ k := by
          have hc := card_lt_card hssub; omega
        have hadj_w : G.graph.Adj w (next w) := (hadj_iff w).mpr ⟨hw_act, hwr⟩
        have hnot_stop : ¬ (next w ∈ B ∨ next w = r) := by
          rw [hnw_z]; rintro (h1 | h2); exact hzB h1; exact hzr h2
        have hunf := G.traceSuperEdge_card_unfold B r next π hπ_dec w
        rw [dite_eq_left_of_eq_true (eq_true hadj_w),
            ite_eq_right_of_eq_false _ _ (eq_false hnot_stop)] at hunf
        have hpar_eq : parent w = parent z := by dsimp only [parent]; rw [hunf]; dsimp only; rw [hnw_z]
        have hlast_eq : lastEdge w = lastEdge z := by
          dsimp only [lastEdge]; rw [hunf]; dsimp only; rw [hnw_z]
        have hedges_sub : ∀ e ∈ (W z).edges, e ∈ (W w).edges := by
          intro e he
          have he' : e ∈ (G.traceSuperEdge B r next (Fintype.card V) (next w)).1.2.edges := by
            dsimp only [W] at he; rwa [hnw_z]
          change e ∈ (G.traceSuperEdge B r next (Fintype.card V) w).1.2.edges
          rw [hunf]; dsimp only; rw [Walk.edges_cons]
          exact List.mem_cons_of_mem _ he'
        obtain ⟨u, huB, hpu, hlu, heu⟩ := ih hcard_w hw_act hwr
        exact ⟨u, huB, hpu.trans hpar_eq, hlu.trans hlast_eq, fun e he ↦ heu e (hedges_sub e he)⟩
  have hinternal_unique_and_vis :
      ∀ {z : V},
        (∀ {u₁ u₂ : V}, u₁ ∈ B → u₂ ∈ B →
          z ∈ G.traceInternal B r next (Fintype.card V) u₁ →
          z ∈ G.traceInternal B r next (Fintype.card V) u₂ → u₁ = u₂) ∧
        (∀ {u : V} (i : Player), u ∈ B →
          z ∈ G.traceInternal B r next (Fintype.card V) u →
          z ∈ (σ i).1.support → u ∈ (σ i).1.support) := by
    suffices haux :
        ∀ (m : ℕ) {z : V},
          (univ.filter fun y : V ↦ π z < π y).card ≤ m →
          (∀ {u₁ u₂ : V}, u₁ ∈ B → u₂ ∈ B →
            z ∈ G.traceInternal B r next (Fintype.card V) u₁ →
            z ∈ G.traceInternal B r next (Fintype.card V) u₂ → u₁ = u₂) ∧
          (∀ {u : V} (i : Player), u ∈ B →
            z ∈ G.traceInternal B r next (Fintype.card V) u →
            z ∈ (σ i).1.support → u ∈ (σ i).1.support) by
      exact fun {z} ↦ haux _ le_rfl
    intro m
    induction m with
    | zero =>
      intro z hcard
      constructor
      · intro u₁ u₂ hu₁B hu₂B hz₁ hz₂
        rcases G.traceInternal_pred_or_eq B r next (Fintype.card V) u₁ z hz₁ with
          ⟨_, h1 | ⟨_, _, y, _, hadj_y, hny⟩⟩
        · rcases G.traceInternal_pred_or_eq B r next (Fintype.card V) u₂ z hz₂ with
            ⟨_, h2 | ⟨hzB, _, _⟩⟩
          · exact h1.symm.trans h2
          · exact False.elim (hzB (h1.symm ▸ hu₁B))
        · have hlt : π z < π y := hny ▸ hπ_dec y hadj_y
          have hpos_c : 0 < (univ.filter fun w : V ↦ π z < π w).card :=
            card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ y, hlt⟩⟩
          omega
      · intro u i huB hz hzi
        rcases G.traceInternal_pred_or_eq B r next (Fintype.card V) u z hz with
          ⟨_, rfl | ⟨_, _, y, _, hadj_y, hny⟩⟩
        · exact hzi
        · have hlt : π z < π y := hny ▸ hπ_dec y hadj_y
          have hpos_c : 0 < (univ.filter fun w : V ↦ π z < π w).card :=
            card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ y, hlt⟩⟩
          omega
    | succ k ih =>
      intro z hcard
      have hcard_above :
          ∀ {y : V}, π z < π y → (univ.filter fun w : V ↦ π y < π w).card ≤ k := by
        intro y hlt
        have hssub :
            (univ.filter fun w : V ↦ π y < π w) ⊂ (univ.filter fun w : V ↦ π z < π w) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw ↦ mem_filter.mpr ⟨mem_univ _, lt_trans hlt (mem_filter.mp hw).2⟩, ?_⟩
          intro heq
          have hm : y ∈ univ.filter (fun w : V ↦ π z < π w) :=
            mem_filter.mpr ⟨mem_univ y, hlt⟩
          rw [← heq, mem_filter] at hm
          exact lt_irrefl _ hm.2
        have hc := card_lt_card hssub; omega
      constructor
      · intro u₁ u₂ hu₁B hu₂B hz₁ hz₂
        rcases G.traceInternal_pred_or_eq B r next (Fintype.card V) u₁ z hz₁ with
          ⟨hadj_z, h1 | ⟨hzB, hzr, y₁, hy₁, hadj_y₁, hny₁⟩⟩
        · rcases G.traceInternal_pred_or_eq B r next (Fintype.card V) u₂ z hz₂ with
            ⟨_, h2 | ⟨hzB, _⟩⟩
          · exact h1.symm.trans h2
          · exact False.elim (hzB (h1.symm ▸ hu₁B))
        · rcases G.traceInternal_pred_or_eq B r next (Fintype.card V) u₂ z hz₂ with
            ⟨_, h2 | ⟨_, _, y₂, hy₂, hadj_y₂, hny₂⟩⟩
          · exact False.elim (hzB (h2.symm ▸ hu₂B))
          · have hz_act := ((hadj_iff z).mp hadj_z).1
            have hy₁_act := (hadj_iff y₁).mp hadj_y₁
            have hy₂_act := (hadj_iff y₂).mp hadj_y₂
            have hy₁_in : y₁ ∈ inChildren z :=
              mem_filter.mpr ⟨mem_univ y₁, hy₁_act.1, hy₁_act.2, hny₁⟩
            have hy₂_in : y₂ ∈ inChildren z :=
              mem_filter.mpr ⟨mem_univ y₂, hy₂_act.1, hy₂_act.2, hny₂⟩
            have hy_eq : y₁ = y₂ := hinChild_unique_of_not_B hz_act hzr hzB hy₁_in hy₂_in
            have hlt : π z < π y₁ := hny₁ ▸ hπ_dec y₁ hadj_y₁
            exact (ih (hcard_above hlt)).1 hu₁B hu₂B hy₁ (hy_eq.symm ▸ hy₂)
      · intro u i huB hz hzi
        rcases G.traceInternal_pred_or_eq B r next (Fintype.card V) u z hz with
          ⟨hadj_z, rfl | ⟨hzB, hzr, y, hy, hadj_y, hny⟩⟩
        · exact hzi
        · obtain ⟨w, hw_in, hwi, _⟩ := hpred_of_mem_not_B i hzi hzr hzB
          have hz_act := ((hadj_iff z).mp hadj_z).1
          have hy_act := (hadj_iff y).mp hadj_y
          have hy_in : y ∈ inChildren z :=
            mem_filter.mpr ⟨mem_univ y, hy_act.1, hy_act.2, hny⟩
          have hwy : w = y := hinChild_unique_of_not_B hz_act hzr hzB hw_in hy_in
          have hlt : π z < π y := hny ▸ hπ_dec y hadj_y
          exact (ih (hcard_above hlt)).2 i huB hy (hwy ▸ hwi)
  -- Helper: `hdrop_eq` for all `u ∈ B`
  have hdrop_eq_B :
      ∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
        ∃ hpi : parent u ∈ (σ i).1.support,
          (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi) := by
    intro u _ i hui
    exact G.dropUntil_eq_traceSuperEdge_append B r next σ i
      (fun hzi hadj_z ↦ (hnext_spec ((hadj_iff _).mp hadj_z)).2.2.2.2 i hzi)
      (Fintype.card V) u hui
  -- Helper: oriented edge equality `s(z₁, next z₁) = s(z₂, next z₂) → z₁ = z₂`
  have horiented_edge_eq :
      ∀ {z₁ z₂ : V}, G.graph.Adj z₁ (next z₁) → G.graph.Adj z₂ (next z₂) →
        s(z₁, next z₁) = s(z₂, next z₂) → z₁ = z₂ := by
    intro z₁ z₂ hadj₁ hadj₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · have hlt₁ : π (next z₁) < π z₁ := hπ_dec z₁ hadj₁
      have hlt₂ : π (next z₂) < π z₂ := hπ_dec z₂ hadj₂
      have he1 : π z₁ = π (next z₂) := congrArg π h1
      have he2 : π (next z₁) = π z₂ := congrArg π h2
      linarith
  -- Assemble all 11 conclusions!
  refine ⟨d_tree, B, parent, W, hd_nn, hd_src, fun u _ ↦ hd_step_all u,
    ?_, ?_, ?_, ?_, ?_, hdrop_eq_B, ?_, ?_⟩
  · -- 4. `hcover`
    intro e _ hload_pos
    obtain ⟨i, hi_flt⟩ := Finset.card_pos.mp hload_pos
    have he_path : e ∈ (σ i).1.edges :=
      (G.mem_pathEdgeFinset (σ i) e).mp (mem_filter.mp hi_flt).2
    obtain ⟨x, y, rfl⟩ : ∃ x y : V, s(x, y) = e := by
      induction e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    obtain ⟨hxi, hyi, hadj_xy, hdic⟩ := isPath_dropUntil_edge_dichotomy (σ i).2 he_path
    have hstep_cover :
        ∀ {a b : V} (ha : a ∈ (σ i).1.support) (hb : b ∈ (σ i).1.support)
          (hadj_ab : G.graph.Adj a b),
          (σ i).1.dropUntil a ha = Walk.cons hadj_ab ((σ i).1.dropUntil b hb) →
          ∃ u ∈ B, s(a, b) ∈ (W u).edges.toFinset := by
      intro a b ha hb hadj_ab hdrop_ab
      have ha_act : G.IsActiveVertex σ a := ⟨i, ha⟩
      have ha_ne_r : a ≠ r := by
        intro har
        have hdst_i : a = G.dst i := har.trans (hmulticast i).symm
        have hp_da : ((σ i).1.dropUntil a ha).IsPath := (σ i).2.dropUntil ha
        rw [hdrop_ab, Walk.cons_isPath_iff] at hp_da
        have hend : G.dst i ∈ ((σ i).1.dropUntil b hb).support := Walk.end_mem_support _
        exact hp_da.2 (hdst_i.symm ▸ hend)
      obtain ⟨_, hadj_na, hdrop_na⟩ := (hnext_spec ⟨ha_act, ha_ne_r⟩).2.2.2.2 i ha
      have hhead := congrArg (fun p ↦ p.edges.head?) (hdrop_na.symm.trans hdrop_ab)
      simp only [Walk.edges_cons, List.head?_cons, Option.some.injEq, Sym2.eq_iff] at hhead
      have hna_eq : next a = b := by
        rcases hhead with ⟨_, h1⟩ | ⟨_, h2⟩
        · exact h1
        · exact False.elim ((G.graph.ne_of_adj hadj_na) h2.symm)
      have hadj_a : G.graph.Adj a (next a) := (hadj_iff a).mpr ⟨ha_act, ha_ne_r⟩
      have hunf_a := G.traceSuperEdge_card_unfold B r next π hπ_dec a
      rw [dite_eq_left_of_eq_true (eq_true hadj_a)] at hunf_a
      have he_in_Wa : s(a, b) ∈ (W a).edges := by
        have hmem_pair :
            s(a, next a) ∈ (G.traceSuperEdge B r next (Fintype.card V) a).1.2.edges := by
          rw [hunf_a]
          by_cases hs : next a ∈ B ∨ next a = r
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]; simp
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]; simp
        rwa [← hna_eq]
      obtain ⟨u, huB, _, _, heu⟩ := htrace_down ha_act ha_ne_r
      exact ⟨u, huB, List.mem_toFinset.mpr (heu _ he_in_Wa)⟩
    rcases hdic with hfwd | hbwd
    · exact hstep_cover hxi hyi hadj_xy hfwd
    · rw [Sym2.eq_swap]; exact hstep_cover hyi hxi hadj_xy.symm hbwd
  · -- 5. `hbranch`
    intro v hvB hnot_src
    rcases mem_filter.mp hvB with ⟨_, _, _, ⟨i, hi⟩ | hbr⟩
    · exact False.elim (hnot_src i hi)
    · have hchild_map :
          ∀ z ∈ inChildren v, ∃ u ∈ B.filter (fun u ↦ parent u = v), lastEdge u = z := by
        intro z hz_in
        rcases mem_filter.mp hz_in with ⟨_, hz_act, hzr, hnz_v⟩
        have hadj_z : G.graph.Adj z (next z) := (hadj_iff z).mpr ⟨hz_act, hzr⟩
        have hstop_z : next z ∈ B ∨ next z = r := Or.inl (hnz_v.symm ▸ hvB)
        have hunf_z := G.traceSuperEdge_card_unfold B r next π hπ_dec z
        rw [dite_eq_left_of_eq_true (eq_true hadj_z),
            ite_eq_left_of_eq_true _ _ (eq_true hstop_z)] at hunf_z
        have hpar_z : parent z = v := by dsimp only [parent]; rw [hunf_z]; exact hnz_v
        have hlast_z : lastEdge z = z := by dsimp only [lastEdge]; rw [hunf_z]
        obtain ⟨u, huB, hpu, hlu, _⟩ := htrace_down hz_act hzr
        exact ⟨u, mem_filter.mpr ⟨huB, hpu.trans hpar_z⟩, hlu.trans hlast_z⟩
      let f : V → V := fun z ↦ if hz : z ∈ inChildren v then (hchild_map z hz).choose else z
      have hf_maps : Set.MapsTo f (↑(inChildren v)) (↑(B.filter fun u ↦ parent u = v)) := by
        intro z hz
        have hz' : z ∈ inChildren v := hz
        dsimp only [f]; simp only [hz', ↓reduceDIte]
        exact (hchild_map z hz').choose_spec.1
      have hf_inj : Set.InjOn f (↑(inChildren v)) := by
        intro z₁ hz₁ z₂ hz₂ hfeq
        have hz₁' : z₁ ∈ inChildren v := hz₁
        have hz₂' : z₂ ∈ inChildren v := hz₂
        have hl₁ : lastEdge (f z₁) = z₁ := by
          dsimp only [f]; simp only [hz₁', ↓reduceDIte]; exact (hchild_map z₁ hz₁').choose_spec.2
        have hl₂ : lastEdge (f z₂) = z₂ := by
          dsimp only [f]; simp only [hz₂', ↓reduceDIte]; exact (hchild_map z₂ hz₂').choose_spec.2
        rw [← hl₁, ← hl₂, hfeq]
      exact le_trans hbr (Finset.card_le_card_of_injOn f hf_maps hf_inj)
  · -- 6. `hW_isPath` & non-emptiness
    intro u huB
    rcases (mem_filter.mp huB).2 with ⟨⟨i, hui⟩, hur, _⟩
    obtain ⟨hpi, hdrop_u⟩ := hdrop_eq_B u huB i hui
    have hpath_drop : ((σ i).1.dropUntil u hui).IsPath := (σ i).2.dropUntil hui
    rw [hdrop_u] at hpath_drop
    have hpath_Wu : (W u).IsPath := hpath_drop.of_append_left
    have hadj_u : G.graph.Adj u (next u) := (hadj_iff u).mpr ⟨⟨i, hui⟩, hur⟩
    have hunf_u := G.traceSuperEdge_card_unfold B r next π hπ_dec u
    rw [dite_eq_left_of_eq_true (eq_true hadj_u)] at hunf_u
    have he_mem : s(u, next u) ∈ (W u).edges := by
      change s(u, next u) ∈ (G.traceSuperEdge B r next (Fintype.card V) u).1.2.edges
      rw [hunf_u]
      by_cases hs : next u ∈ B ∨ next u = r
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]; simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]; simp
    exact ⟨hpath_Wu, s(u, next u), G.graph.mem_edgeFinset.mpr hadj_u, List.mem_toFinset.mpr he_mem⟩
  · -- 7. `hW_disjoint`
    intro u₁ hu₁B u₂ hu₂B hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [List.mem_toFinset, G.mem_edges_traceSuperEdge_iff] at he₁ he₂
    rcases he₁ with ⟨z₁, hz₁, hadj₁, hze₁⟩
    rcases he₂ with ⟨z₂, hz₂, hadj₂, hze₂⟩
    have hz_eq : z₁ = z₂ := horiented_edge_eq hadj₁ hadj₂ (hze₁.trans hze₂.symm)
    exact hne (hinternal_unique_and_vis.1 hu₁B hu₂B hz₁ (hz_eq ▸ hz₂))
  · -- 8. Uniform load `G.edgeLoad σ e = (visitors u).card`
    intro u huB e he_Wu
    unfold edgeLoad
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, G.mem_pathEdgeFinset]
    constructor
    · intro he_path
      rcases (G.mem_edges_traceSuperEdge_iff B r next (Fintype.card V) u e).mp he_Wu with
        ⟨z, hz_int, hadj_z, hze⟩
      rw [← hze] at he_path
      obtain ⟨hzi, hni, hadj_zn, hdic⟩ := isPath_dropUntil_edge_dichotomy (σ i).2 he_path
      -- Either way `hzi : z ∈ (σ i).1.support` holds!
      exact hinternal_unique_and_vis.2 i huB hz_int hzi
    · intro hui
      obtain ⟨_, hdrop_u⟩ := hdrop_eq_B u huB i hui
      rw [← Walk.take_spec (σ i).1 hui, hdrop_u, Walk.edges_append, Walk.edges_append]
      exact List.mem_append_right _ (List.mem_append_left _ he_Wu)
  · -- 10. Internal vertices of `W u` are outside `B`
    intro u _ v hv
    exact G.mem_support_traceSuperEdge_not_B_or_endpoints B r next (Fintype.card V) u v hv
  · -- 11. Witness player
    intro u huB
    exact hex_witness u (hB_vis_ne u huB)
end EnrichedSuperEdgeForest

/-! ## 2. Active-Tree Witness Multiplicity Bound (`≤ 512` per Player per Dyadic Class) -/

section WitnessMultiplicity

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

omit [Fintype V] [Fintype Player] [DecidableEq Player] in
/-- If a simple path `p` factors as `w₁.append w₂` at vertex `v`, then `p.takeUntil v hv = w₁`. -/
lemma takeUntil_eq_left_of_isPath_append
    {H : SimpleGraph V} {a b v : V}
    (w₁ : H.Walk a v) (w₂ : H.Walk v b) :
    ∀ {p : H.Walk a b}, p.IsPath → p = w₁.append w₂ → ∀ (hv : v ∈ p.support),
      p.takeUntil v hv = w₁ := by
  have haux :
      ∀ {a₀ v₀ : V} (w₁₀ : H.Walk a₀ v₀) (w₂₀ : H.Walk v₀ b)
        (hv : v₀ ∈ (w₁₀.append w₂₀).support),
        (w₁₀.append w₂₀).IsPath → (w₁₀.append w₂₀).takeUntil v₀ hv = w₁₀ := by
    intro a₀ v₀ w₁₀
    induction w₁₀ with
    | nil =>
      intro w₂₀ hv _
      cases w₂₀ <;> simp
    | @cons x y z hadj w₁' ih =>
      intro w₂₀ hv hp
      change (Walk.cons hadj (w₁'.append w₂₀)).IsPath at hp
      have hp_tail : (w₁'.append w₂₀).IsPath := hp.of_cons
      have hx_notMem : x ∉ (w₁'.append w₂₀).support := (Walk.cons_isPath_iff hadj _).mp hp |>.2
      have hv_mem : z ∈ (w₁'.append w₂₀).support := by
        rw [Walk.support_append]
        exact List.mem_append_left _ (Walk.end_mem_support w₁')
      have hxz : x ≠ z := fun h ↦ hx_notMem (h ▸ hv_mem)
      change (Walk.cons hadj (w₁'.append w₂₀)).takeUntil z hv = Walk.cons hadj w₁'
      simp only [Walk.takeUntil, hxz, ↓reduceDIte]
      congr 1
      exact ih w₂₀ hv_mem hp_tail
  intro p hp heq hv
  subst heq
  exact haux w₁ w₂ hv hp

/-- For any simple path `w`, `walkEdgeCost w = walkCost w` (since `w.edges.Nodup`). -/
lemma walkEdgeCost_eq_walkCost_of_isPath
    (G : ShapleyNetworkGame V Player) {u v : V} (w : G.graph.Walk u v) (hw : w.IsPath) :
    G.walkEdgeCost w = G.walkCost w := by
  unfold walkEdgeCost walkCost
  rw [List.sum_toFinset _ hw.edges_nodup]

/-- Pairwise edge-disjointness of non-empty super-edge walks `{ W u | u ∈ B }` implies
`B.card ≤ G.graph.edgeFinset.card`. -/
lemma superEdge_base_card_le_edgeFinset_card
    (G : ShapleyNetworkGame V Player) (B : Finset V) (parent : V → V)
    (W : ∀ u : V, G.graph.Walk u (parent u))
    (hne : ∀ u ∈ B, ∃ e ∈ G.graph.edgeFinset, e ∈ (W u).edges.toFinset)
    (hdisj : ∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ → Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset) :
    B.card ≤ G.graph.edgeFinset.card := by
  let f : V → Sym2 V := fun u ↦
    if hu : u ∈ B then (hne u hu).choose else s(u, u)
  have hf_maps : Set.MapsTo f (↑B) (↑G.graph.edgeFinset) := by
    intro u hu
    have hu' : u ∈ B := hu
    dsimp only [f]; simp only [hu', ↓reduceDIte]
    exact (hne u hu').choose_spec.1
  have hf_inj : Set.InjOn f (↑B) := by
    intro u₁ hu₁ u₂ hu₂ hfeq
    by_contra hne_u
    have hu₁' : u₁ ∈ B := hu₁
    have hu₂' : u₂ ∈ B := hu₂
    have he₁ : f u₁ ∈ (W u₁).edges.toFinset := by
      dsimp only [f]; simp only [hu₁', ↓reduceDIte]; exact (hne u₁ hu₁').choose_spec.2
    have he₂ : f u₂ ∈ (W u₂).edges.toFinset := by
      dsimp only [f]; simp only [hu₂', ↓reduceDIte]; exact (hne u₂ hu₂').choose_spec.2
    rw [hfeq] at he₁
    exact Finset.disjoint_left.mp (hdisj u₁ hu₁' u₂ hu₂' hne_u) he₁ he₂
  exact Finset.card_le_card_of_injOn f hf_maps hf_inj

/-- **Active-Tree Witness Multiplicity Theorem (`≤ 512` per Player per Dyadic Class)**:
Along any player's equilibrium simple path `p = σ i`, at most `512` super-edges `u ∈ B` in dyadic
cost class `α` (`256^α ≤ walkCost (W u) < 256^(α + 1)`) can satisfy
`walkCost (p.1.takeUntil u _) ≤ 2 * walkCost (W u)`. -/
theorem witness_same_class_close_superEdges_card_le_512
    (G : ShapleyNetworkGame V Player)
    (B : Finset V) (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hW_path : ∀ u ∈ B, (W u).IsPath)
    (hW_disj : ∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ → Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset)
    (hW_int : ∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B)
    (σ : G.Profile) (i : Player) (α : ℕ)
    (hdrop_eq : ∀ u ∈ B, ∀ (hui : u ∈ (σ i).1.support),
      ∃ hpi : parent u ∈ (σ i).1.support,
        (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi))
    (S_i : Finset V) (hS_sub : S_i ⊆ B)
    (hS_vis : ∀ u ∈ S_i, u ∈ (σ i).1.support)
    (hS_close : ∀ u : V, (hu : u ∈ S_i) →
      G.walkCost (((σ i).1).takeUntil u (hS_vis u hu)) ≤ 2 * G.walkCost (W u))
    (hS_cls : ∀ u ∈ S_i,
      (256 : ℝ) ^ α ≤ G.walkCost (W u) ∧ G.walkCost (W u) < (256 : ℝ) ^ (α + 1)) :
    S_i.card ≤ 512 := by
  by_cases hne : S_i.Nonempty
  · let len : V → ℕ := fun u ↦
      if hu : u ∈ (σ i).1.support then ((σ i).1.takeUntil u hu).length else 0
    obtain ⟨u_last, hul_mem, hul_max⟩ := exists_max_image S_i len hne
    have hul_B : u_last ∈ B := hS_sub hul_mem
    have hul_sup : u_last ∈ (σ i).1.support := hS_vis u_last hul_mem
    let S' := S_i.erase u_last
    -- Every `u ∈ S'` has `(W u).edges.toFinset ⊆ ((σ i).1.takeUntil u_last hul_sup).edges.toFinset`!
    have hsub_take :
        ∀ u ∈ S', (W u).edges.toFinset ⊆ ((σ i).1.takeUntil u_last hul_sup).edges.toFinset := by
      intro u hu_S'
      rcases mem_erase.mp hu_S' with ⟨hu_ne, hu_Si⟩
      have hu_B : u ∈ B := hS_sub hu_Si
      have hu_sup : u ∈ (σ i).1.support := hS_vis u hu_Si
      -- First show `u_last ∉ ((σ i).1.takeUntil u hu_sup).support`!
      have hul_not_pre : u_last ∉ ((σ i).1.takeUntil u hu_sup).support := by
        intro hmem_pre
        have hP_pre := ((σ i).1.takeUntil u hu_sup)
        have hpre_split := Walk.take_spec ((σ i).1.takeUntil u hu_sup) hmem_pre
        have hp_split :
            (σ i).1 =
              (((σ i).1.takeUntil u hu_sup).takeUntil u_last hmem_pre).append
                ((((σ i).1.takeUntil u hu_sup).dropUntil u_last hmem_pre).append
                  ((σ i).1.dropUntil u hu_sup)) := by
          symm
          rw [Walk.append_assoc, hpre_split, Walk.take_spec]
        have htake_eq :=
          takeUntil_eq_left_of_isPath_append
            (((σ i).1.takeUntil u hu_sup).takeUntil u_last hmem_pre)
            ((((σ i).1.takeUntil u hu_sup).dropUntil u_last hmem_pre).append
              ((σ i).1.dropUntil u hu_sup))
            (σ i).2 hp_split hul_sup
        have hlen_sum :
            ((σ i).1.takeUntil u hu_sup).length =
              ((σ i).1.takeUntil u_last hul_sup).length +
                (((σ i).1.takeUntil u hu_sup).dropUntil u_last hmem_pre).length := by
          rw [htake_eq, ← Walk.length_append, hpre_split]
        have hle_max : len u ≤ len u_last := hul_max u hu_Si
        have hlen_u : len u = ((σ i).1.takeUntil u hu_sup).length := by
          dsimp only [len]; simp only [hu_sup, ↓reduceDIte]
        have hlen_ul : len u_last = ((σ i).1.takeUntil u_last hul_sup).length := by
          dsimp only [len]; simp only [hul_sup, ↓reduceDIte]
        have hdrop_zero :
            (((σ i).1.takeUntil u hu_sup).dropUntil u_last hmem_pre).length = 0 := by
          omega
        have heq_u : u_last = u :=
          Walk.eq_of_length_eq_zero hdrop_zero
        exact hu_ne heq_u.symm
      -- Hence `u_last ∈ ((σ i).1.dropUntil u hu_sup).support`!
      have hul_in_drop : u_last ∈ ((σ i).1.dropUntil u hu_sup).support := by
        have hmem_all : u_last ∈ (σ i).1.support := hul_sup
        rw [← Walk.take_spec (σ i).1 hu_sup, Walk.support_append] at hmem_all
        rcases List.mem_append.mp hmem_all with h1 | h2
        · exact False.elim (hul_not_pre h1)
        · exact List.mem_of_mem_tail h2
      obtain ⟨hpu_sup, hdrop_u⟩ := hdrop_eq u hu_B hu_sup
      rw [hdrop_u, Walk.support_append] at hul_in_drop
      have hul_in_post : u_last ∈ ((σ i).1.dropUntil (parent u) hpu_sup).support := by
        rcases List.mem_append.mp hul_in_drop with hWu | hpost
        · rcases hW_int u hu_B u_last hWu with heq1 | heq2 | hnotB
          · exact False.elim (hu_ne heq1.symm)
          · rw [heq2]; exact Walk.start_mem_support _
          · exact False.elim (hnotB hul_B)
        · exact List.mem_of_mem_tail hpost
      -- Factor `(σ i).1` at `u_last` with `(W u)` on the left!
      let Q₂ := (σ i).1.dropUntil (parent u) hpu_sup
      let W_left :=
        (((σ i).1.takeUntil u hu_sup).append (W u)).append (Q₂.takeUntil u_last hul_in_post)
      let W_right := Q₂.dropUntil u_last hul_in_post
      have hp_fac : (σ i).1 = W_left.append W_right := by
        symm
        dsimp only [W_left, W_right]
        rw [← Walk.append_assoc, Walk.take_spec]
        dsimp only [Q₂]
        rw [← Walk.append_assoc, ← hdrop_u, Walk.take_spec]
      have htake_ul :=
        takeUntil_eq_left_of_isPath_append W_left W_right (σ i).2 hp_fac hul_sup
      intro e he_Wu
      rw [htake_ul]
      rw [List.mem_toFinset] at he_Wu ⊢
      dsimp only [W_left]
      rw [Walk.edges_append, Walk.edges_append]
      exact List.mem_append_left _ (List.mem_append_right _ he_Wu)
    -- Sum `walkEdgeCost (W u)` over pairwise-disjoint `u ∈ S'` inside `takeUntil u_last`!
    let E_pre := ((σ i).1.takeUntil u_last hul_sup).edges.toFinset
    have hbi_sub : S'.biUnion (fun u ↦ (W u).edges.toFinset) ⊆ E_pre := by
      intro e he
      rcases mem_biUnion.mp he with ⟨u, huS', heu⟩
      exact hsub_take u huS' heu
    have hpair_disj :
        (↑S' : Set V).PairwiseDisjoint (fun u ↦ (W u).edges.toFinset) := by
      intro u₁ hu₁ u₂ hu₂ hne_u
      exact hW_disj u₁ (hS_sub (mem_of_mem_erase hu₁)) u₂ (hS_sub (mem_of_mem_erase hu₂)) hne_u
    have hsum_le_pre :
        (∑ u ∈ S', G.walkCost (W u)) ≤
          G.walkCost ((σ i).1.takeUntil u_last hul_sup) := by
      have h1 :
          (∑ u ∈ S', G.walkCost (W u)) =
            ∑ u ∈ S', ∑ e ∈ (W u).edges.toFinset, G.cost e := by
        refine sum_congr rfl fun u huS' ↦ ?_
        rw [← G.walkEdgeCost_eq_walkCost_of_isPath (W u)
              (hW_path u (hS_sub (mem_of_mem_erase huS')))]
        rfl
      rw [h1, ← sum_biUnion hpair_disj]
      calc (∑ e ∈ S'.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e)
          ≤ ∑ e ∈ E_pre, G.cost e :=
            sum_le_sum_of_subset_of_nonneg hbi_sub (fun e _ _ ↦ G.cost_nonneg e)
        _ = G.walkEdgeCost ((σ i).1.takeUntil u_last hul_sup) := rfl
        _ ≤ G.walkCost ((σ i).1.takeUntil u_last hul_sup) :=
            G.walkEdgeCost_le_walkCost _
    have hcard_mul :
        (S'.card : ℝ) * (256 : ℝ) ^ α ≤ ∑ u ∈ S', G.walkCost (W u) := by
      calc (S'.card : ℝ) * (256 : ℝ) ^ α
          = ∑ _u ∈ S', (256 : ℝ) ^ α := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ S', G.walkCost (W u) :=
            sum_le_sum fun u huS' ↦ (hS_cls u (mem_of_mem_erase huS')).1
    have hupper :
        G.walkCost ((σ i).1.takeUntil u_last hul_sup) < 512 * (256 : ℝ) ^ α := by
      have hcl := hS_close u_last hul_mem
      have hlt := (hS_cls u_last hul_mem).2
      have hpow_succ : (256 : ℝ) ^ (α + 1) = 256 * (256 : ℝ) ^ α := by rw [pow_succ']
      linarith
    have hpow_pos : (0 : ℝ) < (256 : ℝ) ^ α := by positivity
    have hS'_lt : (S'.card : ℝ) < 512 := by
      have hmul_lt : (S'.card : ℝ) * (256 : ℝ) ^ α < 512 * (256 : ℝ) ^ α :=
        lt_of_le_of_lt (hcard_mul.trans hsum_le_pre) hupper
      exact (mul_lt_mul_iff_left₀ hpow_pos).mp hmul_lt
    have hS'_nat : S'.card < 512 := by exact_mod_cast hS'_lt
    have hcard_eq : S'.card = S_i.card - 1 := card_erase_of_mem hul_mem
    omega
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    omega

end WitnessMultiplicity

/-! ## 3. Base-`256` Dyadic Class, Unconditional Multicast Load Bounds, and Master Reduction -/

section MasterReduction

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- Base-`256` integer logarithm class `Nat.log 256 ⌊x⌋₊` for real edge/super-edge weights. -/
noncomputable def dyadicClass256 (x : ℝ) : ℕ :=
  Nat.log 256 ⌊x⌋₊

/-- For every `x ≥ 1`, `256 ^ (dyadicClass256 x) ≤ x < 256 ^ (dyadicClass256 x + 1)`. -/
lemma dyadicClass256_spec {x : ℝ} (hx : 1 ≤ x) :
    (256 : ℝ) ^ (dyadicClass256 x) ≤ x ∧ x < (256 : ℝ) ^ (dyadicClass256 x + 1) := by
  have hx_nn : 0 ≤ x := by linarith
  have hfl_pos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hfl_ne : ⌊x⌋₊ ≠ 0 := Nat.pos_iff_ne_zero.mp hfl_pos
  have hlow_nat : 256 ^ (Nat.log 256 ⌊x⌋₊) ≤ ⌊x⌋₊ := Nat.pow_log_le_self 256 hfl_ne
  have hhigh_nat : ⌊x⌋₊ < 256 ^ (Nat.log 256 ⌊x⌋₊ + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 256) ⌊x⌋₊
  have hlow_cast : ((256 ^ (Nat.log 256 ⌊x⌋₊) : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast hlow_nat
  have hhigh_cast : (⌊x⌋₊ : ℝ) + 1 ≤ ((256 ^ (Nat.log 256 ⌊x⌋₊ + 1) : ℕ) : ℝ) := by
    have hsucc : ⌊x⌋₊ + 1 ≤ 256 ^ (Nat.log 256 ⌊x⌋₊ + 1) := Nat.succ_le_of_lt hhigh_nat
    exact_mod_cast hsucc
  rw [Nat.cast_pow] at hlow_cast hhigh_cast
  dsimp only [dyadicClass256]
  refine ⟨?_, ?_⟩
  · exact le_trans (by simpa using hlow_cast) (Nat.floor_le hx_nn)
  · exact lt_of_lt_of_le (Nat.lt_floor_add_one x) (by simpa using hhigh_cast)

/-- Whenever `(256 : ℝ) ^ 2 ≤ x`, `2 ≤ dyadicClass256 x`. -/
lemma two_le_dyadicClass256 {x : ℝ} (hx : (256 : ℝ) ^ 2 ≤ x) :
    2 ≤ dyadicClass256 x := by
  have h1 : 1 ≤ x := by linarith [show (1 : ℝ) ≤ (256 : ℝ) ^ 2 by norm_num]
  have hlt := (dyadicClass256_spec h1).2
  by_contra hnot
  push Not at hnot
  have hle_exp : dyadicClass256 x + 1 ≤ 2 := by omega
  have hpow_le : (256 : ℝ) ^ (dyadicClass256 x + 1) ≤ (256 : ℝ) ^ 2 :=
    pow_le_pow_right₀ (by norm_num) hle_exp
  linarith

/-- **Unconditional Multicast Bounded-Load Equilibrium Theorem**:
In *every* pure Nash equilibrium `σ` of *every* undirected multicast game `G` (`∀ i, G.dst i = r`),
the total social cost of all active edges with load at most `L` is bounded by
`2 * L * (L + 1) * G.optSocialCost` (in particular, `≤ 1300 * G.optSocialCost` at `L = 25`). -/
theorem multicast_bounded_load_cost_le
    (G : ShapleyNetworkGame V Player) (r : V)
    (hmulticast : ∀ i : Player, G.dst i = r)
    {σ : G.Profile} (hnash : G.IsPureNash σ) (L : ℕ) :
    (∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ L),
        G.cost e) ≤
      (2 * (L : ℝ) * ((L : ℝ) + 1)) * G.optSocialCost := by
  by_cases hcard : 0 < Fintype.card Player
  · -- Pick an optimal profile `σ_opt` attaining `optSocialCost`!
    have hopt_exists : ∃ σ_opt : G.Profile, G.socialCost σ_opt = G.optSocialCost := by
      let i₀ : Player := (Fintype.card_pos_iff.mp hcard).some
      have hne_prof : (univ : Finset G.Profile).Nonempty := by
        have hreach_all : ∀ i : Player, Nonempty (G.graph.Path (G.src i) (G.dst i)) := fun i ↦ by
          obtain ⟨w⟩ := G.reachable i
          exact ⟨w.toPath⟩
        exact ⟨fun i ↦ (hreach_all i).some, mem_univ _⟩
      obtain ⟨σ_min, _, hmin⟩ := exists_min_image univ G.socialCost hne_prof
      refine ⟨σ_min, le_antisymm ?_ (G.optSocialCost_le σ_min)⟩
      unfold optSocialCost
      have hne_set : (Set.range G.socialCost).Nonempty := ⟨G.socialCost σ_min, σ_min, rfl⟩
      apply le_csInf hne_set
      rintro _ ⟨τ, rfl⟩
      exact hmin τ (mem_univ τ)
    obtain ⟨σ_opt, hopt⟩ := hopt_exists
    obtain ⟨a, Q_left, Q, Q_right, _, hsurj, _, _, _, htour_le⟩ :=
      G.exists_multicast_terminal_shortcut_tour σ_opt r hopt hmulticast hcard
    let n := Fintype.card Player
    let k := n - 1
    -- Clamp `a` beyond `k = n - 1` so `Qsrc` is defined for all `j : ℕ`
    let a_clamped : ℕ → Player := fun j ↦ a (min j k)
    let Qsrc : ∀ j : ℕ, G.graph.Walk (G.src (a_clamped j)) (G.src (a_clamped (j + 1))) :=
      fun j ↦
        if hj : j < k then
          have h1 : min j k = j := Nat.min_eq_left (Nat.le_of_lt hj)
          have h2 : min (j + 1) k = j + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hj)
          (G.castDstWalk (congrArg (fun x ↦ G.src (a x)) h2.symm)
            ((G.castDstWalk (congrArg (fun x ↦ G.src (a x)) h1.symm) (Q j).reverse).reverse))
        else
          have h1 : min j k = k := Nat.min_eq_right (Nat.le_of_not_lt hj)
          have h2 : min (j + 1) k = k := Nat.min_eq_right (by omega)
          G.castDstWalk (congrArg (fun x ↦ G.src (a x)) (h1.trans h2.symm)) Walk.nil
    let Qdst : ∀ j : ℕ, G.graph.Walk (G.dst (a_clamped (j + 1))) (G.dst (a_clamped j)) :=
      fun j ↦
        G.castDstWalk ((hmulticast (a_clamped (j + 1))).trans (hmulticast (a_clamped j)).symm)
          Walk.nil
    have hsurj_clamped : ∀ p : Player, ∃ j < k + 1, a_clamped j = p := by
      intro p
      obtain ⟨j, hj, hjp⟩ := hsurj p
      refine ⟨j, by omega, ?_⟩
      dsimp only [a_clamped]
      rw [Nat.min_eq_left (by omega)]
      exact hjp
    have hak_eq : a_clamped k = a (n - 1) := by
      dsimp only [a_clamped, k]
      rw [Nat.min_self]
    let P_last : G.graph.Walk (G.src (a_clamped k)) (G.dst (a_clamped k)) :=
      G.castDstWalk (hmulticast (a_clamped k)).symm
        ((G.castDstWalk (congrArg G.src hak_eq.symm) Q_right.reverse).reverse)
    have hbase :=
      G.bounded_load_edges_cost_le_of_nash hnash a_clamped Qsrc Qdst k hsurj_clamped P_last L
    have hPlast_le : G.walkEdgeCost P_last ≤ G.walkCost Q_right := by
      have hedg : P_last.edges = Q_right.edges := by
        dsimp only [P_last]
        rw [G.castDstWalk_edges, Walk.edges_reverse, G.castDstWalk_edges, Walk.edges_reverse,
          List.reverse_reverse]
      have heq_ec : G.walkEdgeCost P_last = G.walkEdgeCost Q_right := by
        unfold walkEdgeCost; rw [hedg]
      rw [heq_ec]
      exact G.walkEdgeCost_le_walkCost Q_right
    have hQdst_zero : ∀ j : ℕ, G.walkEdgeCost (Qdst j) = 0 := by
      intro j
      have hedg : (Qdst j).edges = [] := by
        dsimp only [Qdst]; rw [G.castDstWalk_edges]; rfl
      unfold walkEdgeCost; simp [hedg]
    have hQsrc_le : ∀ j ∈ range k, G.walkEdgeCost (Qsrc j) ≤ G.walkCost (Q j) := by
      intro j hj
      have hjk : j < k := mem_range.mp hj
      have hedg : (Qsrc j).edges = (Q j).edges := by
        dsimp only [Qsrc]
        rw [dite_eq_left_of_eq_true (eq_true hjk), G.castDstWalk_edges, Walk.edges_reverse,
          G.castDstWalk_edges, Walk.edges_reverse, List.reverse_reverse]
      have heq_ec : G.walkEdgeCost (Qsrc j) = G.walkEdgeCost (Q j) := by
        unfold walkEdgeCost; rw [hedg]
      rw [heq_ec]
      exact G.walkEdgeCost_le_walkCost (Q j)
    have hsum_le :
        G.walkEdgeCost P_last +
            (∑ j ∈ range k, (G.walkEdgeCost (Qsrc j) + G.walkEdgeCost (Qdst j))) ≤
          2 * G.optSocialCost := by
      have hs1 :
          (∑ j ∈ range k, (G.walkEdgeCost (Qsrc j) + G.walkEdgeCost (Qdst j))) ≤
            ∑ j ∈ range (n - 1), G.walkCost (Q j) := by
        change (∑ j ∈ range (n - 1), _) ≤ _
        refine sum_le_sum fun j hj ↦ ?_
        rw [hQdst_zero j, add_zero]
        exact hQsrc_le j hj
      have hQl_nn : 0 ≤ G.walkCost Q_left := G.walkCost_nonneg Q_left
      linarith
    calc (∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ L),
            G.cost e)
        ≤ ((L : ℝ) * ((L : ℝ) + 1)) *
            (G.walkEdgeCost P_last +
              ∑ j ∈ range k, (G.walkEdgeCost (Qsrc j) + G.walkEdgeCost (Qdst j))) := hbase
      _ ≤ ((L : ℝ) * ((L : ℝ) + 1)) * (2 * G.optSocialCost) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 * (L : ℝ) * ((L : ℝ) + 1)) * G.optSocialCost := by ring
  · -- `Fintype.card Player = 0`: every `edgeLoad σ e = 0`!
    have hzero_card : Fintype.card Player = 0 := by omega
    have hemp :
        G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ L) = ∅ := by
      rw [filter_eq_empty_iff]
      intro e _ ⟨hpos_load, _⟩
      have hle_c : G.edgeLoad σ e ≤ Fintype.card Player := card_le_univ _
      omega
    rw [hemp, sum_empty]
    have hopt_nn : 0 ≤ G.optSocialCost := by
      unfold optSocialCost
      by_cases hne_r : (Set.range G.socialCost).Nonempty
      · apply le_csInf hne_r
        rintro _ ⟨τ, rfl⟩
        unfold socialCost
        exact sum_nonneg fun e _ ↦ G.cost_nonneg e
      · rw [Set.not_nonempty_iff_eq_empty.mp hne_r, Real.sInf_empty]
    exact mul_nonneg (by positivity) hopt_nn
/-- **Full-Load (`edgeLoad = Fintype.card Player`) Equilibrium Edge Bound**:
Whenever `0 < Fintype.card Player`, `G.socialCost σ_opt = G.optSocialCost`, and
`G.rosenthalPotential σ ≤ G.rosenthalPotential σ_opt`, the total cost of all edges used by *all*
players in `σ` is at most `G.optSocialCost`. -/
lemma multicast_full_load_cost_le
    (G : ShapleyNetworkGame V Player)
    {σ_opt σ : G.Profile}
    (hcard : 0 < Fintype.card Player)
    (hopt : G.socialCost σ_opt = G.optSocialCost)
    (hpot : G.rosenthalPotential σ ≤ G.rosenthalPotential σ_opt) :
    (∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ G.edgeLoad σ e = Fintype.card Player),
        G.cost e) ≤
      G.optSocialCost := by
  set n := Fintype.card Player
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hcard
  have hsub :
      G.graph.edgeFinset.filter (fun e ↦ G.edgeLoad σ e = n) ⊆
        G.graph.edgeFinset.filter (fun e ↦ n - 1 < G.edgeLoad σ e) := by
    intro e he
    rcases mem_filter.mp he with ⟨hedge, hload⟩
    exact mem_filter.mpr ⟨hedge, by omega⟩
  have hhigh := G.high_load_edges_cost_le_potential_div_harmonicSum σ (n - 1)
  rw [h1] at hhigh
  have hHn_pos : 0 < harmonicSum n :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (harmonicSum_pos_of_pos hcard)
  have hpot_opt : G.rosenthalPotential σ_opt ≤ harmonicSum n * G.optSocialCost := by
    rw [← hopt]
    exact G.rosenthalPotential_le_harmonicSum_mul_socialCost σ_opt
  have hdiv_le : G.rosenthalPotential σ / harmonicSum n ≤ G.optSocialCost := by
    rw [div_le_iff₀ hHn_pos]
    linarith [mul_comm (harmonicSum n) G.optSocialCost]
  exact (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ G.cost_nonneg e).trans
    (hhigh.trans hdiv_le)

/-- **Master Social-Cost Bound for Normalized Strictly Positive-Cost Multicast Equilibria**:
Let `G` be a strictly positive-cost multicast game (`∀ e ∈ edgeSet, 0 < cost e`, `∀ i, dst i = r`)
normalized so that `(|E| : ℝ) * 256² ≤ G.optSocialCost`, and let `(m, Ref, c_ref)` be any reference
connector tour with `∀ s ∈ Ref, 1 ≤ c_ref s` and `∑ s ∈ Ref, c_ref s ≤ 4 * G.optSocialCost`.
If `σ` is a pure Nash equilibrium with `Φ(σ) ≤ Φ(σ_opt)` (`socialCost σ_opt = optSocialCost`) such
that the high-load (`26 ≤ load < n`), large (`256² ≤ walkCost`), active-tree-close
(`d_tree w ≤ 2 * walkCost (W w)`) super-edges `E_high` admit tour anchor positions `pos : Player → ℕ`
(`pos i ≤ m`) and active-tree witnesses `wit : V → Player` with no wrap-around (`rightHarmonicEnd < m`)
and **distinct-witness-player crowding `≤ M₀`** per static harmonic ball, then:
`G.socialCost σ ≤ (13020 + 20480 * (M₀ : ℝ) * multiScaleChargingConst) * G.optSocialCost`. -/
theorem multicast_posCost_socialCost_le_of_witness_ball_crowding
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
    (M₀ : ℕ)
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
        let C := B.filter fun v ↦ G.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
        let visitors : V → Finset Player := fun u ↦ univ.filter fun i ↦ u ∈ (σ i).1.support
        let E_high := (B \ C).filter fun w ↦
          (256 : ℝ) ^ 2 ≤ G.walkCost (W w) ∧
            26 ≤ (visitors w).card ∧ (visitors w).card < Fintype.card Player
        let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_ref s)
        let α : V → ℕ := fun w ↦ dyadicClass256 (G.walkCost (W w))
        ∃ wit : V → Player,
          (∀ w ∈ E_high, ∃ hw : w ∈ (σ (wit w)).1.support,
            G.walkCost (((σ (wit w)).1).takeUntil w hw) ≤ 2 * G.walkCost (W w)) ∧
          (∀ w ∈ E_high, rightHarmonicEnd m Ref cls (α w) (pos (wit w)) < m) ∧
          (∀ w₀ ∈ E_high,
            ((E_high.filter fun w ↦
              α w = α w₀ ∧
              pos (wit w₀) ≤ pos (wit w) ∧
              pos (wit w) ≤ rightHarmonicEnd m Ref cls (α w₀) (pos (wit w₀))).image wit).card ≤
                M₀)) :
    G.socialCost σ ≤
      (13020 + 20480 * (M₀ : ℝ) * multiScaleChargingConst) * G.optSocialCost := by
  obtain ⟨d_tree, B, parent, W, hd_nn, hd_src, hd_step, hcover, hbranch,
      hW_path_ne, hW_disj, hW_load, hdrop_eq, hW_int, hwit_ex⟩ :=
    G.exists_multicast_posCost_enriched_superEdge_forest hpos r hmulticast hnash
  have hW_path : ∀ u ∈ B, (W u).IsPath := fun u hu ↦ (hW_path_ne u hu).1
  have hW_ne : ∀ u ∈ B, ∃ e ∈ G.graph.edgeFinset, e ∈ (W u).edges.toFinset :=
    fun u hu ↦ (hW_path_ne u hu).2
  set C := B.filter fun v ↦ G.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
  set visitors : V → Finset Player := fun u ↦ univ.filter fun i ↦ u ∈ (σ i).1.support
  set n := Fintype.card Player
  set E_high := (B \ C).filter fun w ↦
    (256 : ℝ) ^ 2 ≤ G.walkCost (W w) ∧ 26 ≤ (visitors w).card ∧ (visitors w).card < n
  set cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_ref s)
  set α : V → ℕ := fun w ↦ dyadicClass256 (G.walkCost (W w))
  obtain ⟨wit, hwit_close, hno_wrap, hwit_crowd⟩ :=
    hball_witness d_tree B parent W hW_path hW_disj hdrop_eq hW_int hwit_ex
  -- 1. Amplify witness crowding `≤ M₀` to super-edge crowding `≤ 512 * M₀`!
  have hsuper_crowd :
      ∀ w₀ ∈ E_high,
        (E_high.filter fun w ↦
          α w = α w₀ ∧
          pos (wit w₀) ≤ pos (wit w) ∧
          pos (wit w) ≤ rightHarmonicEnd m Ref cls (α w₀) (pos (wit w₀))).card ≤ 512 * M₀ := by
    intro w₀ hw₀
    let Ball := E_high.filter fun w ↦
      α w = α w₀ ∧
      pos (wit w₀) ≤ pos (wit w) ∧
      pos (wit w) ≤ rightHarmonicEnd m Ref cls (α w₀) (pos (wit w₀))
    have hfiber_le :
        ∀ p ∈ Ball.image wit, (Ball.filter fun w ↦ wit w = p).card ≤ 512 := by
      intro p _
      let Sp := Ball.filter fun w ↦ wit w = p
      have hSp_sub_E : Sp ⊆ E_high := fun w hw ↦ mem_of_mem_filter _ (mem_of_mem_filter _ hw)
      have hSp_sub_B : Sp ⊆ B :=
        fun w hw ↦ (mem_sdiff.mp (mem_of_mem_filter _ (hSp_sub_E hw))).1
      have hSp_vis : ∀ w ∈ Sp, w ∈ (σ p).1.support := by
        intro w hw
        have heq_p : wit w = p := (mem_filter.mp hw).2
        obtain ⟨hw_sup, _⟩ := hwit_close w (hSp_sub_E hw)
        exact heq_p ▸ hw_sup
      have hSp_close :
          ∀ (w : V) (hw : w ∈ Sp),
            G.walkCost (((σ p).1).takeUntil w (hSp_vis w hw)) ≤ 2 * G.walkCost (W w) := by
        intro w hw
        have heq_p : wit w = p := (mem_filter.mp hw).2
        subst heq_p
        obtain ⟨hw_sup, hcl⟩ := hwit_close w (hSp_sub_E hw)
        have hprf : hSp_vis w hw = hw_sup := Subsingleton.elim _ _
        rwa [hprf]
      have hSp_cls :
          ∀ w ∈ Sp,
            (256 : ℝ) ^ (α w₀) ≤ G.walkCost (W w) ∧
              G.walkCost (W w) < (256 : ℝ) ^ (α w₀ + 1) := by
        intro w hw
        have hα_eq : α w = α w₀ := (mem_filter.mp (mem_of_mem_filter _ hw)).2.1
        have hw_ge : (256 : ℝ) ^ 2 ≤ G.walkCost (W w) := (mem_filter.mp (hSp_sub_E hw)).2.1
        have hw1 : 1 ≤ G.walkCost (W w) :=
          le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) hw_ge
        have hsp := dyadicClass256_spec hw1
        change (256 : ℝ) ^ (α w) ≤ _ ∧ _ < (256 : ℝ) ^ (α w + 1) at hsp
        rwa [hα_eq] at hsp
      exact G.witness_same_class_close_superEdges_card_le_512 B parent W hW_path hW_disj hW_int
        σ p (α w₀) (fun u huB hui ↦ hdrop_eq u huB p hui) Sp hSp_sub_B hSp_vis hSp_close hSp_cls
    have hcard_mul := Finset.card_le_mul_card_image Ball 512 hfiber_le
    have himg_le := hwit_crowd w₀ hw₀
    calc Ball.card
        ≤ 512 * (Ball.image wit).card := hcard_mul
      _ ≤ 512 * M₀ := Nat.mul_le_mul_left 512 himg_le
  -- 2. Apply `multiscale_crowded_harmonic_tour_charging_bound` on `E_high`!
  have href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s :=
    fun s hs ↦ (dyadicClass256_spec (href_ge_one s hs)).1
  have hE_high_le :
      (∑ w ∈ E_high, G.walkCost (W w)) ≤
        ((512 * M₀ : ℕ) : ℝ) * multiScaleChargingConst * (4 * G.optSocialCost) := by
    have h1 :=
      multiscale_crowded_harmonic_tour_charging_bound m Ref c_ref cls href_cls E_high
        (fun w ↦ G.walkCost (W w)) (fun w _ ↦ G.walkCost_nonneg (W w))
        α (fun w ↦ pos (wit w)) (512 * M₀)
        (fun w _ ↦ hpos_le (wit w))
        (fun w hw ↦ two_le_dyadicClass256 (mem_filter.mp hw).2.1)
        (fun w hw ↦ le_of_lt (dyadicClass256_spec
          (le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) (mem_filter.mp hw).2.1)).2)
        hno_wrap hsuper_crowd
    have hC_nn : 0 ≤ ((512 * M₀ : ℕ) : ℝ) * multiScaleChargingConst :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt multiScaleChargingConst_pos)
    exact h1.trans (mul_le_mul_of_nonneg_left htour_le hC_nn)
  -- 3. Bound the remaining 3 buckets of `B \ C`:
  -- Bucket 1 (`E_small_B`): `walkCost (W w) < 256^2`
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
  -- Helper for disjoint path sums over subsets `S_sub ⊆ B` into filtered edge subsets!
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
  -- Helper: every edge of `W w` belongs to `G.graph.edgeFinset`!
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
  -- Bucket 2 (`E_low_B`): `(visitors w).card ≤ 25`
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
            rcases (hW_ne w hwB) with ⟨_, _, _⟩
            -- `w ∈ B` has `(visitors w).Nonempty`!
            obtain ⟨i₀, hu₀, _⟩ := hwit_ex w hwB
            exact card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hu₀⟩⟩
          exact mem_filter.mpr
            ⟨hW_mem_edgeFinset w e he, hload_eq ▸ hvis_pos, hload_eq ▸ (mem_filter.mp hw).2⟩)
    have h25 := G.multicast_bounded_load_cost_le r hmulticast hnash 25
    push_cast at h25
    norm_num at h25
    exact hle_filt.trans h25
  -- Bucket 3 (`E_full_B`): `(visitors w).card = n`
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
  -- Cover `B \ C ⊆ ((E_small_B ∪ E_low_B) ∪ E_full_B) ∪ E_high`!
  have hBC_sub : B \ C ⊆ ((E_small_B ∪ E_low_B) ∪ E_full_B) ∪ E_high := by
    intro w hw
    by_cases hsm : G.walkCost (W w) < (256 : ℝ) ^ 2
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, hsm⟩)))
    · push Not at hsm
      by_cases hlow : (visitors w).card ≤ 25
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hlow⟩)))
      · have h26 : 26 ≤ (visitors w).card := by omega
        have hle_n : (visitors w).card ≤ n := card_le_univ _
        by_cases hfull : (visitors w).card = n
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hfull⟩))
        · have hlt_n : (visitors w).card < n := lt_of_le_of_ne hle_n hfull
          exact mem_union_right _ (mem_filter.mpr ⟨hw, hsm, h26, hlt_n⟩)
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
        (1302 + 2048 * (M₀ : ℝ) * multiScaleChargingConst) * G.optSocialCost := by
    have h1 := sum_le_sum_of_subset_of_nonneg hBC_sub (fun w _ _ ↦ G.walkCost_nonneg (W w))
    have h2 := hsum_union ((E_small_B ∪ E_low_B) ∪ E_full_B) E_high
    have h3 := hsum_union (E_small_B ∪ E_low_B) E_full_B
    have h4 := hsum_union E_small_B E_low_B
    push_cast at hE_high_le
    linarith
  -- Apply factor-`9` active-tree contraction (`1 + 9 = 10`) on `C ⊆ B`!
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
  -- Every active edge of `σ` is covered by `B` (`hcover`)!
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
  linarith
/-- **End-to-End General Multicast `priceOfStability` Reduction to Witness-Ball Crowding**:
Reduces an unconditional constant upper bound
`G.priceOfStability ≤ 13020 + 20480 * (M₀ : ℝ) * multiScaleChargingConst` for **every**
nonnegative-cost undirected multicast game `G` (`∀ i, G.dst i = r`) to the existence, on normalized
strictly positive-cost multicast games (`∀ e ∈ edgeFinset, 1 ≤ cost e`,
`(|E| : ℝ) * 256² ≤ optSocialCost`, `0 < Fintype.card Player`), of a potential-nonincreasing pure
Nash equilibrium `σ` (`Φ(σ) ≤ Φ(σ_opt)`) whose high-load (`26 ≤ load < n`), large (`≥ 256²`),
active-tree-close super-edges have witness-player crowding `≤ M₀` along the doubled optimal
terminal-shortcut tour (`m = 2 * n`). -/
theorem multicast_priceOfStability_le_of_posCost_witness_ball_crowding
    (M₀ : ℕ)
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
            let C := B.filter fun v ↦ G'.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
            let visitors : V → Finset Player := fun u ↦ univ.filter fun i ↦ u ∈ (σ i).1.support
            let E_high := (B \ C).filter fun w ↦
              (256 : ℝ) ^ 2 ≤ G'.walkCost (W w) ∧
                26 ≤ (visitors w).card ∧ (visitors w).card < n
            let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
            let α : V → ℕ := fun w ↦ dyadicClass256 (G'.walkCost (W w))
            ∃ wit : V → Player,
              (∀ w ∈ E_high, ∃ hw : w ∈ (σ (wit w)).1.support,
                G'.walkCost (((σ (wit w)).1).takeUntil w hw) ≤ 2 * G'.walkCost (W w)) ∧
              (∀ w ∈ E_high, rightHarmonicEnd m Ref cls (α w) (pos (wit w)) < m) ∧
              (∀ w₀ ∈ E_high,
                ((E_high.filter fun w ↦
                  α w = α w₀ ∧
                  pos (wit w₀) ≤ pos (wit w) ∧
                  pos (wit w) ≤
                    rightHarmonicEnd m Ref cls (α w₀) (pos (wit w₀))).image wit).card ≤ M₀))
    (G : ShapleyNetworkGame V Player) (r : V)
    (hmulticast : ∀ i : Player, G.dst i = r) :
    G.priceOfStability ≤ 13020 + 20480 * (M₀ : ℝ) * multiScaleChargingConst := by
  let C_bound : ℝ := 13020 + 20480 * (M₀ : ℝ) * multiScaleChargingConst
  have hC_nn : 0 ≤ C_bound := by
    dsimp only [C_bound]
    have hm := le_of_lt multiScaleChargingConst_pos
    positivity
  have hC_ge_one : 1 ≤ C_bound := by
    dsimp only [C_bound]
    have hm := le_of_lt multiScaleChargingConst_pos
    have hmul : 0 ≤ 20480 * (M₀ : ℝ) * multiScaleChargingConst := by positivity
    linarith
  -- Step 1: Perturb edge costs to strict positivity (`priceOfStability_le_of_posCost_games`)!
  refine G.priceOfStability_le_of_posCost_games hC_nn fun ε hε ↦ ?_
  let G₁ := G.posCostPerturbGame ε (le_of_lt hε)
  have hpos₁ : ∀ e ∈ G₁.graph.edgeSet, 0 < G₁.cost e := fun e _ ↦
    G.posCostPerturbGame_cost_pos hε e
  have hmult₁ : ∀ i : Player, G₁.dst i = r := hmulticast
  -- Every game has at least one profile `σ_init` attaining `optSocialCost`!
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
  -- Split on `G₁.optSocialCost = 0` vs `0 < G₁.optSocialCost`!
  have hopt₁_nn : 0 ≤ G₁.optSocialCost := by
    rw [← hopt₁]; unfold socialCost; exact sum_nonneg fun e _ ↦ G₁.cost_nonneg e
  rcases eq_or_lt_of_le hopt₁_nn with hopt_zero | hopt_pos
  · -- `G₁.optSocialCost = 0` with strictly positive edge costs: `σ_opt₁` uses 0 edges and is Nash!
    have hsc_zero : G₁.socialCost σ_opt₁ = 0 := hopt₁.trans hopt_zero.symm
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
  · -- `0 < G₁.optSocialCost`: both `Fintype.card Player > 0` and `G₁.graph.edgeFinset.Nonempty`!
    have hcard_pos : 0 < Fintype.card Player := by
      by_contra hnot
      have hz_p : Fintype.card Player = 0 := by omega
      have hemp :
          G₁.graph.edgeFinset.filter (fun e ↦ 0 < G₁.edgeLoad σ_opt₁ e) = ∅ := by
        rw [filter_eq_empty_iff]
        intro e _ hpos_l
        have hle_c : G₁.edgeLoad σ_opt₁ e ≤ Fintype.card Player := card_le_univ _
        omega
      have hsc0 : G₁.socialCost σ_opt₁ = 0 := by
        unfold socialCost; rw [hemp, sum_empty]
      linarith
    have hE_ne : G₁.graph.edgeFinset.Nonempty := by
      by_contra hnot
      have hemp : G₁.graph.edgeFinset = ∅ := not_nonempty_iff_eq_empty.mp hnot
      have hsc0 : G₁.socialCost σ_opt₁ = 0 := by
        unfold socialCost; simp [hemp]
      linarith
    -- Rescale `G₁` by `c_scale := max ((|E| * 256^2) / optSocialCost) (1 / c_min)`!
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
    -- Build the doubled optimal terminal-shortcut tour on `G₂`!
    obtain ⟨a, Q_left, Q, Q_right, hinj, hsurj, _, _, _, htour₂⟩ :=
      G₂.exists_multicast_terminal_shortcut_tour σ_opt₂ r hopt₂ hmult₁ hcard_pos
    let n := Fintype.card Player
    let c_cyc : ℕ → ℝ := fun j ↦
      if j < n - 1 then G₂.walkCost (Q j)
      else if j = n - 1 then G₂.walkCost Q_right + G₂.walkCost Q_left
      else 0
    let c_step : ℕ → ℝ := fun s ↦ if s < n then c_cyc s else c_cyc (s - n)
    -- Any walk in `G₂` with `0 < walkCost` has at least one edge, hence `1 ≤ walkCost`!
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
        have h2 : 0 ≤ G₂.walkCost rest := G₂.walkCost_nonneg rest
        linarith
    have hc_cyc_nn : ∀ j : ℕ, 0 ≤ c_cyc j := by
      intro j; dsimp only [c_cyc]
      split_ifs
      · exact G₂.walkCost_nonneg _
      · exact add_nonneg (G₂.walkCost_nonneg _) (G₂.walkCost_nonneg _)
      · exact le_rfl
    have hc_cyc_one : ∀ j : ℕ, 0 < c_cyc j → 1 ≤ c_cyc j := by
      intro j hpos_j; dsimp only [c_cyc] at hpos_j ⊢
      split_ifs at hpos_j ⊢ with h1 h2
      · exact hwalk_one_of_pos (Q j) hpos_j
      · have hQr_nn := G₂.walkCost_nonneg Q_right
        have hQl_nn := G₂.walkCost_nonneg Q_left
        by_cases hr_pos : 0 < G₂.walkCost Q_right
        · linarith [hwalk_one_of_pos Q_right hr_pos]
        · have hl_pos : 0 < G₂.walkCost Q_left := by linarith
          linarith [hwalk_one_of_pos Q_left hl_pos]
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
      have h2n : 2 * n = n + n := two_mul n
      rw [h2n, sum_range_add]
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
    -- Invoke `hsched` on `G₂`!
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
      G₂.multicast_posCost_socialCost_le_of_witness_ball_crowding hpos₂ r hmult₁ hcard_pos
        hnorm₂ hopt₂ hnash₂ hpot₂ m Ref c_step href_one₂ href_sum₂ pos hpos_le₂ M₀ hball₂
    exact G₂.priceOfStability_le_of_isPureNash hnash₂ hC_nn hsc₂

end MasterReduction

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
