module

public import TruthMines.Core.GameTheory.ShapleyNetworkDesign
public import TruthMines.Results.ShapleyPoSLogLog.SparseCut
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Equilibrium Path Compression and OPT Spanning Forest

Given an undirected Shapley network design game `G` and a pure Nash equilibrium `σ` (in particular,
any global minimizer of Rosenthal's potential) together with a load threshold `G_thr ≥ 1`:
1. Contracts zero-cost edges via connected components of `zeroGraph G` without changing costs or
   potentials;
2. Proves via unilateral subpath swaps (`nash_swap_ineq`) that on positive-cost edges, every
   equilibrium path is simple in the component graph, uses at most one positive-cost edge per
   component pair, and any two equilibrium paths share a single contiguous subpath;
3. Extracts a pruned acyclic spanning forest `F_τ` of an optimal profile `τ` with at most `2n`
   branch vertices (degree `≥ 3`);
4. Defines the port set `U` (`|U| ≤ 2n^2 + 4n`) and decomposes `σ` into pairwise edge-disjoint
   `Heavy` and `Light` segments (mutually disjoint from each other) and `τ` into pairwise
   edge-disjoint `Opt` segments (which may overlap equilibrium segments), with valid `IsOrigChain`
   and `IsOptChain` itineraries for `SparseCut.exists_sparseCutOutput`.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset SimpleGraph
open TruthMines.Core.GameTheory

@[expose] public section

namespace TruthMines.Results.ShapleyPoSLogLog

section ZeroCostAndNash

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- Subgraph of edges of `G.graph` with cost `0`. -/
def zeroGraph (G : ShapleyNetworkGame V Player) : SimpleGraph V where
  Adj x y := G.graph.Adj x y ∧ G.cost s(x, y) = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.graph.loopless.irrefl _ h.1⟩

/-- Connected components of the zero-cost subgraph. -/
abbrev ZeroComp (G : ShapleyNetworkGame V Player) : Type _ :=
  (zeroGraph G).ConnectedComponent

/-- Projection from vertices of `G` to zero-cost connected components. -/
def zeroProj (G : ShapleyNetworkGame V Player) (x : V) : ZeroComp G :=
  (zeroGraph G).connectedComponentMk x

/-- Inclusion homomorphism `zeroGraph G →g G.graph`. -/
def zeroGraphHom (G : ShapleyNetworkGame V Player) : zeroGraph G →g G.graph where
  toFun := id
  map_rel' h := h.1

lemma zeroGraph_mapWalk_cost_zero (G : ShapleyNetworkGame V Player)
    {x y : V} (w : (zeroGraph G).Walk x y) :
    ∀ e ∈ (w.map (zeroGraphHom G)).edges, G.cost e = 0 := by
  induction w with
  | nil => simp
  | cons hadj rest ih =>
    intro e he
    simp only [Walk.map_cons, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact hadj.2
    · exact ih e he'

/-- A walk in `G.graph` between two vertices in the same zero-cost component, using only
zero-cost edges. -/
noncomputable def zeroWalk (G : ShapleyNetworkGame V Player)
    {x y : V} (h : zeroProj G x = zeroProj G y) : G.graph.Walk x y :=
  have hreach : (zeroGraph G).Reachable x y := ConnectedComponent.exact h
  hreach.some.map (zeroGraphHom G)

lemma zeroWalk_cost_zero (G : ShapleyNetworkGame V Player)
    {x y : V} (h : zeroProj G x = zeroProj G y) :
    ∀ e ∈ (zeroWalk G h).edges, G.cost e = 0 :=
  zeroGraph_mapWalk_cost_zero G _

/-- Representative vertex in each zero-cost connected component. -/
noncomputable def zeroRep (G : ShapleyNetworkGame V Player) (c : ZeroComp G) : V :=
  c.exists_rep.choose

lemma zeroProj_zeroRep (G : ShapleyNetworkGame V Player) (c : ZeroComp G) :
    zeroProj G (zeroRep G c) = c :=
  c.exists_rep.choose_spec

/-- Set of strictly positive-cost edges of `G.graph`. -/
noncomputable def posEdges (G : ShapleyNetworkGame V Player) : Finset (Sym2 V) := by
  classical
  exact G.graph.edgeFinset.filter (fun e ↦ 0 < G.cost e)

lemma mem_posEdges (G : ShapleyNetworkGame V Player) (e : Sym2 V) :
    e ∈ posEdges G ↔ e ∈ G.graph.edgeSet ∧ 0 < G.cost e := by
  classical
  simp [posEdges, mem_edgeFinset]

lemma rosenthalPotential_eq_sum_posEdges (G : ShapleyNetworkGame V Player) (σ : G.Profile) :
    G.rosenthalPotential σ =
      ∑ e ∈ posEdges G, G.cost e * ShapleyNetworkGame.harmonicSum (G.edgeLoad σ e) := by
  classical
  unfold ShapleyNetworkGame.rosenthalPotential posEdges
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hpos : 0 < G.cost e
  · simp [hpos]
  · have hzero : G.cost e = 0 := le_antisymm (not_lt.mp hpos) (G.cost_nonneg e)
    simp [hzero]

/-- Master unilateral-deviation inequality for a pure Nash equilibrium `σ`: replacing player `i`'s
path by any walk `w` (shortened via `w.toPath`) cannot decrease player `i`'s cost, so the
positive-cost edges dropped from `σ i` cost at most the positive-cost edges newly added by `w`. -/
theorem nash_swap_ineq {G : ShapleyNetworkGame V Player} {σ : G.Profile}
    (hNash : G.IsPureNash σ) (i : Player) (w : G.graph.Walk (G.src i) (G.dst i)) :
    ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ w.edges),
        G.cost e / (G.edgeLoad σ e : ℝ) ≤
      ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ w.edges ∧ e ∉ G.pathEdgeFinset (σ i)),
        G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
  classical
  let p' : G.graph.Path (G.src i) (G.dst i) := w.toPath
  have hdiff : 0 ≤ G.playerCost (Function.update σ i p') i - G.playerCost σ i :=
    sub_nonneg.mpr (hNash i p')
  have hpot := G.rosenthalPotential_update_sub σ i p'
  have hsub_p' : ∀ e, e ∈ G.pathEdgeFinset p' → e ∈ w.edges := by
    intro e he
    exact Walk.edges_bypass_subset_edges w ((G.mem_pathEdgeFinset p' e).mp he)
  -- Express `rosenthalPotential (update σ i p') - rosenthalPotential σ` over `posEdges G`.
  have hpot_pos :
      G.rosenthalPotential (Function.update σ i p') - G.rosenthalPotential σ =
        ∑ e ∈ posEdges G,
          (if e ∈ G.pathEdgeFinset p' ∧ e ∉ G.pathEdgeFinset (σ i) then
              G.cost e / ((G.edgeLoad σ e : ℝ) + 1)
           else if e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ G.pathEdgeFinset p' then
              -(G.cost e / (G.edgeLoad σ e : ℝ))
           else 0) := by
    rw [rosenthalPotential_eq_sum_posEdges, rosenthalPotential_eq_sum_posEdges,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h1 := G.edgeLoad_eq_edgeLoadOther_add (Function.update σ i p') i e
    have h2 := G.edgeLoad_eq_edgeLoadOther_add σ i e
    have hoth : G.edgeLoadOther (Function.update σ i p') i e = G.edgeLoadOther σ i e :=
      G.edgeLoadOther_update σ i p' e
    rw [hoth] at h1
    set m := G.edgeLoadOther σ i e
    by_cases hp' : e ∈ G.pathEdgeFinset p' <;> by_cases hσ : e ∈ G.pathEdgeFinset (σ i)
    · simp only [hp', hσ, Function.update_self, ↓reduceIte, not_true_eq_false, and_false] at h1 h2 ⊢
      rw [h1, h2]; ring
    · simp only [hp', hσ, Function.update_self, ↓reduceIte, not_false_eq_true, and_true] at h1 h2 ⊢
      rw [h1, h2, add_zero]
      have hs := ShapleyNetworkGame.harmonicSum_succ_sub m
      push_cast at hs ⊢
      calc G.cost e * ShapleyNetworkGame.harmonicSum (m + 1) -
            G.cost e * ShapleyNetworkGame.harmonicSum m
          = G.cost e * (ShapleyNetworkGame.harmonicSum (m + 1) -
              ShapleyNetworkGame.harmonicSum m) := by ring
        _ = G.cost e * (1 / ((m : ℝ) + 1)) := by rw [hs]
        _ = G.cost e / ((m : ℝ) + 1) := by ring
    · simp only [hp', hσ, Function.update_self, ↓reduceIte, not_false_eq_true, and_true,
        false_and] at h1 h2 ⊢
      rw [h1, h2, add_zero]
      have hs := ShapleyNetworkGame.harmonicSum_succ_sub m
      push_cast at hs ⊢
      calc G.cost e * ShapleyNetworkGame.harmonicSum m -
            G.cost e * ShapleyNetworkGame.harmonicSum (m + 1)
          = -(G.cost e * (ShapleyNetworkGame.harmonicSum (m + 1) -
              ShapleyNetworkGame.harmonicSum m)) := by ring
        _ = -(G.cost e * (1 / ((m : ℝ) + 1))) := by rw [hs]
        _ = -(G.cost e / ((m : ℝ) + 1)) := by ring
    · simp only [hp', hσ, Function.update_self, ↓reduceIte, false_and] at h1 h2 ⊢
      rw [h1, h2]; ring
  have hsum_nonneg : 0 ≤
      ∑ e ∈ posEdges G,
        (if e ∈ G.pathEdgeFinset p' ∧ e ∉ G.pathEdgeFinset (σ i) then
            G.cost e / ((G.edgeLoad σ e : ℝ) + 1)
         else if e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ G.pathEdgeFinset p' then
            -(G.cost e / (G.edgeLoad σ e : ℝ))
         else 0) := by
    rw [← hpot_pos, hpot]; exact hdiff
  -- Bound each summand above by `(added in w) - (dropped from w)`.
  have hpoint :
      ∑ e ∈ posEdges G,
        (if e ∈ G.pathEdgeFinset p' ∧ e ∉ G.pathEdgeFinset (σ i) then
            G.cost e / ((G.edgeLoad σ e : ℝ) + 1)
         else if e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ G.pathEdgeFinset p' then
            -(G.cost e / (G.edgeLoad σ e : ℝ))
         else 0) ≤
      ∑ e ∈ posEdges G,
        ((if e ∈ w.edges ∧ e ∉ G.pathEdgeFinset (σ i) then
            G.cost e / ((G.edgeLoad σ e : ℝ) + 1) else 0) -
         (if e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ w.edges then
            G.cost e / (G.edgeLoad σ e : ℝ) else 0)) := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hc : 0 ≤ G.cost e := G.cost_nonneg e
    have h1 : 0 ≤ G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by positivity
    have h2 : 0 ≤ G.cost e / (G.edgeLoad σ e : ℝ) := by positivity
    by_cases hp' : e ∈ G.pathEdgeFinset p' <;> by_cases hσ : e ∈ G.pathEdgeFinset (σ i) <;>
      by_cases hw : e ∈ w.edges
    · simp [hp', hσ, hw]
    · exact absurd (hsub_p' e hp') hw
    · simp [hp', hσ, hw]
    · exact absurd (hsub_p' e hp') hw
    · simp [hp', hσ, hw, h2]
    · simp [hp', hσ, hw]
    · simp [hp', hσ, hw, h1]
    · simp [hp', hσ, hw]
  have hle : 0 ≤
      (∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ w.edges ∧ e ∉ G.pathEdgeFinset (σ i)),
          G.cost e / ((G.edgeLoad σ e : ℝ) + 1)) -
      (∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ w.edges),
          G.cost e / (G.edgeLoad σ e : ℝ)) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    exact hsum_nonneg.trans hpoint
  linarith

/-- Sequence of zero-cost components visited along the positive-cost steps of a walk `w`. -/
noncomputable def walkCompVerts (G : ShapleyNetworkGame V Player) :
    ∀ {u v : V}, G.graph.Walk u v → List (ZeroComp G)
  | u, _, .nil => [zeroProj G u]
  | x, _, .cons (v := y) _ rest =>
      by classical exact
        if 0 < G.cost s(x, y) then zeroProj G x :: walkCompVerts G rest else walkCompVerts G rest

lemma walkCompVerts_ne_nil (G : ShapleyNetworkGame V Player)
    {u v : V} (w : G.graph.Walk u v) : walkCompVerts G w ≠ [] := by
  induction w with
  | nil => simp [walkCompVerts]
  | cons _ _ ih =>
    unfold walkCompVerts
    split_ifs
    · exact List.cons_ne_nil _ _
    · exact ih

lemma walkCompVerts_head (G : ShapleyNetworkGame V Player)
    {u v : V} (w : G.graph.Walk u v) :
    (walkCompVerts G w).head (walkCompVerts_ne_nil G w) = zeroProj G u := by
  induction w with
  | nil => simp [walkCompVerts]
  | cons hadj rest ih =>
    rename_i x y z
    unfold walkCompVerts
    split_ifs with hpos
    · rfl
    · have hzero : G.cost s(x, y) = 0 := le_antisymm (not_lt.mp hpos) (G.cost_nonneg _)
      have hproj : zeroProj G x = zeroProj G y :=
        ConnectedComponent.eq.mpr (Adj.reachable ⟨hadj, hzero⟩)
      exact ih.trans hproj.symm

lemma mem_walkCompVerts_exists_support (G : ShapleyNetworkGame V Player)
    {u v : V} (w : G.graph.Walk u v) {c : ZeroComp G} (hc : c ∈ walkCompVerts G w) :
    ∃ x ∈ w.support, zeroProj G x = c := by
  induction w with
  | nil =>
    simp only [walkCompVerts, List.mem_singleton] at hc
    exact ⟨_, by simp, hc.symm⟩
  | cons _ rest ih =>
    unfold walkCompVerts at hc
    split_ifs at hc with hpos
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨_, by simp, rfl⟩
      · obtain ⟨a, ha, hpa⟩ := ih hc'
        exact ⟨a, by simp [ha], hpa⟩
    · obtain ⟨a, ha, hpa⟩ := ih hc
      exact ⟨a, by simp [ha], hpa⟩

/-- If `walkCompVerts G w` is not `Nodup`, then `w` can be split as `w_pre ++ w_mid ++ w_suf`
where `w_mid` starts and ends in the same zero-cost component and contains at least one
positive-cost edge. -/
lemma exists_pos_loop_of_not_nodup (G : ShapleyNetworkGame V Player)
    {u v : V} (w : G.graph.Walk u v) (hdup : ¬ (walkCompVerts G w).Nodup) :
    ∃ (x y : V) (w_pre : G.graph.Walk u x) (w_mid : G.graph.Walk x y)
      (w_suf : G.graph.Walk y v),
      w = (w_pre.append w_mid).append w_suf ∧
      zeroProj G x = zeroProj G y ∧
      ∃ e ∈ posEdges G, e ∈ w_mid.edges := by
  induction w with
  | nil =>
    simp [walkCompVerts] at hdup
  | cons hadj rest ih =>
    rename_i a b z
    unfold walkCompVerts at hdup
    split_ifs at hdup with hpos
    · rw [List.nodup_cons] at hdup
      push Not at hdup
      by_cases hmem : zeroProj G a ∈ walkCompVerts G rest
      · obtain ⟨y, hy_sup, hy_proj⟩ := mem_walkCompVerts_exists_support G rest hmem
        refine ⟨a, y, Walk.nil, Walk.cons hadj (rest.takeUntil y hy_sup),
          rest.dropUntil y hy_sup, ?_, hy_proj.symm, s(a, b),
          (mem_posEdges G _).mpr ⟨hadj, hpos⟩, by simp⟩
        simp [Walk.take_spec]
      · obtain ⟨x, y, w_pre, w_mid, w_suf, heq, hxy, e, he_pos, he_mid⟩ := ih (hdup hmem)
        refine ⟨x, y, Walk.cons hadj w_pre, w_mid, w_suf, ?_, hxy, e, he_pos, he_mid⟩
        rw [heq]; simp
    · obtain ⟨x, y, w_pre, w_mid, w_suf, heq, hxy, e, he_pos, he_mid⟩ := ih hdup
      refine ⟨x, y, Walk.cons hadj w_pre, w_mid, w_suf, ?_, hxy, e, he_pos, he_mid⟩
      rw [heq]; simp

/-- Every pure Nash equilibrium path is simple in the zero-cost component graph. -/
theorem nash_compVerts_nodup {G : ShapleyNetworkGame V Player} {σ : G.Profile}
    (hNash : G.IsPureNash σ) (i : Player) :
    (walkCompVerts G (σ i).1).Nodup := by
  classical
  by_contra hdup
  obtain ⟨x, y, w_pre, w_mid, w_suf, heq, hxy, e₀, he₀_pos, he₀_mid⟩ :=
    exists_pos_loop_of_not_nodup G (σ i).1 hdup
  let w' : G.graph.Walk (G.src i) (G.dst i) := (w_pre.append (zeroWalk G hxy)).append w_suf
  have hineq := nash_swap_ineq hNash i w'
  -- RHS is 0 because every edge of `w'` is either in `(σ i).1.edges` or has cost 0.
  have hrhs :
      ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ w'.edges ∧ e ∉ G.pathEdgeFinset (σ i)),
        G.cost e / ((G.edgeLoad σ e : ℝ) + 1) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rcases Finset.mem_filter.mp he with ⟨he_pos, he_w', he_notσ⟩
    have he_cost : 0 < G.cost e := ((mem_posEdges G e).mp he_pos).2
    simp only [w', Walk.edges_append, List.mem_append] at he_w'
    rcases he_w' with (h1 | h2) | h3
    · exfalso; apply he_notσ
      rw [G.mem_pathEdgeFinset, heq, Walk.edges_append, Walk.edges_append]
      simp [h1]
    · exfalso; exact ne_of_gt he_cost (zeroWalk_cost_zero G hxy e h2)
    · exfalso; apply he_notσ
      rw [G.mem_pathEdgeFinset, heq, Walk.edges_append, Walk.edges_append]
      simp [h3]
  -- `e₀` is in the LHS filter because `(σ i).1.edges` is nodup.
  have he₀_not_w' : e₀ ∉ w'.edges := by
    have hnodup : (σ i).1.edges.Nodup := (σ i).2.edges_nodup
    rw [heq, Walk.edges_append, Walk.edges_append] at hnodup
    have hdisj1 : ∀ e ∈ w_pre.edges, e ∉ w_mid.edges := by
      have h12 := (List.nodup_append.mp hnodup).1
      intro e he1 he2
      exact (List.nodup_append.mp h12).2.2 e he1 e he2 rfl
    have hdisj2 : ∀ e ∈ w_mid.edges, e ∉ w_suf.edges := by
      intro e he1 he2
      exact (List.nodup_append.mp hnodup).2.2 e (List.mem_append_right _ he1) e he2 rfl
    simp only [w', Walk.edges_append, List.mem_append, not_or]
    refine ⟨⟨fun h ↦ hdisj1 e₀ h he₀_mid, fun h ↦ ?_⟩, fun h ↦ hdisj2 e₀ he₀_mid h⟩
    exact ne_of_gt ((mem_posEdges G e₀).mp he₀_pos).2 (zeroWalk_cost_zero G hxy e₀ h)
  have he₀_in_σ : e₀ ∈ G.pathEdgeFinset (σ i) := by
    rw [G.mem_pathEdgeFinset, heq, Walk.edges_append, Walk.edges_append]
    simp [he₀_mid]
  have he₀_lhs : e₀ ∈ (posEdges G).filter
      (fun e ↦ e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ w'.edges) :=
    Finset.mem_filter.mpr ⟨he₀_pos, he₀_in_σ, he₀_not_w'⟩
  have hpos_term : 0 < G.cost e₀ / (G.edgeLoad σ e₀ : ℝ) := by
    have hc : 0 < G.cost e₀ := ((mem_posEdges G e₀).mp he₀_pos).2
    have hl : (0 : ℝ) < (G.edgeLoad σ e₀ : ℝ) :=
      Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem he₀_in_σ)
    exact div_pos hc hl
  have hlhs_pos : 0 <
      ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ w'.edges),
        G.cost e / (G.edgeLoad σ e : ℝ) := by
    have hle := Finset.single_le_sum
      (f := fun e ↦ G.cost e / (G.edgeLoad σ e : ℝ))
      (fun e _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)) he₀_lhs
    linarith
  linarith

/-- If two pure Nash paths `σ i` and `σ j` have subwalks `w_i` (from `x₁` to `x₂`) and `w_j`
(from `y₁` to `y₂`) with matching zero-cost component endpoints (`zeroProj x₁ = zeroProj y₁` and
`zeroProj x₂ = zeroProj y₂`), then `w_i` and `w_j` traverse the exact same set of positive-cost
edges. -/
theorem nash_subpath_posEdges_eq {G : ShapleyNetworkGame V Player} {σ : G.Profile}
    (hNash : G.IsPureNash σ) {i j : Player}
    {x₁ x₂ y₁ y₂ : V}
    {wi_pre : G.graph.Walk (G.src i) x₁} {wi_mid : G.graph.Walk x₁ x₂}
    {wi_suf : G.graph.Walk x₂ (G.dst i)}
    {wj_pre : G.graph.Walk (G.src j) y₁} {wj_mid : G.graph.Walk y₁ y₂}
    {wj_suf : G.graph.Walk y₂ (G.dst j)}
    (hi_eq : (σ i).1 = (wi_pre.append wi_mid).append wi_suf)
    (hj_eq : (σ j).1 = (wj_pre.append wj_mid).append wj_suf)
    (h1 : zeroProj G x₁ = zeroProj G y₁) (h2 : zeroProj G x₂ = zeroProj G y₂) :
    ∀ e ∈ posEdges G, e ∈ wi_mid.edges ↔ e ∈ wj_mid.edges := by
  classical
  -- Helper: swapping `wi_mid` for `zeroWalk + wj_mid + zeroWalk` in `σ i`.
  have hswap : ∀ {i j : Player} {x₁ x₂ y₁ y₂ : V}
      {wi_pre : G.graph.Walk (G.src i) x₁} {wi_mid : G.graph.Walk x₁ x₂}
      {wi_suf : G.graph.Walk x₂ (G.dst i)}
      {wj_pre : G.graph.Walk (G.src j) y₁} {wj_mid : G.graph.Walk y₁ y₂}
      {wj_suf : G.graph.Walk y₂ (G.dst j)},
      (σ i).1 = (wi_pre.append wi_mid).append wi_suf →
      (σ j).1 = (wj_pre.append wj_mid).append wj_suf →
      zeroProj G x₁ = zeroProj G y₁ → zeroProj G x₂ = zeroProj G y₂ →
      ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ wi_mid.edges ∧ e ∉ wj_mid.edges),
          G.cost e / (G.edgeLoad σ e : ℝ) ≤
        ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ wj_mid.edges ∧ e ∉ wi_mid.edges),
          G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    intro i j x₁ x₂ y₁ y₂ wi_pre wi_mid wi_suf wj_pre wj_mid wj_suf hi hj h1 h2
    let w' : G.graph.Walk (G.src i) (G.dst i) :=
      (wi_pre.append ((zeroWalk G h1).append (wj_mid.append (zeroWalk G h2.symm)))).append wi_suf
    have hineq := nash_swap_ineq hNash i w'
    have hnodup_i : (σ i).1.edges.Nodup := (σ i).2.edges_nodup
    rw [hi, Walk.edges_append, Walk.edges_append] at hnodup_i
    have hdisj_pre : ∀ e ∈ wi_pre.edges, e ∉ wi_mid.edges := fun e he1 he2 ↦
      (List.nodup_append.mp (List.nodup_append.mp hnodup_i).1).2.2 e he1 e he2 rfl
    have hdisj_suf : ∀ e ∈ wi_mid.edges, e ∉ wi_suf.edges := fun e he1 he2 ↦
      (List.nodup_append.mp hnodup_i).2.2 e (List.mem_append_right _ he1) e he2 rfl
    -- LHS filter subset
    have hLsub : (posEdges G).filter (fun e ↦ e ∈ wi_mid.edges ∧ e ∉ wj_mid.edges) ⊆
        (posEdges G).filter (fun e ↦ e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ w'.edges) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_pos, he_wi, he_not_wj⟩
      refine Finset.mem_filter.mpr ⟨he_pos, ?_, ?_⟩
      · rw [G.mem_pathEdgeFinset, hi, Walk.edges_append, Walk.edges_append]; simp [he_wi]
      · simp only [w', Walk.edges_append, List.mem_append, not_or]
        refine ⟨⟨fun h ↦ hdisj_pre e h he_wi, fun h ↦ ?_, he_not_wj, fun h ↦ ?_⟩,
          fun h ↦ hdisj_suf e he_wi h⟩
        · exact ne_of_gt ((mem_posEdges G e).mp he_pos).2 (zeroWalk_cost_zero G h1 e h)
        · exact ne_of_gt ((mem_posEdges G e).mp he_pos).2 (zeroWalk_cost_zero G h2.symm e h)
    -- RHS filter subset
    have hRsub : (posEdges G).filter (fun e ↦ e ∈ w'.edges ∧ e ∉ G.pathEdgeFinset (σ i)) ⊆
        (posEdges G).filter (fun e ↦ e ∈ wj_mid.edges ∧ e ∉ wi_mid.edges) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_pos, he_w', he_notσ⟩
      have he_not_wi : e ∉ wi_mid.edges := fun h ↦ he_notσ (by
        rw [G.mem_pathEdgeFinset, hi, Walk.edges_append, Walk.edges_append]; simp [h])
      refine Finset.mem_filter.mpr ⟨he_pos, ?_, he_not_wi⟩
      simp only [w', Walk.edges_append, List.mem_append] at he_w'
      rcases he_w' with (hpre | hzw1 | hwj | hzw2) | hsuf
      · exfalso; apply he_notσ
        rw [G.mem_pathEdgeFinset, hi, Walk.edges_append, Walk.edges_append]; simp [hpre]
      · exfalso; exact ne_of_gt ((mem_posEdges G e).mp he_pos).2 (zeroWalk_cost_zero G h1 e hzw1)
      · exact hwj
      · exfalso; exact ne_of_gt ((mem_posEdges G e).mp he_pos).2
          (zeroWalk_cost_zero G h2.symm e hzw2)
      · exfalso; apply he_notσ
        rw [G.mem_pathEdgeFinset, hi, Walk.edges_append, Walk.edges_append]; simp [hsuf]
    calc ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ wi_mid.edges ∧ e ∉ wj_mid.edges),
            G.cost e / (G.edgeLoad σ e : ℝ)
        ≤ ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ w'.edges),
            G.cost e / (G.edgeLoad σ e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hLsub (fun e _ _ ↦
            div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
      _ ≤ ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ w'.edges ∧ e ∉ G.pathEdgeFinset (σ i)),
            G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := hineq
      _ ≤ ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ wj_mid.edges ∧ e ∉ wi_mid.edges),
            G.cost e / ((G.edgeLoad σ e : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hRsub (fun e _ _ ↦ by
            have := G.cost_nonneg e; positivity)
  have hAB := hswap hi_eq hj_eq h1 h2
  have hBA := hswap hj_eq hi_eq h1.symm h2.symm
  set A := (posEdges G).filter (fun e ↦ e ∈ wi_mid.edges ∧ e ∉ wj_mid.edges)
  set B := (posEdges G).filter (fun e ↦ e ∈ wj_mid.edges ∧ e ∉ wi_mid.edges)
  have hsum_le :
      (∑ e ∈ A, (G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1))) +
      (∑ e ∈ B, (G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1))) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  have hterm_pos_A : ∀ e ∈ A,
      0 < G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_pos, he_wi, _⟩
    have hc : 0 < G.cost e := ((mem_posEdges G e).mp he_pos).2
    have he_in_σ : e ∈ G.pathEdgeFinset (σ i) := by
      rw [G.mem_pathEdgeFinset, hi_eq, Walk.edges_append, Walk.edges_append]; simp [he_wi]
    have hl : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
      Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem he_in_σ)
    have hlt : G.cost e / ((G.edgeLoad σ e : ℝ) + 1) < G.cost e / (G.edgeLoad σ e : ℝ) :=
      div_lt_div_of_pos_left hc hl (by linarith)
    linarith
  have hterm_pos_B : ∀ e ∈ B,
      0 < G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_pos, he_wj, _⟩
    have hc : 0 < G.cost e := ((mem_posEdges G e).mp he_pos).2
    have he_in_σ : e ∈ G.pathEdgeFinset (σ j) := by
      rw [G.mem_pathEdgeFinset, hj_eq, Walk.edges_append, Walk.edges_append]; simp [he_wj]
    have hl : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
      Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem he_in_σ)
    have hlt : G.cost e / ((G.edgeLoad σ e : ℝ) + 1) < G.cost e / (G.edgeLoad σ e : ℝ) :=
      div_lt_div_of_pos_left hc hl (by linarith)
    linarith
  have hA_nonneg : 0 ≤ ∑ e ∈ A,
      (G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1)) :=
    Finset.sum_nonneg fun e he ↦ (hterm_pos_A e he).le
  have hB_nonneg : 0 ≤ ∑ e ∈ B,
      (G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1)) :=
    Finset.sum_nonneg fun e he ↦ (hterm_pos_B e he).le
  intro e he_pos
  constructor
  · intro he_wi
    by_contra he_not_wj
    have heA : e ∈ A := Finset.mem_filter.mpr ⟨he_pos, he_wi, he_not_wj⟩
    have hposA : 0 < ∑ e' ∈ A,
        (G.cost e' / (G.edgeLoad σ e' : ℝ) - G.cost e' / ((G.edgeLoad σ e' : ℝ) + 1)) := by
      have := Finset.single_le_sum (fun e' he' ↦ (hterm_pos_A e' he').le) heA
      linarith [hterm_pos_A e heA]
    linarith
  · intro he_wj
    by_contra he_not_wi
    have heB : e ∈ B := Finset.mem_filter.mpr ⟨he_pos, he_wj, he_not_wi⟩
    have hposB : 0 < ∑ e' ∈ B,
        (G.cost e' / (G.edgeLoad σ e' : ℝ) - G.cost e' / ((G.edgeLoad σ e' : ℝ) + 1)) := by
      have := Finset.single_le_sum (fun e' he' ↦ (hterm_pos_B e' he').le) heB
      linarith [hterm_pos_B e heB]
    linarith

end ZeroCostAndNash

end TruthMines.Results.ShapleyPoSLogLog

section ForestAndSpanning

/-- Every finite nonempty acyclic graph has a vertex of degree 1 (an endpoint of a longest simple
path). -/
lemma acyclic_exists_deg_one {α : Type*} [Fintype α] [DecidableEq α]
    (F : SimpleGraph α) [DecidableRel F.Adj]
    (hAcyc : F.IsAcyclic) (hne : F.edgeFinset.Nonempty) :
    ∃ v : α, F.degree v = 1 := by
  classical
  -- Obtain a simple path of maximum length among all simple paths in `F`.
  let PType := Σ u : α, Σ v : α, F.Path u v
  have hfin : Finite PType := by
    have : ∀ u v : α, Finite (F.Path u v) := fun u v ↦ path_finite F u v
    infer_instance
  let _ : Fintype PType := Fintype.ofFinite PType
  obtain ⟨e₀, he₀⟩ := hne
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have hadj₀ : F.Adj u₀ v₀ := mem_edgeFinset.mp he₀
    let p₀ : PType := ⟨u₀, v₀, ⟨Walk.cons hadj₀ Walk.nil, Walk.IsPath.cons Walk.IsPath.nil
      (by simp [hadj₀.ne])⟩⟩
    obtain ⟨pmax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset PType)
      (fun p ↦ p.2.2.1.length) ⟨p₀, Finset.mem_univ _⟩
    rcases pmax with ⟨u, v, p⟩
    have hlen_pos : 1 ≤ p.1.length := by
      have h0 : p₀.2.2.1.length ≤ p.1.length := hmax p₀ (Finset.mem_univ _)
      simpa [p₀] using h0
    -- Look at the reverse of `p`, which starts at `v` and has length ≥ 1.
    let prev : F.Path v u := p.reverse
    have hrev_len : 1 ≤ prev.1.length := by simpa [prev] using hlen_pos
    cases hrev : prev.1 with
    | nil =>
      rw [hrev] at hrev_len; simp at hrev_len
    | cons hadj_vw rest =>
      rename_i w
      -- `w` is a neighbor of `v`. Show `v` has no other neighbor `z ≠ w`.
      refine ⟨v, ?_⟩
      have hsub : F.neighborFinset v = {w} := by
        ext z
        simp only [mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hadj_vz
          by_contra hne_zw
          by_cases hz_sup : z ∈ prev.1.support
          · rw [hrev, Walk.support_cons, List.mem_cons] at hz_sup
            rcases hz_sup with rfl | hz_rest
            · exact hadj_vz.ne rfl
            · let q : F.Walk w z := rest.takeUntil z hz_rest
              have hrest_path : rest.IsPath := by
                have hp : prev.1.IsPath := prev.2
                rw [hrev] at hp
                exact hp.of_cons
              have hq_path : q.IsPath := hrest_path.takeUntil hz_rest
              have hv_not_rest : v ∉ rest.support := by
                have hp : prev.1.IsPath := prev.2
                rw [hrev] at hp
                exact ((Walk.cons_isPath_iff hadj_vw rest).mp hp).2
              have hv_not_q : v ∉ q.support :=
                fun hv ↦ hv_not_rest (Walk.support_takeUntil_subset_support rest hz_rest hv)
              have hvq_path : (Walk.cons hadj_vw q).IsPath :=
                Walk.IsPath.cons hq_path hv_not_q
              have hrev_path : (Walk.cons hadj_vw q).reverse.IsPath := hvq_path.reverse
              have hnot_mem : s(v, z) ∉ (Walk.cons hadj_vw q).reverse.edges := by
                intro hmem
                rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_cons, List.mem_cons] at hmem
                rcases hmem with heq | hmem_q
                · rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨_, rfl⟩ | ⟨hvw, _⟩
                  · exact hne_zw rfl
                  · exact hadj_vw.ne hvw
                · exact hv_not_q (Walk.fst_mem_support_of_mem_edges q hmem_q)
              have hcyc_cycle : (Walk.cons hadj_vz (Walk.cons hadj_vw q).reverse).IsCycle := by
                rw [Walk.cons_isCycle_iff]
                exact ⟨hrev_path, hnot_mem⟩
              exact hAcyc _ hcyc_cycle
          · let pext : F.Path z u := ⟨Walk.cons hadj_vz.symm prev.1,
              Walk.IsPath.cons prev.2 hz_sup⟩
            have hle : pext.reverse.1.length ≤ p.1.length :=
              hmax ⟨u, z, pext.reverse⟩ (Finset.mem_univ _)
            have hlen_ext : pext.reverse.1.length = p.1.length + 1 := by
              simp [pext, prev]
            omega
        · rintro rfl
          exact hadj_vw
      rw [SimpleGraph.degree, hsub, Finset.card_singleton]

/-- In any finite acyclic graph, the number of edges is at most the number of vertices of positive
degree. -/
lemma acyclic_card_edges_le_active {α : Type*} [Fintype α] [DecidableEq α]
    (F : SimpleGraph α) [DecidableRel F.Adj] (hAcyc : F.IsAcyclic) :
    F.edgeFinset.card ≤ (Finset.univ.filter fun v : α ↦ 0 < F.degree v).card := by
  classical
  suffices ∀ (k : ℕ) (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsAcyclic → G.edgeFinset.card = k →
      G.edgeFinset.card ≤ (Finset.univ.filter fun v : α ↦ 0 < G.degree v).card by
    exact this F.edgeFinset.card F hAcyc rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ hGAcyc hk
    by_cases hne : G.edgeFinset.Nonempty
    · obtain ⟨v, hv1⟩ := acyclic_exists_deg_one G hGAcyc hne
      have hcard_nb : (G.neighborFinset v).card = 1 := hv1
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_nb
      have hadj_vw : G.Adj v w := by
        have : w ∈ G.neighborFinset v := by rw [hw_eq]; exact Finset.mem_singleton_self w
        exact (mem_neighborFinset G v w).mp this
      let G' : SimpleGraph α := G.deleteEdges {s(v, w)}
      have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hG'_acyc : G'.IsAcyclic :=
        fun _ c hc ↦ hGAcyc _ (hc.map (f := Hom.ofLE hG'_le) Function.injective_id)
      have hG'_edges : G'.edgeFinset = G.edgeFinset.erase s(v, w) := by
        ext e
        simp [G', mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
        tauto
      have hmem_e : s(v, w) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj_vw
      have hG'_card : G'.edgeFinset.card = k - 1 := by
        rw [hG'_edges, Finset.card_erase_of_mem hmem_e, hk]
      have hk_pos : 0 < k := by rw [← hk]; exact hne.card_pos
      set act := Finset.univ.filter fun u : α ↦ 0 < G.degree u
      set act' := Finset.univ.filter fun u : α ↦ 0 < G'.degree u
      have hih : G'.edgeFinset.card ≤ act'.card :=
        ih (k - 1) (by omega) G' hG'_acyc hG'_card
      have hv_in : v ∈ act := by
        simp [act, hv1]
      have hv_not_in' : v ∉ act' := by
        simp only [act', Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero]
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hadj' : G'.Adj v u := (mem_neighborFinset G' v u).mp hu
        have hadj : G.Adj v u := hG'_le hadj'
        have hu_w : u = w := by
          have : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hadj
          rw [hw_eq, Finset.mem_singleton] at this; exact this
        subst hu_w
        have hnot : s(v, u) ∉ ({s(v, u)} : Set (Sym2 α)) := (SimpleGraph.deleteEdges_adj.mp hadj').2
        exact hnot (Set.mem_singleton _)
      have hsub : act' ⊆ act.erase v := by
        intro u hu
        refine Finset.mem_erase.mpr ⟨fun h ↦ hv_not_in' (h ▸ hu), ?_⟩
        simp only [act, act', Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [SimpleGraph.degree] at hu ⊢
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hu
        exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G u x).mpr
          (hG'_le ((mem_neighborFinset G' u x).mp hx))⟩
      have hcard_le : act'.card + 1 ≤ act.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv_in] at h1
        have hpos : 0 < act.card := Finset.card_pos.mpr ⟨v, hv_in⟩
        omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _

/-- In any finite acyclic graph, the number of branch vertices (`degree ≥ 3`) is at most the
number of leaves (`degree = 1`). -/
theorem acyclic_deg_ge_three_le_deg_one {α : Type*} [Fintype α] [DecidableEq α]
    (F : SimpleGraph α) [DecidableRel F.Adj] (hAcyc : F.IsAcyclic) :
    (Finset.univ.filter fun v : α ↦ 3 ≤ F.degree v).card ≤
      (Finset.univ.filter fun v : α ↦ F.degree v = 1).card := by
  classical
  let act := Finset.univ.filter fun v : α ↦ 0 < F.degree v
  let d1 := Finset.univ.filter fun v : α ↦ F.degree v = 1
  let d2 := Finset.univ.filter fun v : α ↦ F.degree v = 2
  let d3 := Finset.univ.filter fun v : α ↦ 3 ≤ F.degree v
  have hsum_deg : ∑ v ∈ act, F.degree v = 2 * F.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges F]
    refine Finset.sum_subset (Finset.subset_univ act) fun v _ hv ↦ ?_
    simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hv
    exact hv
  have hsum_le : ∑ v ∈ act, F.degree v ≤ 2 * act.card := by
    rw [hsum_deg]
    exact Nat.mul_le_mul_left 2 (acyclic_card_edges_le_active F hAcyc)
  have hpart : act = d1 ∪ (d2 ∪ d3) := by
    ext v; simp only [act, d1, d2, d3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]; omega
  have hdisj1 : Disjoint d1 (d2 ∪ d3) := by
    rw [Finset.disjoint_left]; intro v hv1 hv23
    simp only [d1, d2, d3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv23
    omega
  have hdisj2 : Disjoint d2 d3 := by
    rw [Finset.disjoint_left]; intro v hv2 hv3
    simp only [d2, d3, Finset.mem_filter, Finset.mem_univ, true_and] at hv2 hv3
    omega
  have hact_card : act.card = d1.card + d2.card + d3.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      Nat.add_assoc]
  have hsum_ge : d1.card + 2 * d2.card + 3 * d3.card ≤ ∑ v ∈ act, F.degree v := by
    rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have h1 : ∑ v ∈ d1, F.degree v = d1.card := by
      have : ∀ v ∈ d1, F.degree v = 1 := fun v hv ↦ (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ d2, F.degree v = 2 * d2.card := by
      have : ∀ v ∈ d2, F.degree v = 2 := fun v hv ↦ (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : 3 * d3.card ≤ ∑ v ∈ d3, F.degree v := by
      have : ∀ v ∈ d3, 3 ≤ F.degree v := fun v hv ↦ (Finset.mem_filter.mp hv).2
      calc 3 * d3.card = ∑ _ ∈ d3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ d3, F.degree v := Finset.sum_le_sum this
    omega
  change d3.card ≤ d1.card
  omega

/-- Every finite simple graph `H` admits an acyclic spanning forest `F ≤ H` preserving
reachability. -/
theorem exists_spanning_forest {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] :
    ∃ F : SimpleGraph α, F ≤ H ∧ F.IsAcyclic ∧
      ∀ u v : α, H.Reachable u v → F.Reachable u v := by
  classical
  -- Build a forest spanning any subset `S ⊆ H.edgeFinset`.
  have hbuild : ∀ S : Finset (Sym2 α), S ⊆ H.edgeFinset →
      ∃ F : SimpleGraph α, F ≤ H ∧ F.IsAcyclic ∧
        ∀ u v : α, s(u, v) ∈ S → F.Reachable u v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨⊥, bot_le, fun _ c hc ↦ by cases c with | nil => exact hc.ne_nil rfl | cons h _ => exact h,
        fun _ _ h ↦ by simp at h⟩
    | insert e S' heS' ih =>
      intro hsub
      obtain ⟨F, hFle, hFacyc, hFreach⟩ := ih ((Finset.subset_insert _ _).trans hsub)
      induction e using Sym2.ind with
      | _ a b =>
        have hab_H : H.Adj a b := mem_edgeFinset.mp (hsub (Finset.mem_insert_self _ _))
        by_cases hreach : F.Reachable a b
        · refine ⟨F, hFle, hFacyc, fun u v huv ↦ ?_⟩
          rcases Finset.mem_insert.mp huv with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach
            · exact hreach.symm
          · exact hFreach u v hmem
        · -- Add edge `s(a, b)` to `F`.
          let F' : SimpleGraph α := F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
          have hFle' : F' ≤ H := by
            refine sup_le hFle ?_
            intro u v huv
            rcases huv with ⟨hmem, _⟩
            change s(u, v) ∈ ({s(a, b)} : Set (Sym2 α)) at hmem
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab_H
            · exact hab_H.symm
          have hFacyc' : F'.IsAcyclic := by
            intro v c hc
            by_cases hmem : s(a, b) ∈ c.edges
            · have hrest_in_F : ∀ {u w : α} (q : F'.Walk u w), s(a, b) ∉ q.edges → F.Reachable u w := by
                intro u w q
                induction q with
                | nil => intro _; exact Reachable.refl _
                | cons h1 r ihr =>
                  rename_i p1 p2 p3
                  intro hq
                  rw [Walk.edges_cons, List.mem_cons, not_or] at hq
                  have h1F : F.Adj p1 p2 := by
                    rcases h1 with hF | ⟨hmem1, _⟩
                    · exact hF
                    · change s(p1, p2) ∈ ({s(a, b)} : Set (Sym2 α)) at hmem1
                      exact absurd (Set.mem_singleton_iff.mp hmem1).symm hq.1
                  exact (Adj.reachable h1F).trans (ihr hq.2)
              have hsplit : ∀ {u w : α} (p : F'.Walk u w),
                  p.edges.Nodup → s(a, b) ∈ p.edges →
                  (F.Reachable u a ∧ F.Reachable b w) ∨ (F.Reachable u b ∧ F.Reachable a w) := by
                intro u w p
                induction p with
                | nil => intro _ h; simp at h
                | cons hadj rest ihp =>
                  rename_i x y z
                  intro hnd hm
                  rw [Walk.edges_cons, List.nodup_cons] at hnd
                  rw [Walk.edges_cons, List.mem_cons] at hm
                  rcases hm with heq | hm'
                  · have hr := hrest_in_F rest (heq ▸ hnd.1)
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inl ⟨Reachable.refl _, hr⟩
                    · exact Or.inr ⟨Reachable.refl _, hr⟩
                  · have hxyF : F.Adj x y := by
                      rcases hadj with hF | ⟨hmem1, _⟩
                      · exact hF
                      · exfalso
                        change s(x, y) ∈ ({s(a, b)} : Set (Sym2 α)) at hmem1
                        have : s(x, y) = s(a, b) := Set.mem_singleton_iff.mp hmem1
                        exact hnd.1 (this ▸ hm')
                    rcases ihp hnd.2 hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact Or.inl ⟨(Adj.reachable hxyF).trans h1, h2⟩
                    · exact Or.inr ⟨(Adj.reachable hxyF).trans h1, h2⟩
              rcases hsplit c hc.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hreach (h1.symm.trans h2.symm)
              · exact hreach (h2.trans h1)
            · have hlift : ∀ {u w : α} (p : F'.Walk u w), s(a, b) ∉ p.edges →
                  ∃ q : F.Walk u w, q.map (Hom.ofLE (le_sup_left : F ≤ F')) = p := by
                intro u w p
                induction p with
                | nil => intro _; exact ⟨Walk.nil, rfl⟩
                | cons hadj rest ihp =>
                  rename_i x y z
                  intro hnot
                  rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
                  have hF : F.Adj x y := by
                    rcases hadj with hF | ⟨hmem1, _⟩
                    · exact hF
                    · change s(x, y) ∈ ({s(a, b)} : Set (Sym2 α)) at hmem1
                      exact absurd (Set.mem_singleton_iff.mp hmem1).symm hnot.1
                  obtain ⟨q, hq⟩ := ihp hnot.2
                  exact ⟨Walk.cons hF q, by simp [hq]⟩
              obtain ⟨q, hq⟩ := hlift c hmem
              have hqc : q.IsCycle := by
                have hmap := hc
                rw [← hq] at hmap
                exact Walk.IsCycle.of_map hmap
              exact hFacyc q hqc
          refine ⟨F', hFle', hFacyc', fun u v huv ↦ ?_⟩
          rcases Finset.mem_insert.mp huv with heq | hmem
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Adj.reachable (Or.inr ⟨Set.mem_singleton _, hab_H.ne⟩)
            · exact (Adj.reachable (Or.inr ⟨Set.mem_singleton _, hab_H.ne⟩)).symm
          · exact (hFreach u v hmem).mono le_sup_left
  obtain ⟨F, hFle, hFacyc, hFedge⟩ := hbuild H.edgeFinset Subset.rfl
  refine ⟨F, hFle, hFacyc, fun u v huv ↦ ?_⟩
  obtain ⟨w⟩ := huv
  induction w with
  | nil => exact Reachable.refl _
  | cons hadj _ ih =>
    exact (hFedge _ _ (mem_edgeFinset.mpr hadj)).trans ih

end ForestAndSpanning

section PortSplitting

/-- Result of splitting a walk `H.Walk a b` at the first port after `a`. -/
structure PortSplit {α : Type*} (H : SimpleGraph α) (ports : Finset α) (a b : α) where
  mid : α
  hmid : mid ∈ ports
  pre : H.Walk a mid
  suf : H.Walk mid b

/-- Given a walk `w : H.Walk a b` with `b ∈ ports`, splits `w` at the first vertex after `a`
that belongs to `ports` (returning `a` with `nil` if `w = nil`). -/
def takeToNextPort {α : Type*} [DecidableEq α] {H : SimpleGraph α} (ports : Finset α) :
    ∀ {a b : α}, H.Walk a b → b ∈ ports → PortSplit H ports a b
  | a, _, .nil, hb => ⟨a, hb, .nil, .nil⟩
  | _, _, .cons (v := x) hadj rest, hb =>
      if hx : x ∈ ports then
        ⟨x, hx, Walk.cons hadj Walk.nil, rest⟩
      else
        let res := takeToNextPort ports rest hb
        ⟨res.mid, res.hmid, Walk.cons hadj res.pre, res.suf⟩

lemma takeToNextPort_cons_pos {α : Type*} [DecidableEq α] {H : SimpleGraph α} (ports : Finset α)
    {a x b : α} (hadj : H.Adj a x) (rest : H.Walk x b) (hb : b ∈ ports) (hx : x ∈ ports) :
    takeToNextPort ports (Walk.cons hadj rest) hb = ⟨x, hx, Walk.cons hadj Walk.nil, rest⟩ := by
  simp [takeToNextPort, hx]

lemma takeToNextPort_cons_neg {α : Type*} [DecidableEq α] {H : SimpleGraph α} (ports : Finset α)
    {a x b : α} (hadj : H.Adj a x) (rest : H.Walk x b) (hb : b ∈ ports) (hx : x ∉ ports) :
    takeToNextPort ports (Walk.cons hadj rest) hb =
      ⟨(takeToNextPort ports rest hb).mid, (takeToNextPort ports rest hb).hmid,
        Walk.cons hadj (takeToNextPort ports rest hb).pre, (takeToNextPort ports rest hb).suf⟩ := by
  simp [takeToNextPort, hx]

lemma takeToNextPort_append {α : Type*} [DecidableEq α] {H : SimpleGraph α} (ports : Finset α)
    {a b : α} (w : H.Walk a b) (hb : b ∈ ports) :
    (takeToNextPort ports w hb).pre.append (takeToNextPort ports w hb).suf = w := by
  induction w with
  | nil => rfl
  | cons hadj rest ih =>
    rename_i u x v
    by_cases hx : x ∈ ports
    · rw [takeToNextPort_cons_pos ports hadj rest hb hx]; rfl
    · rw [takeToNextPort_cons_neg ports hadj rest hb hx]
      simp only [Walk.cons_append]
      exact congrArg (Walk.cons hadj) (ih hb)

lemma takeToNextPort_fst_internal {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    (ports : Finset α) {a b : α} (w : H.Walk a b) (hb : b ∈ ports) :
    ∀ u ∈ (takeToNextPort ports w hb).pre.support,
      u ∈ ports → u = a ∨ u = (takeToNextPort ports w hb).mid := by
  induction w with
  | nil =>
    intro u hu _
    simp [takeToNextPort] at hu
    exact Or.inl hu
  | cons hadj rest ih =>
    rename_i u₀ x v
    by_cases hx : x ∈ ports
    · rw [takeToNextPort_cons_pos ports hadj rest hb hx]
      intro u hu _
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      exact hu
    · rw [takeToNextPort_cons_neg ports hadj rest hb hx]
      intro u hu huP
      simp only [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact Or.inl rfl
      · rcases ih hb u hu' huP with rfl | hEq
        · exact absurd huP hx
        · exact Or.inr hEq

lemma takeToNextPort_snd_length_lt {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    (ports : Finset α) {a b : α} (w : H.Walk a b) (hb : b ∈ ports) (hne : 0 < w.length) :
    (takeToNextPort ports w hb).suf.length < w.length := by
  cases w with
  | nil => simp at hne
  | cons hadj rest =>
    rename_i x
    by_cases hx : x ∈ ports
    · rw [takeToNextPort_cons_pos ports hadj rest hb hx]
      simp only [Walk.length_cons]; omega
    · rw [takeToNextPort_cons_neg ports hadj rest hb hx]
      have hle : (takeToNextPort ports rest hb).suf.length ≤ rest.length := by
        have happ := takeToNextPort_append ports rest hb
        have hlen := congrArg Walk.length happ
        rw [Walk.length_append] at hlen
        omega
      simp only [Walk.length_cons]
      omega

lemma takeToNextPort_fst_length_pos {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    (ports : Finset α) {a b : α} (w : H.Walk a b) (hb : b ∈ ports) (hne : 0 < w.length) :
    0 < (takeToNextPort ports w hb).pre.length := by
  cases w with
  | nil => simp at hne
  | cons hadj rest =>
    rename_i x
    by_cases hx : x ∈ ports
    · rw [takeToNextPort_cons_pos ports hadj rest hb hx]; simp
    · rw [takeToNextPort_cons_neg ports hadj rest hb hx]; simp

/-- A port-to-port segment of a walk in `H` between two ports in `ports`. -/
structure PortSegment {α : Type*} (H : SimpleGraph α) (ports : Finset α) where
  u : α
  v : α
  hu : u ∈ ports
  hv : v ∈ ports
  walk : H.Walk u v

/-- Splits a walk `w : H.Walk a b` (with `a, b ∈ ports`) into a list of maximal port-to-port
segments with no internal vertices in `ports`. -/
def splitWalkAtPorts {α : Type*} [DecidableEq α] {H : SimpleGraph α} (ports : Finset α) :
    ∀ {a b : α}, H.Walk a b → a ∈ ports → b ∈ ports → List (PortSegment H ports)
  | _, _, .nil, _, _ => []
  | a, b, .cons hadj rest, ha, hb =>
      let res := takeToNextPort ports (Walk.cons hadj rest) hb
      ⟨a, res.mid, ha, res.hmid, res.pre⟩ :: splitWalkAtPorts ports res.suf res.hmid hb
termination_by _ _ w _ _ => w.length
decreasing_by
  exact takeToNextPort_snd_length_lt ports (Walk.cons hadj rest) hb (by simp)

lemma splitWalkAtPorts_edges {α : Type*} [DecidableEq α] {H : SimpleGraph α} (ports : Finset α)
    {a b : α} (w : H.Walk a b) (ha : a ∈ ports) (hb : b ∈ ports) :
    (splitWalkAtPorts ports w ha hb).flatMap (fun seg ↦ seg.walk.edges) = w.edges := by
  induction hlen : w.length using Nat.strong_induction_on generalizing a w with
  | h k ih =>
    cases w with
    | nil => simp [splitWalkAtPorts]
    | cons hadj rest =>
      rw [splitWalkAtPorts]
      simp only [List.flatMap_cons]
      have hlt : (takeToNextPort ports (Walk.cons hadj rest) hb).suf.length < k := by
        rw [← hlen]
        exact takeToNextPort_snd_length_lt ports (Walk.cons hadj rest) hb (by simp)
      rw [ih _ hlt _ _ rfl, ← Walk.edges_append, takeToNextPort_append]

lemma splitWalkAtPorts_mem_spec {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    (ports : Finset α) {a b : α} (w : H.Walk a b) (ha : a ∈ ports) (hb : b ∈ ports)
    (hw : w.IsPath) :
    ∀ seg ∈ splitWalkAtPorts ports w ha hb,
      seg.walk.IsPath ∧
      seg.u ≠ seg.v ∧
      (∀ x ∈ seg.walk.support, x ∈ ports → x = seg.u ∨ x = seg.v) ∧
      ∃ (w_pre : H.Walk a seg.u) (w_suf : H.Walk seg.v b),
        w = (w_pre.append seg.walk).append w_suf := by
  induction hlen : w.length using Nat.strong_induction_on generalizing a w with
  | h k ih =>
    cases w with
    | nil => simp [splitWalkAtPorts]
    | cons hadj rest =>
      intro seg hseg
      rw [splitWalkAtPorts] at hseg
      set res := takeToNextPort ports (Walk.cons hadj rest) hb
      have happ : res.pre.append res.suf = Walk.cons hadj rest :=
        takeToNextPort_append ports (Walk.cons hadj rest) hb
      have hw' : (res.pre.append res.suf).IsPath := happ.symm ▸ hw
      have hp1 : res.pre.IsPath := Walk.IsPath.of_append_left hw'
      have hp2 : res.suf.IsPath := Walk.IsPath.of_append_right hw'
      rcases List.mem_cons.mp hseg with rfl | hseg'
      · refine ⟨hp1, ?_, takeToNextPort_fst_internal ports (Walk.cons hadj rest) hb,
          Walk.nil, res.suf, ?_⟩
        · intro hEq
          have hpos := takeToNextPort_fst_length_pos ports (Walk.cons hadj rest) hb (by simp)
          have hne_end : ∀ {u v : α} (p : H.Walk u v), p.IsPath → 0 < p.length → u ≠ v := by
            intro u v p hp hlen hEq'
            subst hEq'
            cases p with
            | nil => simp at hlen
            | cons h' r' =>
              have hnd := hp.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (Walk.end_mem_support r')
          exact hne_end res.pre hp1 hpos hEq
        · simp [happ]
      · have hlt : res.suf.length < k := by
          rw [← hlen]
          exact takeToNextPort_snd_length_lt ports (Walk.cons hadj rest) hb (by simp)
        obtain ⟨hsp, hne, hint, w_pre, w_suf, hEq⟩ := ih _ hlt res.suf res.hmid hp2 rfl seg hseg'
        refine ⟨hsp, hne, hint, res.pre.append w_pre, w_suf, ?_⟩
        rw [← happ, hEq]
        simp [Walk.append_assoc]

/-- Chaining property of `splitWalkAtPorts`: endpoints match consecutively from `a` to `b`. -/
def IsPortSegChain {α : Type*} {H : SimpleGraph α} {ports : Finset α} :
    α → α → List (PortSegment H ports) → Prop
  | a, b, [] => a = b
  | a, b, seg :: rest => seg.u = a ∧ IsPortSegChain seg.v b rest

lemma splitWalkAtPorts_chain {α : Type*} [DecidableEq α] {H : SimpleGraph α} (ports : Finset α)
    {a b : α} (w : H.Walk a b) (ha : a ∈ ports) (hb : b ∈ ports) :
    IsPortSegChain a b (splitWalkAtPorts ports w ha hb) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing a w with
  | h k ih =>
    cases w with
    | nil => simp [splitWalkAtPorts, IsPortSegChain]
    | cons hadj rest =>
      rw [splitWalkAtPorts]
      refine ⟨rfl, ?_⟩
      have hlt : (takeToNextPort ports (Walk.cons hadj rest) hb).suf.length < k := by
        rw [← hlen]
        exact takeToNextPort_snd_length_lt ports (Walk.cons hadj rest) hb (by simp)
      exact ih _ hlt _ _ rfl

/-- In any simple graph where every non-port vertex has degree `≤ 2`, two port-to-port simple
paths with no internal ports that share an oriented step `x → y` have identical suffixes from `y`. -/
lemma suffix_eq_of_deg_le_two {α : Type*} [Fintype α] [DecidableEq α]
    {F : SimpleGraph α} [DecidableRel F.Adj] {ports : Finset α}
    (hdeg : ∀ v : α, v ∉ ports → F.degree v ≤ 2) :
    ∀ {prev u b₁ b₂ : α} (p₁ : F.Walk u b₁) (p₂ : F.Walk u b₂),
      F.Adj prev u →
      prev ∉ p₁.support → prev ∉ p₂.support →
      p₁.IsPath → p₂.IsPath →
      b₁ ∈ ports → b₂ ∈ ports →
      (∀ x ∈ p₁.support, x ∈ ports → x = u ∨ x = b₁) →
      (∀ x ∈ p₂.support, x ∈ ports → x = u ∨ x = b₂) →
      (u ∉ ports ∨ (p₁.Nil ∧ p₂.Nil)) →
      b₁ = b₂ ∧ p₁.edges = p₂.edges := by
  intro prev u b₁ b₂ p₁
  induction p₁ generalizing prev b₂ with
  | nil =>
    intro p₂ _ _ _ _ _ hb₁ hb₂ _ _ hcond
    rcases hcond with hnotP | ⟨_, hp2nil⟩
    · exact absurd hb₁ hnotP
    · cases hp2nil
      exact ⟨rfl, rfl⟩
  | cons hadj₁ rest₁ ih =>
    rename_i u' y₁ b₁'
    intro p₂ hadj_prev hprev₁ hprev₂ hp₁ hp₂ hb₁ hb₂ hint₁ hint₂ hcond
    have hu_notP : u' ∉ ports := by
      rcases hcond with h | ⟨hnil, _⟩
      · exact h
      · cases hnil
    cases p₂ with
    | nil => exact absurd hb₂ hu_notP
    | cons hadj₂ rest₂ =>
      rename_i y₂
      have hy₁_ne : y₁ ≠ prev := fun h ↦ hprev₁ (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support _))
      have hy₂_ne : y₂ ≠ prev := fun h ↦ hprev₂ (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support _))
      have hy_eq : y₁ = y₂ := by
        by_contra hne
        have hsub : ({prev, y₁, y₂} : Finset α) ⊆ F.neighborFinset u' := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact hadj_prev.symm
          · exact hadj₁
          · exact hadj₂
        have hcard3 : ({prev, y₁, y₂} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne]
          · simp [hy₁_ne.symm, hy₂_ne.symm]
        have hle2 := hdeg u' hu_notP
        have hge3 : 3 ≤ F.degree u' := by
          rw [SimpleGraph.degree, ← hcard3]
          exact Finset.card_le_card hsub
        omega
      subst hy_eq
      have hu_not_rest₁ : u' ∉ rest₁.support := ((Walk.cons_isPath_iff hadj₁ rest₁).mp hp₁).2
      have hu_not_rest₂ : u' ∉ rest₂.support := ((Walk.cons_isPath_iff hadj₂ rest₂).mp hp₂).2
      have hcond' : y₁ ∉ ports ∨ (rest₁.Nil ∧ rest₂.Nil) := by
        by_cases hyP : y₁ ∈ ports
        · right
          have hy_b₁ : y₁ = b₁' := by
            rcases hint₁ y₁ (by simp) hyP with hEq | hEq
            · exact absurd hEq hadj₁.ne.symm
            · exact hEq
          have hy_b₂ : y₁ = b₂ := by
            rcases hint₂ y₁ (by simp) hyP with hEq | hEq
            · exact absurd hEq hadj₂.ne.symm
            · exact hEq
          constructor
          · cases hr : rest₁ with
            | nil => exact Walk.Nil.nil
            | cons h' r' =>
              have hnd := hp₁.of_cons.support_nodup
              rw [hr, Walk.support_cons, List.nodup_cons] at hnd
              exact absurd (hy_b₁ ▸ Walk.end_mem_support r') hnd.1
          · cases hr : rest₂ with
            | nil => exact Walk.Nil.nil
            | cons h' r' =>
              have hnd := hp₂.of_cons.support_nodup
              rw [hr, Walk.support_cons, List.nodup_cons] at hnd
              exact absurd (hy_b₂ ▸ Walk.end_mem_support r') hnd.1
        · exact Or.inl hyP
      have hint₁' : ∀ x ∈ rest₁.support, x ∈ ports → x = y₁ ∨ x = b₁' := by
        intro x hx hxP
        rcases hint₁ x (by simp [hx]) hxP with rfl | hEq
        · exact absurd hx hu_not_rest₁
        · exact Or.inr hEq
      have hint₂' : ∀ x ∈ rest₂.support, x ∈ ports → x = y₁ ∨ x = b₂ := by
        intro x hx hxP
        rcases hint₂ x (by simp [hx]) hxP with rfl | hEq
        · exact absurd hx hu_not_rest₂
        · exact Or.inr hEq
      obtain ⟨hb_eq, hedges_eq⟩ := ih rest₂ hadj₁ hu_not_rest₁ hu_not_rest₂
        hp₁.of_cons hp₂.of_cons hb₁ hb₂ hint₁' hint₂' hcond'
      exact ⟨hb_eq, by simp [hedges_eq]⟩

/-- Splitting a walk at an edge `e ∈ p.edges` into `p_pre ++ [edge(x, y)] ++ p_suf`. -/
lemma walk_split_at_edge {α : Type*} {F : SimpleGraph α} {a b : α}
    (p : F.Walk a b) {e : Sym2 α} (he : e ∈ p.edges) :
    ∃ (x y : α) (hadj : F.Adj x y) (p_pre : F.Walk a x) (p_suf : F.Walk y b),
      e = s(x, y) ∧ p = p_pre.append (Walk.cons hadj p_suf) := by
  induction p with
  | nil => simp at he
  | cons hadj rest ih =>
    rename_i u v w
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨u, v, hadj, Walk.nil, rest, rfl, rfl⟩
    · obtain ⟨x, y, hxy, p_pre, p_suf, heq, hwalk⟩ := ih he'
      exact ⟨x, y, hxy, Walk.cons hadj p_pre, p_suf, heq, by simp [hwalk]⟩

/-- Two port-to-port simple paths in a graph with non-port degree `≤ 2` that share an edge have
the exact same edge set and unordered port endpoints. -/
theorem portPath_eq_of_shared_edge_deg_le_two {α : Type*} [Fintype α] [DecidableEq α]
    {F : SimpleGraph α} [DecidableRel F.Adj] {ports : Finset α}
    (hdeg : ∀ v : α, v ∉ ports → F.degree v ≤ 2)
    {a₁ b₁ a₂ b₂ : α} (p₁ : F.Walk a₁ b₁) (p₂ : F.Walk a₂ b₂)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (ha₁ : a₁ ∈ ports) (hb₁ : b₁ ∈ ports) (ha₂ : a₂ ∈ ports) (hb₂ : b₂ ∈ ports)
    (hint₁ : ∀ x ∈ p₁.support, x ∈ ports → x = a₁ ∨ x = b₁)
    (hint₂ : ∀ x ∈ p₂.support, x ∈ ports → x = a₂ ∨ x = b₂)
    {e : Sym2 α} (he₁ : e ∈ p₁.edges) (he₂ : e ∈ p₂.edges) :
    s(a₁, b₁) = s(a₂, b₂) ∧ p₁.edges.toFinset = p₂.edges.toFinset := by
  -- Helper assuming both paths traverse the shared edge in the same direction `x → y`.
  have hdir : ∀ {a₂ b₂ : α} (q₂ : F.Walk a₂ b₂),
      q₂.IsPath → a₂ ∈ ports → b₂ ∈ ports →
      (∀ x ∈ q₂.support, x ∈ ports → x = a₂ ∨ x = b₂) →
      ∀ {x y : α} (hadj : F.Adj x y)
        (pre₁ : F.Walk a₁ x) (suf₁ : F.Walk y b₁)
        (pre₂ : F.Walk a₂ x) (suf₂ : F.Walk y b₂),
        p₁ = pre₁.append (Walk.cons hadj suf₁) →
        q₂ = pre₂.append (Walk.cons hadj suf₂) →
        a₁ = a₂ ∧ b₁ = b₂ ∧ p₁.edges.toFinset = q₂.edges.toFinset := by
    intro a₂ b₂ q₂ hq₂ ha₂ hb₂ hint₂' x y hadj pre₁ suf₁ pre₂ suf₂ h1 h2
    have hnd₁ := hp₁.support_nodup
    have hnd₂ := hq₂.support_nodup
    have hsuf₁_p : suf₁.IsPath := (Walk.IsPath.of_append_right (h1 ▸ hp₁)).of_cons
    have hsuf₂_p : suf₂.IsPath := (Walk.IsPath.of_append_right (h2 ▸ hq₂)).of_cons
    have hpre₁_p : pre₁.reverse.IsPath := (Walk.IsPath.of_append_left (h1 ▸ hp₁)).reverse
    have hpre₂_p : pre₂.reverse.IsPath := (Walk.IsPath.of_append_left (h2 ▸ hq₂)).reverse
    have hx_not_suf₁ : x ∉ suf₁.support :=
      ((Walk.cons_isPath_iff hadj suf₁).mp (Walk.IsPath.of_append_right (h1 ▸ hp₁))).2
    have hx_not_suf₂ : x ∉ suf₂.support :=
      ((Walk.cons_isPath_iff hadj suf₂).mp (Walk.IsPath.of_append_right (h2 ▸ hq₂))).2
    have hy_not_pre₁ : y ∉ pre₁.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      intro hy
      have hsup := congrArg Walk.support h1
      rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hsup
      rw [hsup] at hnd₁
      have hdisj := (List.nodup_append.mp hnd₁).2.2
      exact hdisj y hy y (Walk.start_mem_support suf₁) rfl
    have hy_not_pre₂ : y ∉ pre₂.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      intro hy
      have hsup := congrArg Walk.support h2
      rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hsup
      rw [hsup] at hnd₂
      have hdisj := (List.nodup_append.mp hnd₂).2.2
      exact hdisj y hy y (Walk.start_mem_support suf₂) rfl
    have hsuf_cond : y ∉ ports ∨ (suf₁.Nil ∧ suf₂.Nil) := by
      by_cases hyP : y ∈ ports
      · right
        have hy_b₁ : y = b₁ := by
          have hy_sup : y ∈ p₁.support := by
            rw [h1, Walk.support_append]; exact List.mem_append_right _ (by simp)
          rcases hint₁ y hy_sup hyP with rfl | hEq
          · exfalso; exact hy_not_pre₁ (by rw [Walk.support_reverse, List.mem_reverse]; exact Walk.start_mem_support pre₁)
          · exact hEq
        have hy_b₂ : y = b₂ := by
          have hy_sup : y ∈ q₂.support := by
            rw [h2, Walk.support_append]; exact List.mem_append_right _ (by simp)
          rcases hint₂' y hy_sup hyP with rfl | hEq
          · exfalso; exact hy_not_pre₂ (by rw [Walk.support_reverse, List.mem_reverse]; exact Walk.start_mem_support pre₂)
          · exact hEq
        constructor
        · cases hs : suf₁ with
          | nil => exact Walk.Nil.nil
          | cons h' r' =>
            have hnd := hsuf₁_p.support_nodup
            rw [hs, Walk.support_cons, List.nodup_cons] at hnd
            exact absurd (hy_b₁ ▸ Walk.end_mem_support r') hnd.1
        · cases hs : suf₂ with
          | nil => exact Walk.Nil.nil
          | cons h' r' =>
            have hnd := hsuf₂_p.support_nodup
            rw [hs, Walk.support_cons, List.nodup_cons] at hnd
            exact absurd (hy_b₂ ▸ Walk.end_mem_support r') hnd.1
      · exact Or.inl hyP
    have hpre_cond : x ∉ ports ∨ (pre₁.reverse.Nil ∧ pre₂.reverse.Nil) := by
      by_cases hxP : x ∈ ports
      · right
        have hx_a₁ : x = a₁ := by
          have hx_sup : x ∈ p₁.support := by
            rw [h1, Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support pre₁)
          rcases hint₁ x hx_sup hxP with hEq | rfl
          · exact hEq
          · exfalso; exact hx_not_suf₁ (Walk.end_mem_support suf₁)
        have hx_a₂ : x = a₂ := by
          have hx_sup : x ∈ q₂.support := by
            rw [h2, Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support pre₂)
          rcases hint₂' x hx_sup hxP with hEq | rfl
          · exact hEq
          · exfalso; exact hx_not_suf₂ (Walk.end_mem_support suf₂)
        constructor
        · cases hs : pre₁.reverse with
          | nil => exact Walk.Nil.nil
          | cons h' r' =>
            have hnd := hpre₁_p.support_nodup
            rw [hs, Walk.support_cons, List.nodup_cons] at hnd
            exact absurd (hx_a₁ ▸ Walk.end_mem_support r') hnd.1
        · cases hs : pre₂.reverse with
          | nil => exact Walk.Nil.nil
          | cons h' r' =>
            have hnd := hpre₂_p.support_nodup
            rw [hs, Walk.support_cons, List.nodup_cons] at hnd
            exact absurd (hx_a₂ ▸ Walk.end_mem_support r') hnd.1
      · exact Or.inl hxP
    have hsuf_int₁ : ∀ z ∈ suf₁.support, z ∈ ports → z = y ∨ z = b₁ := by
      intro z hz hzP
      have hz_sup : z ∈ p₁.support := by
        rw [h1, Walk.support_append]; exact List.mem_append_right _ (by simp [hz])
      rcases hint₁ z hz_sup hzP with hEq | hEq
      · exfalso
        have hsup := congrArg Walk.support h1
        rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hsup
        rw [hsup] at hnd₁
        exact (List.nodup_append.mp hnd₁).2.2 z (hEq ▸ Walk.start_mem_support pre₁) z hz rfl
      · exact Or.inr hEq
    have hsuf_int₂ : ∀ z ∈ suf₂.support, z ∈ ports → z = y ∨ z = b₂ := by
      intro z hz hzP
      have hz_sup : z ∈ q₂.support := by
        rw [h2, Walk.support_append]; exact List.mem_append_right _ (by simp [hz])
      rcases hint₂' z hz_sup hzP with hEq | hEq
      · exfalso
        have hsup := congrArg Walk.support h2
        rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hsup
        rw [hsup] at hnd₂
        exact (List.nodup_append.mp hnd₂).2.2 z (hEq ▸ Walk.start_mem_support pre₂) z hz rfl
      · exact Or.inr hEq
    have hpre_int₁ : ∀ z ∈ pre₁.reverse.support, z ∈ ports → z = x ∨ z = a₁ := by
      intro z hz hzP
      rw [Walk.support_reverse, List.mem_reverse] at hz
      have hz_sup : z ∈ p₁.support := by
        rw [h1, Walk.support_append]; exact List.mem_append_left _ hz
      rcases hint₁ z hz_sup hzP with hEq | hEq
      · exact Or.inr hEq
      · exfalso
        have hsup := congrArg Walk.support h1
        rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hsup
        rw [hsup] at hnd₁
        exact (List.nodup_append.mp hnd₁).2.2 z hz z (hEq ▸ Walk.end_mem_support suf₁) rfl
    have hpre_int₂ : ∀ z ∈ pre₂.reverse.support, z ∈ ports → z = x ∨ z = a₂ := by
      intro z hz hzP
      rw [Walk.support_reverse, List.mem_reverse] at hz
      have hz_sup : z ∈ q₂.support := by
        rw [h2, Walk.support_append]; exact List.mem_append_left _ hz
      rcases hint₂' z hz_sup hzP with hEq | hEq
      · exact Or.inr hEq
      · exfalso
        have hsup := congrArg Walk.support h2
        rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hsup
        rw [hsup] at hnd₂
        exact (List.nodup_append.mp hnd₂).2.2 z hz z (hEq ▸ Walk.end_mem_support suf₂) rfl
    obtain ⟨hb_eq, hsuf_eq⟩ := suffix_eq_of_deg_le_two hdeg suf₁ suf₂ hadj
      hx_not_suf₁ hx_not_suf₂ hsuf₁_p hsuf₂_p hb₁ hb₂ hsuf_int₁ hsuf_int₂ hsuf_cond
    obtain ⟨ha_eq, hpre_eq⟩ := suffix_eq_of_deg_le_two hdeg pre₁.reverse pre₂.reverse hadj.symm
      hy_not_pre₁ hy_not_pre₂ hpre₁_p hpre₂_p ha₁ ha₂ hpre_int₁ hpre_int₂ hpre_cond
    refine ⟨ha_eq, hb_eq, ?_⟩
    rw [h1, h2, Walk.edges_append, Walk.edges_append, Walk.edges_cons, Walk.edges_cons]
    have hpre_fin : pre₁.edges.toFinset = pre₂.edges.toFinset := by
      have h1' : pre₁.reverse.edges.toFinset = pre₂.reverse.edges.toFinset := by rw [hpre_eq]
      simpa [Walk.edges_reverse] using h1'
    ext z
    simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
      hpre_fin, hsuf_eq]
  obtain ⟨x₁, y₁, hxy₁, pre₁, suf₁, rfl, hp1_eq⟩ := walk_split_at_edge p₁ he₁
  obtain ⟨x₂, y₂, hxy₂, pre₂, suf₂, heq, hp2_eq⟩ := walk_split_at_edge p₂ he₂
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl, hfin⟩ := hdir p₂ hp₂ ha₂ hb₂ hint₂ hxy₁ pre₁ suf₁ pre₂ suf₂ hp1_eq hp2_eq
    exact ⟨rfl, hfin⟩
  · have hp2_rev_eq : p₂.reverse = suf₂.reverse.append (Walk.cons hxy₁ pre₂.reverse) := by
      have h1 : (Walk.cons hxy₂ suf₂).reverse = suf₂.reverse.append (Walk.cons hxy₁ Walk.nil) := by
        rw [Walk.reverse_cons]
      rw [hp2_eq, Walk.reverse_append, h1, ← Walk.append_assoc]
      rfl
    have hint₂_rev : ∀ x ∈ p₂.reverse.support, x ∈ ports → x = b₂ ∨ x = a₂ := by
      intro x hx hxP
      rw [Walk.support_reverse, List.mem_reverse] at hx
      exact (hint₂ x hx hxP).symm
    obtain ⟨rfl, rfl, hfin⟩ := hdir p₂.reverse hp₂.reverse hb₂ ha₂ hint₂_rev hxy₁
      pre₁ suf₁ suf₂.reverse pre₂.reverse hp1_eq hp2_rev_eq
    refine ⟨Sym2.eq_swap, ?_⟩
    simpa [Walk.edges_reverse] using hfin

end PortSplitting


namespace TruthMines.Results.ShapleyPoSLogLog

section CompressedNetworkConstruction

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- Reversed-orientation counterpart of `nash_subpath_posEdges_eq`: if `wi_mid` connects `x₁` to
`y₁` along `σ i` and `wj_mid` connects `y₂` to `x₂` along `σ j` with `zeroProj G x₁ = zeroProj G x₂`
and `zeroProj G y₁ = zeroProj G y₂`, they use the exact same positive-cost edges. -/
lemma nash_subpath_posEdges_eq_rev {G : ShapleyNetworkGame V Player} {σ : G.Profile}
    (hNash : G.IsPureNash σ) {i j : Player}
    {x₁ x₂ y₁ y₂ : V}
    {wi_pre : G.graph.Walk (G.src i) x₁} {wi_mid : G.graph.Walk x₁ y₁}
    {wi_suf : G.graph.Walk y₁ (G.dst i)}
    {wj_pre : G.graph.Walk (G.src j) y₂} {wj_mid : G.graph.Walk y₂ x₂}
    {wj_suf : G.graph.Walk x₂ (G.dst j)}
    (hi_eq : (σ i).1 = (wi_pre.append wi_mid).append wi_suf)
    (hj_eq : (σ j).1 = (wj_pre.append wj_mid).append wj_suf)
    (h1 : zeroProj G x₁ = zeroProj G x₂) (h2 : zeroProj G y₁ = zeroProj G y₂) :
    ∀ e ∈ posEdges G, e ∈ wi_mid.edges ↔ e ∈ wj_mid.edges := by
  classical
  have hswap :
      ∀ {i j : Player} {x₁ x₂ y₁ y₂ : V}
        {wi_pre : G.graph.Walk (G.src i) x₁} {wi_mid : G.graph.Walk x₁ y₁}
        {wi_suf : G.graph.Walk y₁ (G.dst i)}
        {wj_pre : G.graph.Walk (G.src j) y₂} {wj_mid : G.graph.Walk y₂ x₂}
        {wj_suf : G.graph.Walk x₂ (G.dst j)},
        (σ i).1 = (wi_pre.append wi_mid).append wi_suf →
        (σ j).1 = (wj_pre.append wj_mid).append wj_suf →
        zeroProj G x₁ = zeroProj G x₂ → zeroProj G y₁ = zeroProj G y₂ →
        ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ wi_mid.edges ∧ e ∉ wj_mid.edges),
          G.cost e / (G.edgeLoad σ e : ℝ) ≤
        ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ wj_mid.edges ∧ e ∉ wi_mid.edges),
          G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    intro i j x₁ x₂ y₁ y₂ wi_pre wi_mid wi_suf wj_pre wj_mid wj_suf hi hj h1 h2
    let w' : G.graph.Walk (G.src i) (G.dst i) :=
      (wi_pre.append ((zeroWalk G h1).append (wj_mid.reverse.append (zeroWalk G h2.symm)))).append
        wi_suf
    have hineq := nash_swap_ineq hNash i w'
    have hnodup_i : (σ i).1.edges.Nodup := (σ i).2.edges_nodup
    rw [hi, Walk.edges_append, Walk.edges_append] at hnodup_i
    have hdisj_pre : ∀ e ∈ wi_pre.edges, e ∉ wi_mid.edges := fun e he1 he2 ↦
      (List.nodup_append.mp (List.nodup_append.mp hnodup_i).1).2.2 e he1 e he2 rfl
    have hdisj_suf : ∀ e ∈ wi_mid.edges, e ∉ wi_suf.edges := fun e he1 he2 ↦
      (List.nodup_append.mp hnodup_i).2.2 e (List.mem_append_right _ he1) e he2 rfl
    have hLsub : (posEdges G).filter (fun e ↦ e ∈ wi_mid.edges ∧ e ∉ wj_mid.edges) ⊆
        (posEdges G).filter (fun e ↦ e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ w'.edges) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_pos, he_wi, he_not_wj⟩
      refine Finset.mem_filter.mpr ⟨he_pos, ?_, ?_⟩
      · rw [G.mem_pathEdgeFinset, hi, Walk.edges_append, Walk.edges_append]; simp [he_wi]
      · simp only [w', Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse,
          not_or]
        refine ⟨⟨fun h ↦ hdisj_pre e h he_wi, fun h ↦ ?_, he_not_wj, fun h ↦ ?_⟩,
          fun h ↦ hdisj_suf e he_wi h⟩
        · exact ne_of_gt ((mem_posEdges G e).mp he_pos).2 (zeroWalk_cost_zero G h1 e h)
        · exact ne_of_gt ((mem_posEdges G e).mp he_pos).2 (zeroWalk_cost_zero G h2.symm e h)
    have hRsub : (posEdges G).filter (fun e ↦ e ∈ w'.edges ∧ e ∉ G.pathEdgeFinset (σ i)) ⊆
        (posEdges G).filter (fun e ↦ e ∈ wj_mid.edges ∧ e ∉ wi_mid.edges) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_pos, he_w', he_notσ⟩
      have he_not_wi : e ∉ wi_mid.edges := fun h ↦ he_notσ (by
        rw [G.mem_pathEdgeFinset, hi, Walk.edges_append, Walk.edges_append]; simp [h])
      refine Finset.mem_filter.mpr ⟨he_pos, ?_, he_not_wi⟩
      simp only [w', Walk.edges_append, Walk.edges_reverse, List.mem_append,
        List.mem_reverse] at he_w'
      rcases he_w' with (hpre | hzw1 | hwj | hzw2) | hsuf
      · exfalso; apply he_notσ
        rw [G.mem_pathEdgeFinset, hi, Walk.edges_append, Walk.edges_append]; simp [hpre]
      · exfalso; exact ne_of_gt ((mem_posEdges G e).mp he_pos).2 (zeroWalk_cost_zero G h1 e hzw1)
      · exact hwj
      · exfalso; exact ne_of_gt ((mem_posEdges G e).mp he_pos).2
          (zeroWalk_cost_zero G h2.symm e hzw2)
      · exfalso; apply he_notσ
        rw [G.mem_pathEdgeFinset, hi, Walk.edges_append, Walk.edges_append]; simp [hsuf]
    calc ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ wi_mid.edges ∧ e ∉ wj_mid.edges),
            G.cost e / (G.edgeLoad σ e : ℝ)
        ≤ ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ G.pathEdgeFinset (σ i) ∧ e ∉ w'.edges),
            G.cost e / (G.edgeLoad σ e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hLsub (fun e _ _ ↦
            div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
      _ ≤ ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ w'.edges ∧ e ∉ G.pathEdgeFinset (σ i)),
            G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := hineq
      _ ≤ ∑ e ∈ (posEdges G).filter (fun e ↦ e ∈ wj_mid.edges ∧ e ∉ wi_mid.edges),
            G.cost e / ((G.edgeLoad σ e : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hRsub (fun e _ _ ↦ by
            have := G.cost_nonneg e; positivity)
  have hAB := hswap hi_eq hj_eq h1 h2
  have hBA := hswap hj_eq hi_eq h2.symm h1.symm
  set A := (posEdges G).filter (fun e ↦ e ∈ wi_mid.edges ∧ e ∉ wj_mid.edges)
  set B := (posEdges G).filter (fun e ↦ e ∈ wj_mid.edges ∧ e ∉ wi_mid.edges)
  have hsum_le :
      (∑ e ∈ A, (G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1))) +
      (∑ e ∈ B, (G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1))) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  have hterm_pos_A : ∀ e ∈ A,
      0 < G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_pos, he_wi, _⟩
    have hc : 0 < G.cost e := ((mem_posEdges G e).mp he_pos).2
    have he_in_σ : e ∈ G.pathEdgeFinset (σ i) := by
      rw [G.mem_pathEdgeFinset, hi_eq, Walk.edges_append, Walk.edges_append]; simp [he_wi]
    have hl : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
      Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem he_in_σ)
    have hlt : G.cost e / ((G.edgeLoad σ e : ℝ) + 1) < G.cost e / (G.edgeLoad σ e : ℝ) :=
      div_lt_div_of_pos_left hc hl (by linarith)
    linarith
  have hterm_pos_B : ∀ e ∈ B,
      0 < G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_pos, he_wj, _⟩
    have hc : 0 < G.cost e := ((mem_posEdges G e).mp he_pos).2
    have he_in_σ : e ∈ G.pathEdgeFinset (σ j) := by
      rw [G.mem_pathEdgeFinset, hj_eq, Walk.edges_append, Walk.edges_append]; simp [he_wj]
    have hl : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
      Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem he_in_σ)
    have hlt : G.cost e / ((G.edgeLoad σ e : ℝ) + 1) < G.cost e / (G.edgeLoad σ e : ℝ) :=
      div_lt_div_of_pos_left hc hl (by linarith)
    linarith
  have hA_nonneg : 0 ≤ ∑ e ∈ A,
      (G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1)) :=
    Finset.sum_nonneg fun e he ↦ (hterm_pos_A e he).le
  have hB_nonneg : 0 ≤ ∑ e ∈ B,
      (G.cost e / (G.edgeLoad σ e : ℝ) - G.cost e / ((G.edgeLoad σ e : ℝ) + 1)) :=
    Finset.sum_nonneg fun e he ↦ (hterm_pos_B e he).le
  intro e he_pos
  constructor
  · intro he_wi
    by_contra he_not_wj
    have heA : e ∈ A := Finset.mem_filter.mpr ⟨he_pos, he_wi, he_not_wj⟩
    have hposA : 0 < ∑ e' ∈ A,
        (G.cost e' / (G.edgeLoad σ e' : ℝ) - G.cost e' / ((G.edgeLoad σ e' : ℝ) + 1)) := by
      have := Finset.single_le_sum (fun e' he' ↦ (hterm_pos_A e' he').le) heA
      linarith [hterm_pos_A e heA]
    linarith
  · intro he_wj
    by_contra he_not_wi
    have heB : e ∈ B := Finset.mem_filter.mpr ⟨he_pos, he_wj, he_not_wi⟩
    have hposB : 0 < ∑ e' ∈ B,
        (G.cost e' / (G.edgeLoad σ e' : ℝ) - G.cost e' / ((G.edgeLoad σ e' : ℝ) + 1)) := by
      have := Finset.single_le_sum (fun e' he' ↦ (hterm_pos_B e' he').le) heB
      linarith [hterm_pos_B e heB]
    linarith

/-- In a pure Nash equilibrium, at most one positive-cost edge used by `σ` can connect any given
unordered pair of zero-cost components. -/
lemma nash_unique_posEdge_between_zeroComps {G : ShapleyNetworkGame V Player} {σ : G.Profile}
    (hNash : G.IsPureNash σ) {i j : Player} {x₁ y₁ x₂ y₂ : V}
    (he₁_pos : s(x₁, y₁) ∈ posEdges G) (_he₂_pos : s(x₂, y₂) ∈ posEdges G)
    (he₁ : s(x₁, y₁) ∈ G.pathEdgeFinset (σ i)) (he₂ : s(x₂, y₂) ∈ G.pathEdgeFinset (σ j))
    (hcomp : s(zeroProj G x₁, zeroProj G y₁) = s(zeroProj G x₂, zeroProj G y₂)) :
    s(x₁, y₁) = s(x₂, y₂) := by
  rw [G.mem_pathEdgeFinset] at he₁ he₂
  obtain ⟨a₁, b₁, hab₁, pre₁, suf₁, heq₁, hwalk₁⟩ := walk_split_at_edge (σ i).1 he₁
  obtain ⟨a₂, b₂, hab₂, pre₂, suf₂, heq₂, hwalk₂⟩ := walk_split_at_edge (σ j).1 he₂
  have hwalk₁' : (σ i).1 = (pre₁.append (Walk.cons hab₁ Walk.nil)).append suf₁ := by
    rw [hwalk₁, ← Walk.append_assoc]; rfl
  have hwalk₂' : (σ j).1 = (pre₂.append (Walk.cons hab₂ Walk.nil)).append suf₂ := by
    rw [hwalk₂, ← Walk.append_assoc]; rfl
  have hcomp' : s(zeroProj G a₁, zeroProj G b₁) = s(zeroProj G a₂, zeroProj G b₂) := by
    have h1 : s(zeroProj G a₁, zeroProj G b₁) = s(zeroProj G x₁, zeroProj G y₁) := by
      rw [Sym2.eq_iff] at heq₁
      rcases heq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    have h2 : s(zeroProj G a₂, zeroProj G b₂) = s(zeroProj G x₂, zeroProj G y₂) := by
      rw [Sym2.eq_iff] at heq₂
      rcases heq₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    exact h1.trans (hcomp.trans h2.symm)
  rw [Sym2.eq_iff] at hcomp'
  rcases hcomp' with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hiff := nash_subpath_posEdges_eq hNash hwalk₁' hwalk₂' ha hb s(x₁, y₁) he₁_pos
    have hmem₁ : s(x₁, y₁) ∈ (Walk.cons hab₁ Walk.nil).edges := by simp [heq₁]
    have hmem₂ := hiff.mp hmem₁
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hmem₂
    exact hmem₂.trans heq₂.symm
  · have hiff := nash_subpath_posEdges_eq_rev hNash hwalk₁' hwalk₂' ha hb s(x₁, y₁) he₁_pos
    have hmem₁ : s(x₁, y₁) ∈ (Walk.cons hab₁ Walk.nil).edges := by simp [heq₁]
    have hmem₂ := hiff.mp hmem₁
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hmem₂
    exact hmem₂.trans heq₂.symm

/-- Any positive-cost edge traversed by a Nash equilibrium path connects two distinct zero-cost
components. -/
lemma nash_posEdge_zeroProj_ne {G : ShapleyNetworkGame V Player} {σ : G.Profile}
    (hNash : G.IsPureNash σ) {i : Player} {x y : V}
    (hpos : s(x, y) ∈ posEdges G) (he : s(x, y) ∈ G.pathEdgeFinset (σ i)) :
    zeroProj G x ≠ zeroProj G y := by
  have hnd := nash_compVerts_nodup hNash i
  rw [G.mem_pathEdgeFinset] at he
  have hgen : ∀ {a b : V} (w : G.graph.Walk a b), (walkCompVerts G w).Nodup →
      s(x, y) ∈ w.edges → zeroProj G x ≠ zeroProj G y := by
    intro a b w
    induction w with
    | nil => simp
    | cons hadj rest ih =>
      rename_i u v z
      intro hndw hmem
      unfold walkCompVerts at hndw
      simp only [Walk.edges_cons, List.mem_cons] at hmem
      by_cases huv : 0 < G.cost s(u, v)
      · rw [ite_eq_left huv, List.nodup_cons] at hndw
        rcases hmem with hEq | hmem'
        · have hv_mem : zeroProj G v ∈ walkCompVerts G rest := by
            rw [← walkCompVerts_head G rest]
            exact List.head_mem (walkCompVerts_ne_nil G rest)
          have hne : zeroProj G u ≠ zeroProj G v := fun h ↦ hndw.1 (h ▸ hv_mem)
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        · exact ih hndw.2 hmem'
      · rw [ite_eq_right huv] at hndw
        rcases hmem with hEq | hmem'
        · exfalso
          exact huv (hEq ▸ ((mem_posEdges G _).mp hpos).2)
        · exact ih hndw hmem'
  exact hgen (σ i).1 hnd he

/-- The equilibrium graph on zero-cost components: two distinct components are adjacent iff some
player in `σ` uses a positive-cost edge between them. -/
def eqCompGraph (G : ShapleyNetworkGame V Player) (σ : G.Profile) :
    SimpleGraph (ZeroComp G) where
  Adj u v := u ≠ v ∧ ∃ (i : Player) (x y : V),
    s(x, y) ∈ posEdges G ∧ s(x, y) ∈ G.pathEdgeFinset (σ i) ∧
    zeroProj G x = u ∧ zeroProj G y = v
  symm := ⟨fun _ _ ⟨hne, i, x, y, hpos, hmem, hx, hy⟩ ↦
    ⟨hne.symm, i, y, x, by simpa [Sym2.eq_swap] using hpos,
      by simpa [Sym2.eq_swap] using hmem, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma eqCompGraph_adj_of_posEdge (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) (i : Player) {x y : V}
    (hadj : G.graph.Adj x y) (hpos : 0 < G.cost s(x, y))
    (hmem : s(x, y) ∈ G.pathEdgeFinset (σ i)) :
    (eqCompGraph G σ).Adj (zeroProj G x) (zeroProj G y) :=
  let hposE : s(x, y) ∈ posEdges G := (mem_posEdges G _).mpr ⟨hadj, hpos⟩
  ⟨nash_posEdge_zeroProj_ne hNash hposE hmem, i, x, y, hposE, hmem, rfl, rfl⟩

/-- Projects a walk `w` whose positive-cost edges belong to `σ` (with distinct component endpoints)
into a walk in `eqCompGraph G σ` with `support = walkCompVerts G w`. -/
noncomputable def walkToEqCompWalk (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) (i : Player) :
    ∀ {a b : V} (w : G.graph.Walk a b),
      (∀ e ∈ w.edges, 0 < G.cost e → e ∈ G.pathEdgeFinset (σ i)) →
      (eqCompGraph G σ).Walk (zeroProj G a) (zeroProj G b)
  | _, _, .nil, _ => .nil
  | x, _, .cons (v := y) hadj rest, hsub =>
      haveI := Classical.propDecidable (0 < G.cost s(x, y))
      if hpos : 0 < G.cost s(x, y) then
        Walk.cons
          (eqCompGraph_adj_of_posEdge G σ hNash i hadj hpos (hsub _ (by simp) hpos))
          (walkToEqCompWalk G σ hNash i rest
            (fun e he ↦ hsub e (List.mem_cons_of_mem _ he)))
      else
        let hzero : G.cost s(x, y) = 0 := le_antisymm (not_lt.mp hpos) (G.cost_nonneg _)
        let hproj : zeroProj G x = zeroProj G y :=
          ConnectedComponent.eq.mpr (Adj.reachable ⟨hadj, hzero⟩)
        hproj.symm ▸ walkToEqCompWalk G σ hNash i rest
          (fun e he ↦ hsub e (List.mem_cons_of_mem _ he))

lemma walkToEqCompWalk_support (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) (i : Player)
    {a b : V} (w : G.graph.Walk a b)
    (hsub : ∀ e ∈ w.edges, 0 < G.cost e → e ∈ G.pathEdgeFinset (σ i)) :
    (walkToEqCompWalk G σ hNash i w hsub).support = walkCompVerts G w := by
  induction w with
  | nil => simp [walkToEqCompWalk, walkCompVerts]
  | cons hadj rest ih =>
    rename_i x y z
    unfold walkToEqCompWalk walkCompVerts
    split_ifs with hpos
    · simp only [Walk.support_cons]
      exact congrArg (zeroProj G x :: ·) (ih _)
    · have hzero : G.cost s(x, y) = 0 := le_antisymm (not_lt.mp hpos) (G.cost_nonneg _)
      have hproj : zeroProj G x = zeroProj G y :=
        ConnectedComponent.eq.mpr (Adj.reachable ⟨hadj, hzero⟩)
      have hcast : ∀ {u v : ZeroComp G} (h : u = v) (p : (eqCompGraph G σ).Walk v (zeroProj G z)),
          (h.symm ▸ p : (eqCompGraph G σ).Walk u (zeroProj G z)).support = p.support := by
        rintro u _ rfl p; rfl
      rw [hcast hproj]
      exact ih _

/-- Lift of `zeroProj G` to unordered pairs of vertices. -/
noncomputable def zeroProjSym2 (G : ShapleyNetworkGame V Player) :
    Sym2 V → Sym2 (ZeroComp G) :=
  Sym2.map (zeroProj G)

lemma walkToEqCompWalk_edges (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) (i : Player)
    {a b : V} (w : G.graph.Walk a b)
    (hsub : ∀ e ∈ w.edges, 0 < G.cost e → e ∈ G.pathEdgeFinset (σ i)) :
    ∀ c : Sym2 (ZeroComp G),
      c ∈ (walkToEqCompWalk G σ hNash i w hsub).edges ↔
        ∃ e ∈ w.edges, 0 < G.cost e ∧ zeroProjSym2 G e = c := by
  induction w with
  | nil => simp [walkToEqCompWalk]
  | cons hadj rest ih =>
    rename_i x y z
    intro c
    unfold walkToEqCompWalk
    by_cases hpos : 0 < G.cost s(x, y)
    · simp only [hpos, ↓reduceDIte, Walk.edges_cons, List.mem_cons]
      rw [ih _ c]
      constructor
      · rintro (rfl | ⟨e, he, hpe, hmap⟩)
        · exact ⟨s(x, y), Or.inl rfl, hpos, rfl⟩
        · exact ⟨e, Or.inr he, hpe, hmap⟩
      · rintro ⟨e, rfl | he', hpe, hmap⟩
        · exact Or.inl hmap.symm
        · exact Or.inr ⟨e, he', hpe, hmap⟩
    · simp only [hpos, ↓reduceDIte]
      have hzero : G.cost s(x, y) = 0 := le_antisymm (not_lt.mp hpos) (G.cost_nonneg _)
      have hproj : zeroProj G x = zeroProj G y :=
        ConnectedComponent.eq.mpr (Adj.reachable ⟨hadj, hzero⟩)
      have hcast : ∀ {u v : ZeroComp G} (h : u = v) (p : (eqCompGraph G σ).Walk v (zeroProj G z)),
          (h.symm ▸ p : (eqCompGraph G σ).Walk u (zeroProj G z)).edges = p.edges := by
        rintro u _ rfl p; rfl
      rw [hcast hproj, ih _ c]
      constructor
      · rintro ⟨e, he, hpe, hmap⟩
        exact ⟨e, List.mem_cons_of_mem _ he, hpe, hmap⟩
      · rintro ⟨e, he, hpe, hmap⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact absurd hpe hpos
        · exact ⟨e, he', hpe, hmap⟩

/-- Player `i`'s equilibrium walk projected onto `eqCompGraph G σ`. -/
noncomputable def eqCompWalk (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) (i : Player) :
    (eqCompGraph G σ).Walk (zeroProj G (G.src i)) (zeroProj G (G.dst i)) :=
  walkToEqCompWalk G σ hNash i (σ i).1 (fun _ he _ ↦ (G.mem_pathEdgeFinset _ _).mpr he)

lemma eqCompWalk_isPath (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) (i : Player) :
    (eqCompWalk G σ hNash i).IsPath := by
  rw [Walk.isPath_def, eqCompWalk, walkToEqCompWalk_support]
  exact nash_compVerts_nodup hNash i

lemma eqCompWalk_mem_edges_iff (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) (i : Player) {e : Sym2 V} (he_pos : e ∈ posEdges G)
    (hload : 0 < G.edgeLoad σ e) :
    zeroProjSym2 G e ∈ (eqCompWalk G σ hNash i).edges ↔ e ∈ G.pathEdgeFinset (σ i) := by
  rw [eqCompWalk, walkToEqCompWalk_edges]
  constructor
  · rintro ⟨e', he', hpe', hmap⟩
    -- e' is a positive-cost edge of σ i with the same zeroProjSym2 as e
    have he'_pos : e' ∈ posEdges G :=
      (mem_posEdges G _).mpr ⟨(σ i).1.edges_subset_edgeSet he', hpe'⟩
    have he'_mem : e' ∈ G.pathEdgeFinset (σ i) := (G.mem_pathEdgeFinset _ _).mpr he'
    -- Pick a player j using e
    have hexj : ∃ j : Player, e ∈ G.pathEdgeFinset (σ j) := by
      rw [ShapleyNetworkGame.edgeLoad, Finset.card_pos] at hload
      obtain ⟨j, hj⟩ := hload
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    obtain ⟨j, hj⟩ := hexj
    rcases e with ⟨x₁, y₁⟩
    rcases e' with ⟨x₂, y₂⟩
    have hEq := nash_unique_posEdge_between_zeroComps hNash he_pos he'_pos hj he'_mem hmap.symm
    change s(x₁, y₁) ∈ G.pathEdgeFinset (σ i)
    rw [hEq]
    exact he'_mem
  · intro hmem
    exact ⟨e, (G.mem_pathEdgeFinset _ _).mp hmem, ((mem_posEdges G e).mp he_pos).2, rfl⟩

/-- Any decomposition of `walkToEqCompWalk w` as `p₁.append p₂` lifts to a decomposition
`w = w₁.append w₂` whose positive-cost edges project to `p₁.edges` and `p₂.edges`. -/
lemma walkToEqCompWalk_exists_split (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) (i : Player)
    {a b : V} (w : G.graph.Walk a b)
    (hsub : ∀ e ∈ w.edges, 0 < G.cost e → e ∈ G.pathEdgeFinset (σ i))
    {mid : ZeroComp G}
    (p₁ : (eqCompGraph G σ).Walk (zeroProj G a) mid)
    (p₂ : (eqCompGraph G σ).Walk mid (zeroProj G b))
    (hp : walkToEqCompWalk G σ hNash i w hsub = p₁.append p₂) :
    ∃ (x : V) (w₁ : G.graph.Walk a x) (w₂ : G.graph.Walk x b)
      (hsub₂ : ∀ e ∈ w₂.edges, 0 < G.cost e → e ∈ G.pathEdgeFinset (σ i)),
      w = w₁.append w₂ ∧ zeroProj G x = mid ∧
      HEq (walkToEqCompWalk G σ hNash i w₂ hsub₂) p₂ ∧
      (∀ c, c ∈ p₁.edges ↔ ∃ e ∈ w₁.edges, 0 < G.cost e ∧ zeroProjSym2 G e = c) ∧
      (∀ c, c ∈ p₂.edges ↔ ∃ e ∈ w₂.edges, 0 < G.cost e ∧ zeroProjSym2 G e = c) := by
  induction w generalizing mid with
  | nil =>
    cases p₁ with
    | nil =>
      refine ⟨_, Walk.nil, Walk.nil, hsub, rfl, rfl, ?_, by simp, ?_⟩
      · cases p₂ with
        | nil => rfl
        | cons _ _ => simp [walkToEqCompWalk] at hp
      · cases p₂ with
        | nil => simp
        | cons _ _ => simp [walkToEqCompWalk] at hp
    | cons _ _ => simp [walkToEqCompWalk] at hp
  | cons hadj rest ih =>
    rename_i u v z
    unfold walkToEqCompWalk at hp
    by_cases hpos : 0 < G.cost s(u, v)
    · simp only [hpos, ↓reduceDIte] at hp
      cases p₁ with
      | nil =>
        refine ⟨u, Walk.nil, Walk.cons hadj rest, hsub, rfl, rfl, ?_, by simp, ?_⟩
        · rw [Walk.nil_append] at hp
          refine heq_of_eq ?_
          unfold walkToEqCompWalk
          simp only [hpos, ↓reduceDIte]
          exact hp
        · intro c
          rw [Walk.nil_append] at hp
          have hwalk_eq : walkToEqCompWalk G σ hNash i (Walk.cons hadj rest) hsub = p₂ := by
            unfold walkToEqCompWalk; simp only [hpos, ↓reduceDIte]; exact hp
          rw [← hwalk_eq]
          exact walkToEqCompWalk_edges G σ hNash i (Walk.cons hadj rest) hsub c
      | cons hadj' p₁' =>
        simp only [Walk.cons_append] at hp
        have hv_eq : _ = _ := (Walk.cons.inj hp).1
        have hp_eq : walkToEqCompWalk G σ hNash i rest
            (fun e he ↦ hsub e (List.mem_cons_of_mem _ he)) =
            (hv_eq ▸ p₁').append p₂ := by
          cases hv_eq
          exact eq_of_heq (Walk.cons.inj hp).2
        obtain ⟨x, w₁, w₂, hsub₂, hw, hx, hheq, h1, h2⟩ := ih _ (hv_eq ▸ p₁') p₂ hp_eq
        refine ⟨x, Walk.cons hadj w₁, w₂, hsub₂, by rw [Walk.cons_append, hw], hx, hheq, ?_, h2⟩
        intro c
        have h1' : c ∈ p₁'.edges ↔ ∃ e ∈ w₁.edges, 0 < G.cost e ∧ zeroProjSym2 G e = c := by
          cases hv_eq; exact h1 c
        simp only [Walk.edges_cons, List.mem_cons, h1']
        constructor
        · rintro (rfl | ⟨e, he, hpe, hmap⟩)
          · refine ⟨s(u, v), Or.inl rfl, hpos, ?_⟩
            cases hv_eq; rfl
          · exact ⟨e, Or.inr he, hpe, hmap⟩
        · rintro ⟨e, rfl | he', hpe, hmap⟩
          · left; cases hv_eq; exact hmap.symm
          · exact Or.inr ⟨e, he', hpe, hmap⟩
    · simp only [hpos, ↓reduceDIte] at hp
      have hzero : G.cost s(u, v) = 0 := le_antisymm (not_lt.mp hpos) (G.cost_nonneg _)
      have hproj : zeroProj G u = zeroProj G v :=
        ConnectedComponent.eq.mpr (Adj.reachable ⟨hadj, hzero⟩)
      have hcast_app : ∀ {c₁ c₂ : ZeroComp G} (h : c₁ = c₂)
          (q : (eqCompGraph G σ).Walk c₂ (zeroProj G z))
          (q₁ : (eqCompGraph G σ).Walk c₁ mid),
          (h.symm ▸ q) = q₁.append p₂ → q = (h ▸ q₁).append p₂ := by
        rintro c₁ _ rfl q q₁ hq; exact hq
      have hp' : walkToEqCompWalk G σ hNash i rest
          (fun e he ↦ hsub e (List.mem_cons_of_mem _ he)) = (hproj ▸ p₁).append p₂ :=
        hcast_app hproj _ p₁ hp
      obtain ⟨x, w₁, w₂, hsub₂, hw, hx, hheq, h1, h2⟩ := ih _ (hproj ▸ p₁) p₂ hp'
      refine ⟨x, Walk.cons hadj w₁, w₂, hsub₂, by rw [Walk.cons_append, hw], hx, hheq, ?_, h2⟩
      intro c
      have hcast_edges : ∀ {c₁ c₂ : ZeroComp G} (h : c₁ = c₂)
          (q₁ : (eqCompGraph G σ).Walk c₁ mid), (h ▸ q₁).edges = q₁.edges := by
        rintro c₁ _ rfl q₁; rfl
      have h1' : c ∈ p₁.edges ↔ ∃ e ∈ w₁.edges, 0 < G.cost e ∧ zeroProjSym2 G e = c := by
        rw [← hcast_edges hproj p₁]; exact h1 c
      rw [h1']
      constructor
      · rintro ⟨e, he, hpe, hmap⟩
        exact ⟨e, List.mem_cons_of_mem _ he, hpe, hmap⟩
      · rintro ⟨e, he, hpe, hmap⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact absurd hpe hpos
        · exact ⟨e, he', hpe, hmap⟩

/-- Splits `(σ i).1` into three subwalks matching a 3-way decomposition of `eqCompWalk i`. -/
lemma eqCompWalk_exists_split3 (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) (i : Player) {u v : ZeroComp G}
    {p_pre : (eqCompGraph G σ).Walk (zeroProj G (G.src i)) u}
    {p_mid : (eqCompGraph G σ).Walk u v}
    {p_suf : (eqCompGraph G σ).Walk v (zeroProj G (G.dst i))}
    (hi : eqCompWalk G σ hNash i = (p_pre.append p_mid).append p_suf) :
    ∃ (x y : V) (w_pre : G.graph.Walk (G.src i) x) (w_mid : G.graph.Walk x y)
      (w_suf : G.graph.Walk y (G.dst i)),
      (σ i).1 = (w_pre.append w_mid).append w_suf ∧
      zeroProj G x = u ∧ zeroProj G y = v ∧
      (∀ c, c ∈ p_mid.edges ↔ ∃ e ∈ w_mid.edges, 0 < G.cost e ∧ zeroProjSym2 G e = c) := by
  have hi' : eqCompWalk G σ hNash i = p_pre.append (p_mid.append p_suf) := by
    rw [hi, Walk.append_assoc]
  obtain ⟨x, w_pre, w_rest, hsub_rest, hw1, hx, hheq, _, _⟩ :=
    walkToEqCompWalk_exists_split G σ hNash i (σ i).1 _ p_pre (p_mid.append p_suf) hi'
  have hrest_eq : walkToEqCompWalk G σ hNash i w_rest hsub_rest =
      (hx.symm ▸ p_mid).append p_suf := by
    cases hx; exact eq_of_heq hheq
  obtain ⟨y, w_mid, w_suf, _, hw2, hy, _, hmid_edges, _⟩ :=
    walkToEqCompWalk_exists_split G σ hNash i w_rest hsub_rest (hx.symm ▸ p_mid) p_suf hrest_eq
  refine ⟨x, y, w_pre, w_mid, w_suf, ?_, hx, hy, ?_⟩
  · rw [hw1, hw2, Walk.append_assoc]
  · intro c
    have h := hmid_edges c
    cases hx; exact h

/-- If `eqCompWalk i` has a subwalk `p_mid` between `u` and `v`, and `eqCompWalk j` has a subwalk
between `u` and `v` (in either direction), then every edge of `p_mid` lies in `eqCompWalk j`. -/
lemma eqCompWalk_subpath_edges_eq (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) {i j : Player} {u v : ZeroComp G}
    {p_pre : (eqCompGraph G σ).Walk (zeroProj G (G.src i)) u}
    {p_mid : (eqCompGraph G σ).Walk u v}
    {p_suf : (eqCompGraph G σ).Walk v (zeroProj G (G.dst i))}
    (hi : eqCompWalk G σ hNash i = (p_pre.append p_mid).append p_suf)
    (hj : (∃ (q_pre : (eqCompGraph G σ).Walk (zeroProj G (G.src j)) u)
             (q_mid : (eqCompGraph G σ).Walk u v)
             (q_suf : (eqCompGraph G σ).Walk v (zeroProj G (G.dst j))),
             eqCompWalk G σ hNash j = (q_pre.append q_mid).append q_suf) ∨
          (∃ (q_pre : (eqCompGraph G σ).Walk (zeroProj G (G.src j)) v)
             (q_mid : (eqCompGraph G σ).Walk v u)
             (q_suf : (eqCompGraph G σ).Walk u (zeroProj G (G.dst j))),
             eqCompWalk G σ hNash j = (q_pre.append q_mid).append q_suf)) :
    ∀ c ∈ p_mid.edges, c ∈ (eqCompWalk G σ hNash j).edges := by
  obtain ⟨x₁, y₁, wi_pre, wi_mid, wi_suf, hwi, hx₁, hy₁, hpmid⟩ :=
    eqCompWalk_exists_split3 G σ hNash i hi
  intro c hc
  obtain ⟨e, he_wi, hpe, rfl⟩ := (hpmid c).mp hc
  have he_pos : e ∈ posEdges G := by
    refine (mem_posEdges G e).mpr ⟨?_, hpe⟩
    have : e ∈ (σ i).1.edges := by rw [hwi, Walk.edges_append, Walk.edges_append]; simp [he_wi]
    exact (σ i).1.edges_subset_edgeSet this
  rcases hj with ⟨q_pre, q_mid, q_suf, hj_eq⟩ | ⟨q_pre, q_mid, q_suf, hj_eq⟩
  · obtain ⟨x₂, y₂, wj_pre, wj_mid, wj_suf, hwj, hx₂, hy₂, hqmid⟩ :=
      eqCompWalk_exists_split3 G σ hNash j hj_eq
    have he_wj : e ∈ wj_mid.edges :=
      (nash_subpath_posEdges_eq hNash hwi hwj (hx₁.trans hx₂.symm) (hy₁.trans hy₂.symm) e he_pos).mp
        he_wi
    have hc_q : zeroProjSym2 G e ∈ q_mid.edges := (hqmid _).mpr ⟨e, he_wj, hpe, rfl⟩
    rw [hj_eq, Walk.edges_append, Walk.edges_append]; simp [hc_q]
  · obtain ⟨y₂, x₂, wj_pre, wj_mid, wj_suf, hwj, hy₂, hx₂, hqmid⟩ :=
      eqCompWalk_exists_split3 G σ hNash j hj_eq
    have he_wj : e ∈ wj_mid.edges :=
      (nash_subpath_posEdges_eq_rev hNash hwi hwj (hx₁.trans hx₂.symm) (hy₁.trans hy₂.symm)
        e he_pos).mp he_wi
    have hc_q : zeroProjSym2 G e ∈ q_mid.edges := (hqmid _).mpr ⟨e, he_wj, hpe, rfl⟩
    rw [hj_eq, Walk.edges_append, Walk.edges_append]; simp [hc_q]

/-- Any endpoint of an edge in `w.edges` belongs to `w.support`. -/
lemma mem_support_of_mem_edges_mem {α : Type*} {H : SimpleGraph α} {a b : α}
    (w : H.Walk a b) {e : Sym2 α} {v : α} (he : e ∈ w.edges) (hv : v ∈ e) :
    v ∈ w.support := by
  induction w with
  | nil => simp at he
  | cons hadj rest ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem _ (Walk.start_mem_support rest)
    · exact List.mem_cons_of_mem _ (ih he')

/-- In a simple path, every vertex is incident to at most 2 edges of the path. -/
lemma path_incident_edges_card_le_two {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    {a b : α} (p : H.Walk a b) (hp : p.IsPath) (v : α) :
    (p.edges.toFinset.filter (fun e ↦ v ∈ e)).card ≤ 2 := by
  induction p with
  | nil => simp
  | cons hadj rest ih =>
    rename_i u w z
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hrest : rest.IsPath := Walk.IsPath.of_cons hp
    by_cases hv : v = u
    · subst hv
      have hnone : rest.edges.toFinset.filter (fun e ↦ v ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hve
        rw [List.mem_toFinset] at he
        exact hnd.1 (mem_support_of_mem_edges_mem rest he hve)
      have hsub : ((Walk.cons hadj rest).edges.toFinset.filter (fun e ↦ v ∈ e)) ⊆ {s(v, w)} := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨he_mem, hve⟩
        rw [Walk.edges_cons, List.toFinset_cons, Finset.mem_insert] at he_mem
        rcases he_mem with rfl | he_rest
        · exact Finset.mem_singleton_self _
        · exfalso
          have : e ∈ rest.edges.toFinset.filter (fun e ↦ v ∈ e) :=
            Finset.mem_filter.mpr ⟨he_rest, hve⟩
          rw [hnone] at this
          exact Finset.notMem_empty _ this
      exact (Finset.card_le_card hsub).trans (by simp)
    · by_cases hvw : v = w
      · subst hvw
        have hrest_le : (rest.edges.toFinset.filter (fun e ↦ v ∈ e)).card ≤ 1 := by
          cases rest with
          | nil => simp
          | cons hadj₂ rest₂ =>
            rename_i y
            have hnd₂ := hrest.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd₂
            have hsub₂ : ((Walk.cons hadj₂ rest₂).edges.toFinset.filter (fun e ↦ v ∈ e)) ⊆
                {s(v, y)} := by
              intro e he
              rcases Finset.mem_filter.mp he with ⟨he_mem, hve⟩
              rw [Walk.edges_cons, List.toFinset_cons, Finset.mem_insert] at he_mem
              rcases he_mem with rfl | he_r2
              · exact Finset.mem_singleton_self _
              · exfalso
                rw [List.mem_toFinset] at he_r2
                exact hnd₂.1 (mem_support_of_mem_edges_mem rest₂ he_r2 hve)
            exact (Finset.card_le_card hsub₂).trans (by simp)
        have hsub : ((Walk.cons hadj rest).edges.toFinset.filter (fun e ↦ v ∈ e)) ⊆
            insert s(u, v) (rest.edges.toFinset.filter (fun e ↦ v ∈ e)) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨he_mem, hve⟩
          rw [Walk.edges_cons, List.toFinset_cons, Finset.mem_insert] at he_mem
          rcases he_mem with rfl | he_r
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨he_r, hve⟩)
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      · -- v ≠ u and v ≠ w, so v ∉ s(u, w)
        have hnot : v ∉ s(u, w) := by
          simp [Sym2.mem_iff, hv, hvw]
        have hEq : (Walk.cons hadj rest).edges.toFinset.filter (fun e ↦ v ∈ e) =
            rest.edges.toFinset.filter (fun e ↦ v ∈ e) := by
          ext e
          simp only [Finset.mem_filter, Walk.edges_cons, List.toFinset_cons, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hr, hve⟩
            · exact absurd hve hnot
            · exact ⟨hr, hve⟩
          · rintro ⟨hr, hve⟩
            exact ⟨Or.inr hr, hve⟩
        rw [hEq]
        exact ih hrest

/-- Every strictly internal vertex of a simple path is incident to two distinct edges of the path. -/
lemma path_internal_two_incident_edges {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    {a b : α} (p : H.Walk a b) (hp : p.IsPath) {v : α}
    (hv : v ∈ p.support) (hva : v ≠ a) (hvb : v ≠ b) :
    ∃ e₁ e₂ : Sym2 α, e₁ ≠ e₂ ∧ e₁ ∈ p.edges ∧ e₂ ∈ p.edges ∧ v ∈ e₁ ∧ v ∈ e₂ := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact absurd hv hva
  | cons hadj rest ih =>
    rename_i u w z
    have hrest : rest.IsPath := Walk.IsPath.of_cons hp
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp (by simpa [Walk.support_cons] using hv) with rfl | hv_rest
    · exact absurd rfl hva
    · by_cases hvw : v = w
      · subst hvw
        cases rest with
        | nil => exact absurd rfl hvb
        | cons hadj₂ rest₂ =>
          rename_i y
          have huy : u ≠ y := fun h ↦ by
            subst h
            exact hnd.1 (by simp)
          have hne : s(u, v) ≠ s(v, y) := by
            intro hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hadj.ne h1
            · exact huy h1
          exact ⟨s(u, v), s(v, y), hne, by simp, by simp, by simp, by simp⟩
      · obtain ⟨e₁, e₂, hne, h1, h2, hv1, hv2⟩ := ih hrest hv_rest hvw hvb
        exact ⟨e₁, e₂, hne, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, hv1, hv2⟩

/-- Splits a walk `w : H.Walk a b` at any vertex `v ∈ w.support`. -/
lemma walk_split_at_vertex {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    {a b : α} (w : H.Walk a b) {v : α} (hv : v ∈ w.support) :
    ∃ (w₁ : H.Walk a v) (w₂ : H.Walk v b), w = w₁.append w₂ :=
  ⟨w.takeUntil v hv, w.dropUntil v hv, (Walk.take_spec w hv).symm⟩

/-- Any walk visiting both `u` and `v` decomposes into 3 subwalks with `u` and `v` as the split
points (in whichever order they appear). -/
lemma walk_split_two_verts {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    {a b : α} (w : H.Walk a b) {u v : α} (hu : u ∈ w.support) (hv : v ∈ w.support) :
    (∃ (p₁ : H.Walk a u) (p₂ : H.Walk u v) (p₃ : H.Walk v b),
        w = (p₁.append p₂).append p₃) ∨
    (∃ (p₁ : H.Walk a v) (p₂ : H.Walk v u) (p₃ : H.Walk u b),
        w = (p₁.append p₂).append p₃) := by
  obtain ⟨w₁, w₂, hw⟩ := walk_split_at_vertex w hu
  have hv' : v ∈ w₁.support ∨ v ∈ w₂.support := by
    rw [hw, Walk.support_append] at hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  rcases hv' with hv1 | hv2
  · right
    obtain ⟨q₁, q₂, hq⟩ := walk_split_at_vertex w₁ hv1
    exact ⟨q₁, q₂, w₂, by rw [hw, hq]⟩
  · left
    obtain ⟨q₁, q₂, hq⟩ := walk_split_at_vertex w₂ hv2
    exact ⟨w₁, q₁, q₂, by rw [hw, hq, Walk.append_assoc]⟩

/-- For a walk `p` with `support.Nodup` and a sublist `L = p.support.filter pred` with `u = L.head`
and `z = L.getLast`, any `v ∈ L` with `v ≠ u` and `v ≠ z` lies strictly inside the subpath of `p`
from `u` to `z`. -/
lemma path_split_first_last_filter {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    {a b : α} (p : H.Walk a b) (hp : p.IsPath) (pred : α → Bool)
    (hne : p.support.filter pred ≠ [])
    {v : α} (hvL : v ∈ p.support.filter pred)
    (_hvu : v ≠ (p.support.filter pred).head hne)
    (_hvz : v ≠ (p.support.filter pred).getLast hne) :
    ∃ (p₁ : H.Walk a ((p.support.filter pred).head hne))
      (p₂ : H.Walk ((p.support.filter pred).head hne) ((p.support.filter pred).getLast hne))
      (p₃ : H.Walk ((p.support.filter pred).getLast hne) b),
      p = (p₁.append p₂).append p₃ ∧ v ∈ p₂.support := by
  set u := (p.support.filter pred).head hne
  set z := (p.support.filter pred).getLast hne
  have hu_mem : u ∈ p.support := (List.mem_filter.mp (List.head_mem hne)).1
  have hz_mem : z ∈ p.support := (List.mem_filter.mp (List.getLast_mem hne)).1
  obtain ⟨w₁, w₂, hw⟩ := walk_split_at_vertex p hu_mem
  have hsup_eq : p.support = w₁.support.dropLast ++ w₂.support := by
    rw [hw, Walk.support_append]
    have hne1 : w₁.support ≠ [] := Walk.support_ne_nil w₁
    have hlast1 : w₁.support.getLast hne1 = u := Walk.getLast_support w₁
    have hcons : ∀ {x y : α} (w : H.Walk x y), x :: w.support.tail = w.support :=
      fun w ↦ by cases w <;> rfl
    conv_lhs => rw [← List.dropLast_append_getLast hne1]
    rw [hlast1, List.append_assoc, List.singleton_append, hcons w₂]
  have hnone_pre : ∀ x ∈ w₁.support.dropLast, pred x = false := by
    intro x hx
    by_contra htrue
    have hpx : pred x = true := by cases h : pred x <;> simp_all
    have hfilt : (w₁.support.dropLast).filter pred ≠ [] := by
      intro hemp
      have : x ∈ (w₁.support.dropLast).filter pred := List.mem_filter.mpr ⟨hx, hpx⟩
      rw [hemp] at this; exact List.not_mem_nil this
    have h1 : p.support.filter pred =
        (w₁.support.dropLast).filter pred ++ w₂.support.filter pred := by
      rw [hsup_eq, List.filter_append]
    have hhead_eq : u = ((w₁.support.dropLast).filter pred).head hfilt := by
      have hne_app : (w₁.support.dropLast).filter pred ++ w₂.support.filter pred ≠ [] :=
        h1 ▸ hne
      have hEq1 : (p.support.filter pred).head hne =
          ((w₁.support.dropLast).filter pred ++ w₂.support.filter pred).head hne_app := by
        congr 1
      exact hEq1.trans (List.head_append_of_ne_nil hfilt)
    have hu_in_pre : u ∈ w₁.support.dropLast :=
      Eq.subst (motive := fun x ↦ x ∈ w₁.support.dropLast) hhead_eq.symm
        (List.mem_filter.mp (List.head_mem hfilt)).1
    have hnd := hp.support_nodup
    rw [hsup_eq, List.nodup_append] at hnd
    exact hnd.2.2 u hu_in_pre u (Walk.start_mem_support w₂) rfl
  have hfilt_w2 : w₂.support.filter pred = p.support.filter pred := by
    rw [hsup_eq, List.filter_append]
    have hemp : (w₁.support.dropLast).filter pred = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx ↦ by simp [hnone_pre x hx])
    rw [hemp, List.nil_append]
  have hz_w2 : z ∈ w₂.support := by
    have hzL : z ∈ w₂.support.filter pred := by
      rw [hfilt_w2]; exact List.getLast_mem hne
    exact (List.mem_filter.mp hzL).1
  obtain ⟨q₁, q₂, hq⟩ := walk_split_at_vertex w₂ hz_w2
  refine ⟨w₁, q₁, q₂, by rw [hw, hq, Walk.append_assoc], ?_⟩
  have hv_w2 : v ∈ w₂.support := by
    have : v ∈ w₂.support.filter pred := by rwa [hfilt_w2]
    exact (List.mem_filter.mp this).1
  rw [hq, Walk.support_append] at hv_w2
  rcases List.mem_append.mp hv_w2 with hv_q1 | hv_q2t
  · exact hv_q1
  · exfalso
    have hpv : pred v = true := (List.mem_filter.mp hvL).2
    have hfilt_q2t : q₂.support.tail.filter pred ≠ [] := by
      intro hemp
      have : v ∈ q₂.support.tail.filter pred := List.mem_filter.mpr ⟨hv_q2t, hpv⟩
      rw [hemp] at this; exact List.not_mem_nil this
    have h2 : p.support.filter pred =
        q₁.support.filter pred ++ q₂.support.tail.filter pred := by
      rw [← hfilt_w2, hq, Walk.support_append, List.filter_append]
    have hlast_eq : z = (q₂.support.tail.filter pred).getLast hfilt_q2t := by
      have hne_app : q₁.support.filter pred ++ q₂.support.tail.filter pred ≠ [] := h2 ▸ hne
      have hEq2 : (p.support.filter pred).getLast hne =
          (q₁.support.filter pred ++ q₂.support.tail.filter pred).getLast hne_app := by
        congr 1
      exact hEq2.trans (List.getLast_append_of_ne_nil _ hfilt_q2t)
    have hz_in_q2t : z ∈ q₂.support.tail :=
      Eq.subst (motive := fun x ↦ x ∈ q₂.support.tail) hlast_eq.symm
        (List.mem_filter.mp (List.getLast_mem hfilt_q2t)).1
    have hnd_w2 : w₂.support.Nodup := (Walk.IsPath.of_append_right (hw ▸ hp)).support_nodup
    rw [hq, Walk.support_append, List.nodup_append] at hnd_w2
    exact hnd_w2.2.2 z (Walk.end_mem_support q₁) z hz_in_q2t rfl

/-- Boundary ports of the intersection of players `i` and `j`'s equilibrium component paths. -/
noncomputable def eqPairBoundary (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) [DecidableEq (ZeroComp G)] (i j : Player) : Finset (ZeroComp G) :=
  let L := (eqCompWalk G σ hNash i).support.filter
    (fun v ↦ decide (v ∈ (eqCompWalk G σ hNash j).support))
  if h : L = [] then ∅ else {L.head h, L.getLast h}

lemma card_eqPairBoundary_le (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) [DecidableEq (ZeroComp G)] (i j : Player) :
    (eqPairBoundary G σ hNash i j).card ≤ 2 := by
  unfold eqPairBoundary
  dsimp only
  split_ifs
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)

/-- All equilibrium branch ports (first and last shared vertices of every pair of players). -/
noncomputable def eqBranchPorts (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) [DecidableEq (ZeroComp G)] : Finset (ZeroComp G) :=
  Finset.univ.biUnion (fun p : Player × Player ↦ eqPairBoundary G σ hNash p.1 p.2)

lemma card_eqBranchPorts_le (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) [DecidableEq (ZeroComp G)] :
    (eqBranchPorts G σ hNash).card ≤ 2 * (Fintype.card Player) ^ 2 := by
  unfold eqBranchPorts
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ p : Player × Player, (eqPairBoundary G σ hNash p.1 p.2).card
      ≤ ∑ _p : Player × Player, 2 :=
        Finset.sum_le_sum (fun p _ ↦ card_eqPairBoundary_le G σ hNash p.1 p.2)
    _ = Fintype.card (Player × Player) * 2 := by simp
    _ = 2 * (Fintype.card Player) ^ 2 := by
        rw [Fintype.card_prod]; ring

/-- Every vertex outside `eqBranchPorts` has degree at most 2 in `eqCompGraph G σ`. -/
lemma eqCompGraph_degree_le_two_of_not_mem (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hNash : G.IsPureNash σ) [Fintype (ZeroComp G)] [DecidableEq (ZeroComp G)]
    [DecidableRel (eqCompGraph G σ).Adj]
    {v : ZeroComp G} (hv : v ∉ eqBranchPorts G σ hNash) :
    (eqCompGraph G σ).degree v ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  have hcard : 3 ≤ ((eqCompGraph G σ).neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < ((eqCompGraph G σ).neighborFinset v).card)
  have hcard1 : 2 ≤ (((eqCompGraph G σ).neighborFinset v).erase w₁).card := by
    rw [Finset.card_erase_of_mem hw₁]; omega
  obtain ⟨w₂, hw₂e⟩ := Finset.card_pos.mp (by omega : 0 < (((eqCompGraph G σ).neighborFinset v).erase w₁).card)
  have hw₂ : w₂ ∈ (eqCompGraph G σ).neighborFinset v := Finset.mem_of_mem_erase hw₂e
  have h12 : w₂ ≠ w₁ := Finset.ne_of_mem_erase hw₂e
  have hcard2 : 1 ≤ ((((eqCompGraph G σ).neighborFinset v).erase w₁).erase w₂).card := by
    rw [Finset.card_erase_of_mem hw₂e]; omega
  obtain ⟨w₃, hw₃e⟩ := Finset.card_pos.mp (by omega : 0 < ((((eqCompGraph G σ).neighborFinset v).erase w₁).erase w₂).card)
  have hw₃ : w₃ ∈ (eqCompGraph G σ).neighborFinset v :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw₃e)
  have h32 : w₃ ≠ w₂ := Finset.ne_of_mem_erase hw₃e
  have h31 : w₃ ≠ w₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw₃e)
  -- Helper: any neighbor w of v gives a player i with s(v, w) ∈ (eqCompWalk i).edges
  have hadj_player : ∀ w ∈ (eqCompGraph G σ).neighborFinset v,
      ∃ i : Player, s(v, w) ∈ (eqCompWalk G σ hNash i).edges := by
    intro w hw
    have hadj : (eqCompGraph G σ).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    rcases hadj with ⟨_, i, x, y, hpos, hmem, hx, hy⟩
    refine ⟨i, ?_⟩
    have hload : 0 < G.edgeLoad σ s(x, y) := G.edgeLoad_pos_of_mem hmem
    have hmap : zeroProjSym2 G s(x, y) = s(v, w) := by
      simp [zeroProjSym2, hx, hy]
    rw [← hmap]
    exact (eqCompWalk_mem_edges_iff G σ hNash i hpos hload).mpr hmem
  obtain ⟨i₁, hi₁⟩ := hadj_player w₁ hw₁
  -- Since eqCompWalk i₁ has at most 2 edges incident to v, one of w₁, w₂, w₃ is not in eqCompWalk i₁
  have hex_not : ∃ w ∈ ({w₁, w₂, w₃} : Finset (ZeroComp G)),
      w ∈ (eqCompGraph G σ).neighborFinset v ∧ s(v, w) ∉ (eqCompWalk G σ hNash i₁).edges := by
    by_contra hall
    push Not at hall
    have hsub : ({s(v, w₁), s(v, w₂), s(v, w₃)} : Finset (Sym2 (ZeroComp G))) ⊆
        (eqCompWalk G σ hNash i₁).edges.toFinset.filter (fun e ↦ v ∈ e) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, ?_⟩
      · rcases he with rfl | rfl | rfl
        · exact hi₁
        · exact hall w₂ (by simp) hw₂
        · exact hall w₃ (by simp) hw₃
      · rcases he with rfl | rfl | rfl <;> simp
    have hne12 : s(v, w₁) ≠ s(v, w₂) := by
      intro hEq; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h12 h.symm
      · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₂).ne h
    have hne13 : s(v, w₁) ≠ s(v, w₃) := by
      intro hEq; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h31 h.symm
      · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₃).ne h
    have hne23 : s(v, w₂) ≠ s(v, w₃) := by
      intro hEq; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h32 h.symm
      · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hw₃).ne h
    have hcard3 : ({s(v, w₁), s(v, w₂), s(v, w₃)} : Finset (Sym2 (ZeroComp G))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    have hle2 := path_incident_edges_card_le_two (eqCompWalk G σ hNash i₁)
      (eqCompWalk_isPath G σ hNash i₁) v
    have := Finset.card_le_card hsub
    omega
  obtain ⟨w, _, hw_nb, hw_not_i1⟩ := hex_not
  obtain ⟨i₂, hi₂⟩ := hadj_player w hw_nb
  -- Both eqCompWalk i₁ and eqCompWalk i₂ visit v
  have hv_i1 : v ∈ (eqCompWalk G σ hNash i₁).support :=
    mem_support_of_mem_edges_mem _ hi₁ (by simp)
  have hv_i2 : v ∈ (eqCompWalk G σ hNash i₂).support :=
    mem_support_of_mem_edges_mem _ hi₂ (by simp)
  let pred : ZeroComp G → Bool := fun x ↦ decide (x ∈ (eqCompWalk G σ hNash i₂).support)
  have hvL : v ∈ (eqCompWalk G σ hNash i₁).support.filter pred :=
    List.mem_filter.mpr ⟨hv_i1, decide_eq_true hv_i2⟩
  have hneL : (eqCompWalk G σ hNash i₁).support.filter pred ≠ [] :=
    List.ne_nil_of_mem hvL
  -- v ∉ eqPairBoundary i₁ i₂
  have hv_not_bd : v ∉ eqPairBoundary G σ hNash i₁ i₂ := by
    intro hmem
    exact hv (Finset.mem_biUnion.mpr ⟨(i₁, i₂), Finset.mem_univ _, hmem⟩)
  have hvu : v ≠ ((eqCompWalk G σ hNash i₁).support.filter pred).head hneL := by
    intro hEq
    apply hv_not_bd
    unfold eqPairBoundary
    simp only [pred] at hneL hEq
    rw [dite_eq_right hneL]
    simp [hEq]
  have hvz : v ≠ ((eqCompWalk G σ hNash i₁).support.filter pred).getLast hneL := by
    intro hEq
    apply hv_not_bd
    unfold eqPairBoundary
    simp only [pred] at hneL hEq
    rw [dite_eq_right hneL]
    simp [hEq]
  obtain ⟨p₁, p₂, p₃, hp_eq, hv_p2⟩ := path_split_first_last_filter (eqCompWalk G σ hNash i₁)
    (eqCompWalk_isPath G σ hNash i₁) pred hneL hvL hvu hvz
  have hp₂_path : p₂.IsPath :=
    Walk.IsPath.of_append_right (Walk.IsPath.of_append_left (hp_eq ▸ eqCompWalk_isPath G σ hNash i₁))
  obtain ⟨e₁, e₂, he12, he1_p2, he2_p2, hv1, hv2⟩ :=
    path_internal_two_incident_edges p₂ hp₂_path hv_p2 hvu hvz
  -- u and z both lie in eqCompWalk i₂.support, so p₂.edges ⊆ (eqCompWalk i₂).edges
  have hu_i2 : ((eqCompWalk G σ hNash i₁).support.filter pred).head hneL ∈
      (eqCompWalk G σ hNash i₂).support :=
    of_decide_eq_true (List.mem_filter.mp (List.head_mem hneL)).2
  have hz_i2 : ((eqCompWalk G σ hNash i₁).support.filter pred).getLast hneL ∈
      (eqCompWalk G σ hNash i₂).support :=
    of_decide_eq_true (List.mem_filter.mp (List.getLast_mem hneL)).2
  have hj_split := walk_split_two_verts (eqCompWalk G σ hNash i₂) hu_i2 hz_i2
  have he1_i2 : e₁ ∈ (eqCompWalk G σ hNash i₂).edges :=
    eqCompWalk_subpath_edges_eq G σ hNash hp_eq hj_split e₁ he1_p2
  have he2_i2 : e₂ ∈ (eqCompWalk G σ hNash i₂).edges :=
    eqCompWalk_subpath_edges_eq G σ hNash hp_eq hj_split e₂ he2_p2
  have he1_i1 : e₁ ∈ (eqCompWalk G σ hNash i₁).edges := by
    rw [hp_eq, Walk.edges_append, Walk.edges_append]; simp [he1_p2]
  have he2_i1 : e₂ ∈ (eqCompWalk G σ hNash i₁).edges := by
    rw [hp_eq, Walk.edges_append, Walk.edges_append]; simp [he2_p2]
  have hne1w : e₁ ≠ s(v, w) := fun h ↦ hw_not_i1 (h ▸ he1_i1)
  have hne2w : e₂ ≠ s(v, w) := fun h ↦ hw_not_i1 (h ▸ he2_i1)
  have hsub_i2 : ({e₁, e₂, s(v, w)} : Finset (Sym2 (ZeroComp G))) ⊆
      (eqCompWalk G σ hNash i₂).edges.toFinset.filter (fun e ↦ v ∈ e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, ?_⟩
    · rcases he with rfl | rfl | rfl
      · exact he1_i2
      · exact he2_i2
      · exact hi₂
    · rcases he with rfl | rfl | rfl
      · exact hv1
      · exact hv2
      · simp
  have hcard3 : ({e₁, e₂, s(v, w)} : Finset (Sym2 (ZeroComp G))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [he12, hne1w]),
      Finset.card_insert_of_notMem (by simp [hne2w]), Finset.card_singleton]
  have hle2 := path_incident_edges_card_le_two (eqCompWalk G σ hNash i₂)
    (eqCompWalk_isPath G σ hNash i₂) v
  have := Finset.card_le_card hsub_i2
  omega

/-- The OPT component graph on zero-cost components: two distinct components are adjacent iff some
player in `τ` uses a positive-cost edge between them. -/
def optCompGraph (G : ShapleyNetworkGame V Player) (τ : G.Profile) :
    SimpleGraph (ZeroComp G) where
  Adj u v := u ≠ v ∧ ∃ (i : Player) (x y : V),
    s(x, y) ∈ posEdges G ∧ s(x, y) ∈ G.pathEdgeFinset (τ i) ∧
    zeroProj G x = u ∧ zeroProj G y = v
  symm := ⟨fun _ _ ⟨hne, i, x, y, hpos, hmem, hx, hy⟩ ↦
    ⟨hne.symm, i, y, x, by simpa [Sym2.eq_swap] using hpos,
      by simpa [Sym2.eq_swap] using hmem, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Every player's endpoints are reachable in `optCompGraph G τ`. -/
lemma optCompGraph_reachable_endpoints (G : ShapleyNetworkGame V Player) (τ : G.Profile)
    (i : Player) :
    (optCompGraph G τ).Reachable (zeroProj G (G.src i)) (zeroProj G (G.dst i)) := by
  have hgen : ∀ {a b : V} (w : G.graph.Walk a b),
      (∀ e ∈ w.edges, 0 < G.cost e → e ∈ G.pathEdgeFinset (τ i)) →
      (optCompGraph G τ).Reachable (zeroProj G a) (zeroProj G b) := by
    intro a b w hsub
    induction w with
    | nil => exact Reachable.refl _
    | cons hadj rest ih =>
      rename_i x y z
      have hrest := ih (fun e he ↦ hsub e (List.mem_cons_of_mem _ he))
      by_cases hxy : zeroProj G x = zeroProj G y
      · exact hxy ▸ hrest
      · have hpos : 0 < G.cost s(x, y) := by
          by_contra hle
          have hzero : G.cost s(x, y) = 0 := le_antisymm (not_lt.mp hle) (G.cost_nonneg _)
          exact hxy (ConnectedComponent.eq.mpr (Adj.reachable ⟨hadj, hzero⟩))
        have hposE : s(x, y) ∈ posEdges G := (mem_posEdges G _).mpr ⟨hadj, hpos⟩
        have hmem : s(x, y) ∈ G.pathEdgeFinset (τ i) := hsub _ (by simp) hpos
        have hadjO : (optCompGraph G τ).Adj (zeroProj G x) (zeroProj G y) :=
          ⟨hxy, i, x, y, hposE, hmem, rfl, rfl⟩
        exact hadjO.reachable.trans hrest
  exact hgen (τ i).1 (fun e he _ ↦ (G.mem_pathEdgeFinset _ _).mpr he)

/-- Lifts a walk in a graph `H` on `ZeroComp G`, where each edge `c = s(u, v)` is realized by an
edge `origEdge c ∈ posEdges G` with `zeroProjSym2 G (origEdge c) = c`, to a concrete walk in
`G.graph` between `zeroRep G u` and `zeroRep G v` whose positive-cost edges lie in
`w.edges.toFinset.image origEdge`. -/
lemma lift_compWalk_to_orig (G : ShapleyNetworkGame V Player)
    {H : SimpleGraph (ZeroComp G)}
    (origEdge : Sym2 (ZeroComp G) → Sym2 V)
    (horig : ∀ {u v : ZeroComp G}, H.Adj u v →
      ∃ x y : V, G.graph.Adj x y ∧ origEdge s(u, v) = s(x, y) ∧
        zeroProj G x = u ∧ zeroProj G y = v)
    {a b : ZeroComp G} (w : H.Walk a b) :
    ∃ wG : G.graph.Walk (zeroRep G a) (zeroRep G b),
      ∀ e ∈ wG.edges, 0 < G.cost e → ∃ c ∈ w.edges, origEdge c = e := by
  induction w with
  | nil =>
    exact ⟨Walk.nil, by simp⟩
  | cons hadj rest ih =>
    rename_i u v z
    obtain ⟨x, y, hxy, heq, hx, hy⟩ := horig hadj
    obtain ⟨wRest, hRest⟩ := ih
    have hx' : zeroProj G (zeroRep G u) = zeroProj G x := (zeroProj_zeroRep G u).trans hx.symm
    have hy' : zeroProj G y = zeroProj G (zeroRep G v) := hy.trans (zeroProj_zeroRep G v).symm
    let step : G.graph.Walk (zeroRep G u) (zeroRep G v) :=
      (zeroWalk G hx').append (Walk.cons hxy (zeroWalk G hy'))
    refine ⟨step.append wRest, ?_⟩
    intro e he hpos
    simp only [step, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at he
    rcases he with (hzw1 | rfl | hzw2) | hwr
    · exact absurd (zeroWalk_cost_zero G hx' e hzw1) (ne_of_gt hpos)
    · exact ⟨s(u, v), by simp, heq⟩
    · exact absurd (zeroWalk_cost_zero G hy' e hzw2) (ne_of_gt hpos)
    · obtain ⟨c, hc, hce⟩ := hRest e hwr hpos
      exact ⟨c, List.mem_cons_of_mem _ hc, hce⟩

/-- The compressed port network built from a pure Nash equilibrium `σ`, an OPT profile `τ`, and a
load threshold `thresh`. Every positive-cost edge of `σ` belongs to a unique heavy or light
segment, and every player has port-level equilibrium and OPT itineraries with concrete realizations
in `G.graph`. -/
structure CompressedNetwork.{u, v} {V : Type u} {Player : Type v}
    [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
    (G : ShapleyNetworkGame V Player) (σ τ : G.Profile) (thresh : ℕ) where
  U : Type u
  [finU : Fintype U]
  [decU : DecidableEq U]
  card_U_le : Fintype.card U ≤ 2 * (Fintype.card Player) ^ 2 + 4 * Fintype.card Player
  Heavy : Type u
  [finH : Fintype Heavy]
  [decH : DecidableEq Heavy]
  Light : Type u
  [finL : Fintype Light]
  [decL : DecidableEq Light]
  Opt : Type u
  [finO : Fintype Opt]
  [decO : DecidableEq Opt]
  hu : Heavy → U
  hv : Heavy → U
  lu : Light → U
  lv : Light → U
  ou : Opt → U
  ov : Opt → U
  src : Player → U
  dst : Player → U
  heavyEdges : Heavy → Finset (Sym2 V)
  lightEdges : Light → Finset (Sym2 V)
  optEdges : Opt → Finset (Sym2 V)
  heavyLoad : Heavy → ℕ
  lightLoad : Light → ℕ
  heavy_load_gt : ∀ h, thresh < heavyLoad h
  light_load_pos : ∀ l, 1 ≤ lightLoad l
  light_load_le : ∀ l, lightLoad l ≤ thresh
  heavy_edges_sub : ∀ h, heavyEdges h ⊆ posEdges G
  light_edges_sub : ∀ l, lightEdges l ⊆ posEdges G
  opt_edges_sub : ∀ o, optEdges o ⊆ posEdges G
  heavy_edge_load : ∀ h, ∀ e ∈ heavyEdges h, G.edgeLoad σ e = heavyLoad h
  light_edge_load : ∀ l, ∀ e ∈ lightEdges l, G.edgeLoad σ e = lightLoad l
  heavy_disj : Pairwise fun h₁ h₂ ↦ Disjoint (heavyEdges h₁) (heavyEdges h₂)
  light_disj : Pairwise fun l₁ l₂ ↦ Disjoint (lightEdges l₁) (lightEdges l₂)
  heavy_light_disj : ∀ h l, Disjoint (heavyEdges h) (lightEdges l)
  opt_disj : Pairwise fun o₁ o₂ ↦ Disjoint (optEdges o₁) (optEdges o₂)
  light_cover : ∀ e ∈ posEdges G, 1 ≤ G.edgeLoad σ e → G.edgeLoad σ e ≤ thresh →
    ∃ l, e ∈ lightEdges l
  heavy_cover : ∀ e ∈ posEdges G, thresh < G.edgeLoad σ e →
    ∃ h, e ∈ heavyEdges h
  opt_edges_in_tau : ∀ o, ∀ e ∈ optEdges o, 0 < G.edgeLoad τ e
  eqItin : Player → List (OrigStep Heavy Light)
  optItin : Player → List (Opt × Bool)
  eq_chain : ∀ i, IsOrigChain hu hv lu lv (src i) (dst i) (eqItin i)
  opt_chain : ∀ i, IsOptChain ou ov Finset.univ (src i) (dst i) (optItin i)
  eq_heavy_count_eq : ∀ i h,
    (eqItin i).countP (fun s ↦ decide (s = .heavy h false ∨ s = .heavy h true)) =
      if ∀ e ∈ heavyEdges h, e ∈ G.pathEdgeFinset (σ i) then 1 else 0
  eq_light_count_eq : ∀ i l,
    (eqItin i).countP (fun s ↦ decide (s = .light l false ∨ s = .light l true)) =
      if ∀ e ∈ lightEdges l, e ∈ G.pathEdgeFinset (σ i) then 1 else 0
  sum_light_count : ∀ l,
    ∑ i : Player,
      (eqItin i).countP (fun s ↦ decide (s = .light l false ∨ s = .light l true)) = lightLoad l
  sum_heavy_count : ∀ h,
    ∑ i : Player,
      (eqItin i).countP (fun s ↦ decide (s = .heavy h false ∨ s = .heavy h true)) = heavyLoad h
  portRep : U → V
  src_zero : ∀ i, zeroProj G (G.src i) = zeroProj G (portRep (src i))
  dst_zero : ∀ i, zeroProj G (G.dst i) = zeroProj G (portRep (dst i))
  heavy_walk : ∀ h, ∃ w : G.graph.Walk (portRep (hu h)) (portRep (hv h)),
    ∀ e ∈ w.edges, 0 < G.cost e → e ∈ heavyEdges h
  light_walk : ∀ l, ∃ w : G.graph.Walk (portRep (lu l)) (portRep (lv l)),
    ∀ e ∈ w.edges, 0 < G.cost e → e ∈ lightEdges l
  opt_walk : ∀ o, ∃ w : G.graph.Walk (portRep (ou o)) (portRep (ov o)),
    ∀ e ∈ w.edges, 0 < G.cost e → e ∈ optEdges o

attribute [instance] CompressedNetwork.finU CompressedNetwork.decU
  CompressedNetwork.finH CompressedNetwork.decH
  CompressedNetwork.finL CompressedNetwork.decL
  CompressedNetwork.finO CompressedNetwork.decO

/-- If a list of nonempty lists has `Nodup` `flatMap`, then their `toFinset`s are `Nodup`. -/
lemma list_map_toFinset_nodup_of_flatMap_nodup {α : Type*} [DecidableEq α]
    (L : List (List α)) (hne : ∀ l ∈ L, l ≠ []) (hnd : L.flatten.Nodup) :
    (L.map List.toFinset).Nodup := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun l hl ↦ hne l (List.mem_cons_of_mem _ hl)) hnd.2.1⟩
    intro hmem
    obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hmem
    have ha_ne : a ≠ [] := hne a (List.mem_cons_self ..)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a ha_ne
    have hxb : x ∈ b := by
      have : x ∈ a.toFinset := List.mem_toFinset.mpr hx
      rw [← hEq] at this
      exact List.mem_toFinset.mp this
    exact hnd.2.2 x hx x (List.mem_flatten.mpr ⟨b, hb, hxb⟩) rfl

/-- For a `Nodup` list `L`, `countP (· == x)` is `1` if `x ∈ L` and `0` otherwise. -/
lemma list_countP_eq_ite_of_nodup {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (x : α) :
    L.countP (fun y ↦ decide (y = x)) = if x ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons, ih hnd.2]
    by_cases hax : a = x
    · subst hax
      simp [hnd.1]
    · simp [hax, Ne.symm hax]

/-- Main compression theorem: for any pure Nash equilibrium `σ`, OPT profile `τ`, and threshold
`thresh`, there exists a `CompressedNetwork G σ τ thresh` with at most `2 n² + 4 n` ports. -/
theorem exists_compressedNetwork (G : ShapleyNetworkGame V Player) (σ τ : G.Profile)
    (hNash : G.IsPureNash σ) (thresh : ℕ) :
    Nonempty (CompressedNetwork G σ τ thresh) := by
  classical
  have : Finite (ZeroComp G) := Finite.of_surjective (zeroProj G) Quot.mk_surjective
  have : Fintype (ZeroComp G) := Fintype.ofFinite (ZeroComp G)
  -- Step 1: Terminal ports
  let U_term : Finset (ZeroComp G) :=
    Finset.univ.image (fun i : Player ↦ zeroProj G (G.src i)) ∪
    Finset.univ.image (fun i : Player ↦ zeroProj G (G.dst i))
  have hU_term_card : U_term.card ≤ 2 * Fintype.card Player := by
    calc U_term.card
        ≤ (Finset.univ.image (fun i : Player ↦ zeroProj G (G.src i))).card +
          (Finset.univ.image (fun i : Player ↦ zeroProj G (G.dst i))).card :=
            Finset.card_union_le _ _
      _ ≤ Fintype.card Player + Fintype.card Player :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * Fintype.card Player := by ring
  -- Step 2: Spanning forest F₀ of optCompGraph G τ, OPT paths, and pruned forest F_τ
  obtain ⟨F₀, hF₀_le, hF₀_acyc, hF₀_reach⟩ := exists_spanning_forest (optCompGraph G τ)
  let optPath₀ : ∀ i : Player, F₀.Walk (zeroProj G (G.src i)) (zeroProj G (G.dst i)) :=
    fun i ↦ (hF₀_reach _ _ (optCompGraph_reachable_endpoints G τ i)).some.toPath.1
  have hoptPath₀_path : ∀ i, (optPath₀ i).IsPath :=
    fun i ↦ (hF₀_reach _ _ (optCompGraph_reachable_endpoints G τ i)).some.toPath.2
  let F_τ : SimpleGraph (ZeroComp G) :=
    { Adj := fun u v ↦ F₀.Adj u v ∧ ∃ i : Player, s(u, v) ∈ (optPath₀ i).edges
      symm := ⟨fun _ _ ⟨hadj, i, hmem⟩ ↦ ⟨hadj.symm, i, by simpa [Sym2.eq_swap] using hmem⟩⟩
      loopless := ⟨fun _ ⟨hadj, _⟩ ↦ hadj.ne rfl⟩ }
  have hF_le : F_τ ≤ F₀ := fun _ _ h ↦ h.1
  have hF_acyc : F_τ.IsAcyclic := by
    intro v c hc
    exact hF₀_acyc (c.mapLe hF_le) (by simpa using hc)
  -- Lift each optPath₀ i into F_τ using Walk.transfer
  let optPath : ∀ i : Player, F_τ.Walk (zeroProj G (G.src i)) (zeroProj G (G.dst i)) :=
    fun i ↦ (optPath₀ i).transfer F_τ (fun e he ↦ by
      rcases e with ⟨u, v⟩
      exact ⟨(optPath₀ i).edges_subset_edgeSet he, i, he⟩)
  have hliftOpt_edges : ∀ i, (optPath i).edges = (optPath₀ i).edges := fun i ↦
    Walk.edges_transfer _ _
  have hoptPath_path : ∀ i, (optPath i).IsPath := by
    intro i
    rw [Walk.isPath_def, Walk.support_transfer]
    exact (hoptPath₀_path i).support_nodup
  -- Every degree-1 vertex of F_τ lies in U_term
  have hdeg1_sub : Finset.univ.filter (fun v : ZeroComp G ↦ F_τ.degree v = 1) ⊆ U_term := by
    intro v hv
    have hdeg1 : F_τ.degree v = 1 := (Finset.mem_filter.mp hv).2
    have hpos : 0 < (F_τ.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg1]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hadj : F_τ.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    obtain ⟨_, i, hi_mem⟩ := hadj
    have hi_edges : s(v, w) ∈ (optPath i).edges := by
      rw [hliftOpt_edges]; exact hi_mem
    have hv_sup : v ∈ (optPath i).support := mem_support_of_mem_edges_mem _ hi_edges (by simp)
    by_cases hsrc : v = zeroProj G (G.src i)
    · rw [hsrc]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · by_cases hdst : v = zeroProj G (G.dst i)
      · rw [hdst]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · exfalso
        obtain ⟨e₁, e₂, hne, he1, he2, hv1, hv2⟩ :=
          path_internal_two_incident_edges (optPath i) (hoptPath_path i) hv_sup hsrc hdst
        have hsub_inc : ({e₁, e₂} : Finset (Sym2 (ZeroComp G))) ⊆ F_τ.incidenceFinset v := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rw [SimpleGraph.mem_incidenceFinset]
          rcases he with rfl | rfl
          · exact ⟨(optPath i).edges_subset_edgeSet he1, hv1⟩
          · exact ⟨(optPath i).edges_subset_edgeSet he2, hv2⟩
        have hcard2 : ({e₁, e₂} : Finset (Sym2 (ZeroComp G))).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
        have hle := Finset.card_le_card hsub_inc
        rw [SimpleGraph.card_incidenceFinset_eq_degree, hdeg1] at hle
        omega
  let optBranchPorts : Finset (ZeroComp G) :=
    Finset.univ.filter (fun v : ZeroComp G ↦ 3 ≤ F_τ.degree v)
  have hoptBranch_card : optBranchPorts.card ≤ 2 * Fintype.card Player := by
    calc optBranchPorts.card
        ≤ (Finset.univ.filter (fun v : ZeroComp G ↦ F_τ.degree v = 1)).card :=
          acyclic_deg_ge_three_le_deg_one F_τ hF_acyc
      _ ≤ U_term.card := Finset.card_le_card hdeg1_sub
      _ ≤ 2 * Fintype.card Player := hU_term_card
  -- Step 3: Combined port set `ports`
  let ports : Finset (ZeroComp G) := U_term ∪ eqBranchPorts G σ hNash ∪ optBranchPorts
  have hports_card : ports.card ≤ 2 * (Fintype.card Player) ^ 2 + 4 * Fintype.card Player := by
    calc ports.card
        ≤ (U_term ∪ eqBranchPorts G σ hNash).card + optBranchPorts.card := Finset.card_union_le _ _
      _ ≤ U_term.card + (eqBranchPorts G σ hNash).card + optBranchPorts.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 * Fintype.card Player + 2 * (Fintype.card Player) ^ 2 + 2 * Fintype.card Player := by
          have := card_eqBranchPorts_le G σ hNash; omega
      _ = 2 * (Fintype.card Player) ^ 2 + 4 * Fintype.card Player := by ring
  have hsrc_port : ∀ i : Player, zeroProj G (G.src i) ∈ ports := fun i ↦
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  have hdst_port : ∀ i : Player, zeroProj G (G.dst i) ∈ ports := fun i ↦
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  have heq_deg : ∀ v ∉ ports, (eqCompGraph G σ).degree v ≤ 2 := by
    intro v hv
    apply eqCompGraph_degree_le_two_of_not_mem G σ hNash
    intro hmem
    exact hv (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
  have hopt_deg : ∀ v ∉ ports, F_τ.degree v ≤ 2 := by
    intro v hv
    by_contra hgt
    push Not at hgt
    exact hv (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
  -- Handle the degenerate empty-player case first
  rcases isEmpty_or_nonempty Player with hEmp | hNE
  · exact ⟨{
      U := {x : ZeroComp G // False}
      card_U_le := by simp
      Heavy := {E : Finset (Sym2 (ZeroComp G)) // False}
      Light := {E : Finset (Sym2 (ZeroComp G)) // False}
      Opt := {E : Finset (Sym2 (ZeroComp G)) // False}
      hu := fun h ↦ h.2.elim
      hv := fun h ↦ h.2.elim
      lu := fun l ↦ l.2.elim
      lv := fun l ↦ l.2.elim
      ou := fun o ↦ o.2.elim
      ov := fun o ↦ o.2.elim
      src := fun i ↦ hEmp.elim i
      dst := fun i ↦ hEmp.elim i
      heavyEdges := fun h ↦ h.2.elim
      lightEdges := fun l ↦ l.2.elim
      optEdges := fun o ↦ o.2.elim
      heavyLoad := fun h ↦ h.2.elim
      lightLoad := fun l ↦ l.2.elim
      heavy_load_gt := fun h ↦ h.2.elim
      light_load_pos := fun l ↦ l.2.elim
      light_load_le := fun l ↦ l.2.elim
      heavy_edges_sub := fun h ↦ h.2.elim
      light_edges_sub := fun l ↦ l.2.elim
      opt_edges_sub := fun o ↦ o.2.elim
      heavy_edge_load := fun h ↦ h.2.elim
      light_edge_load := fun l ↦ l.2.elim
      heavy_disj := fun h ↦ h.2.elim
      light_disj := fun l ↦ l.2.elim
      heavy_light_disj := fun h ↦ h.2.elim
      opt_disj := fun o ↦ o.2.elim
      light_cover := fun e _ hload _ ↦ by
        rw [ShapleyNetworkGame.edgeLoad, Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)] at hload
        omega
      heavy_cover := fun e _ hload ↦ by
        rw [ShapleyNetworkGame.edgeLoad, Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)] at hload
        omega
      opt_edges_in_tau := fun o ↦ o.2.elim
      eqItin := fun i ↦ hEmp.elim i
      optItin := fun i ↦ hEmp.elim i
      eq_chain := fun i ↦ hEmp.elim i
      opt_chain := fun i ↦ hEmp.elim i
      eq_heavy_count_eq := fun i ↦ hEmp.elim i
      eq_light_count_eq := fun i ↦ hEmp.elim i
      sum_light_count := fun l ↦ l.2.elim
      sum_heavy_count := fun h ↦ h.2.elim
      portRep := fun u ↦ u.2.elim
      src_zero := fun i ↦ hEmp.elim i
      dst_zero := fun i ↦ hEmp.elim i
      heavy_walk := fun h ↦ h.2.elim
      light_walk := fun l ↦ l.2.elim
      opt_walk := fun o ↦ o.2.elim
    }⟩
  have : Nonempty Player := hNE
  let defEdge : Sym2 V := s(G.src hNE.some, G.src hNE.some)
  -- Step 4: Original edge witnesses for eqCompGraph and F_τ
  let eqOrigEdge : Sym2 (ZeroComp G) → Sym2 V := fun c ↦
    if h : ∃ e ∈ posEdges G, 0 < G.edgeLoad σ e ∧ zeroProjSym2 G e = c then h.choose else defEdge
  have heqOrig_spec : ∀ {c : Sym2 (ZeroComp G)},
      (∃ i : Player, c ∈ (eqCompWalk G σ hNash i).edges) →
      eqOrigEdge c ∈ posEdges G ∧ 0 < G.edgeLoad σ (eqOrigEdge c) ∧
        zeroProjSym2 G (eqOrigEdge c) = c := by
    intro c ⟨i, hc⟩
    obtain ⟨e, he_edges, hpos, hmap⟩ := (walkToEqCompWalk_edges G σ hNash i (σ i).1 _ c).mp hc
    have he_mem : e ∈ G.pathEdgeFinset (σ i) := (G.mem_pathEdgeFinset _ _).mpr he_edges
    have he_pos : e ∈ posEdges G :=
      (mem_posEdges G e).mpr ⟨(σ i).1.edges_subset_edgeSet he_edges, hpos⟩
    have hex : ∃ e ∈ posEdges G, 0 < G.edgeLoad σ e ∧ zeroProjSym2 G e = c :=
      ⟨e, he_pos, G.edgeLoad_pos_of_mem he_mem, hmap⟩
    simpa only [eqOrigEdge, dite_eq_left hex] using hex.choose_spec
  have heqOrig_eq_of_mem : ∀ {e : Sym2 V}, e ∈ posEdges G → 0 < G.edgeLoad σ e →
      eqOrigEdge (zeroProjSym2 G e) = e := by
    intro e he_pos hload
    have hex : ∃ e' ∈ posEdges G, 0 < G.edgeLoad σ e' ∧ zeroProjSym2 G e' = zeroProjSym2 G e :=
      ⟨e, he_pos, hload, rfl⟩
    have hspec : eqOrigEdge (zeroProjSym2 G e) ∈ posEdges G ∧
        0 < G.edgeLoad σ (eqOrigEdge (zeroProjSym2 G e)) ∧
        zeroProjSym2 G (eqOrigEdge (zeroProjSym2 G e)) = zeroProjSym2 G e := by
      simpa only [eqOrigEdge, dite_eq_left hex] using hex.choose_spec
    have hex1 : ∃ i, eqOrigEdge (zeroProjSym2 G e) ∈ G.pathEdgeFinset (σ i) := by
      rw [ShapleyNetworkGame.edgeLoad, Finset.card_pos] at hspec
      obtain ⟨i, hi⟩ := hspec.2.1; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    have hex2 : ∃ j, e ∈ G.pathEdgeFinset (σ j) := by
      rw [ShapleyNetworkGame.edgeLoad, Finset.card_pos] at hload
      obtain ⟨j, hj⟩ := hload; exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    obtain ⟨i, hi⟩ := hex1
    obtain ⟨j, hj⟩ := hex2
    rcases h1 : eqOrigEdge (zeroProjSym2 G e) with ⟨x₁, y₁⟩
    rcases h2 : e with ⟨x₂, y₂⟩
    rw [h1] at hspec hi
    rw [h2] at he_pos hj hspec
    exact nash_unique_posEdge_between_zeroComps hNash hspec.1 he_pos hi hj hspec.2.2
  have heqOrig_adj : ∀ {u v : ZeroComp G}, (eqCompGraph G σ).Adj u v →
      ∃ x y : V, G.graph.Adj x y ∧ eqOrigEdge s(u, v) = s(x, y) ∧
        zeroProj G x = u ∧ zeroProj G y = v := by
    intro u v hadj
    obtain ⟨_, i, x₀, y₀, hpos0, hmem0, hx0, hy0⟩ := hadj
    have hload0 : 0 < G.edgeLoad σ s(x₀, y₀) := G.edgeLoad_pos_of_mem hmem0
    have hmap0 : zeroProjSym2 G s(x₀, y₀) = s(u, v) := by simp [zeroProjSym2, hx0, hy0]
    have heq : eqOrigEdge s(u, v) = s(x₀, y₀) := by
      rw [← hmap0]; exact heqOrig_eq_of_mem hpos0 hload0
    exact ⟨x₀, y₀, ((mem_posEdges G _).mp hpos0).1, heq, hx0, hy0⟩
  let optOrigEdge : Sym2 (ZeroComp G) → Sym2 V := fun c ↦
    if h : ∃ e ∈ posEdges G, 0 < G.edgeLoad τ e ∧ zeroProjSym2 G e = c then h.choose else defEdge
  have hoptOrig_spec : ∀ {u v : ZeroComp G}, F_τ.Adj u v →
      optOrigEdge s(u, v) ∈ posEdges G ∧ 0 < G.edgeLoad τ (optOrigEdge s(u, v)) ∧
        zeroProjSym2 G (optOrigEdge s(u, v)) = s(u, v) := by
    intro u v hadj
    have hadjO : (optCompGraph G τ).Adj u v := hF₀_le (hF_le hadj)
    obtain ⟨_, i, x, y, hpos, hmem, hx, hy⟩ := hadjO
    have hex : ∃ e ∈ posEdges G, 0 < G.edgeLoad τ e ∧ zeroProjSym2 G e = s(u, v) :=
      ⟨s(x, y), hpos, G.edgeLoad_pos_of_mem hmem, by simp [zeroProjSym2, hx, hy]⟩
    simpa only [optOrigEdge, dite_eq_left hex] using hex.choose_spec
  have hoptOrig_adj : ∀ {u v : ZeroComp G}, F_τ.Adj u v →
      ∃ x y : V, G.graph.Adj x y ∧ optOrigEdge s(u, v) = s(x, y) ∧
        zeroProj G x = u ∧ zeroProj G y = v := by
    intro u v hadj
    obtain ⟨hpos, _, hmap⟩ := hoptOrig_spec hadj
    rcases hE : optOrigEdge s(u, v) with ⟨x, y⟩
    rw [hE] at hpos hmap
    have hxy : G.graph.Adj x y := ((mem_posEdges G _).mp hpos).1
    change s(zeroProj G x, zeroProj G y) = s(u, v) at hmap
    rw [Sym2.eq_iff] at hmap
    rcases hmap with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨x, y, hxy, rfl, hx, hy⟩
    · exact ⟨y, x, hxy.symm, Sym2.eq_swap, hy, hx⟩
  -- Step 5: Split equilibrium walks and OPT paths at `ports`
  let eqSegs : Player → List (PortSegment (eqCompGraph G σ) ports) :=
    fun i ↦ splitWalkAtPorts ports (eqCompWalk G σ hNash i) (hsrc_port i) (hdst_port i)
  let optSegs : Player → List (PortSegment F_τ ports) :=
    fun i ↦ splitWalkAtPorts ports (optPath i) (hsrc_port i) (hdst_port i)
  let allEqSegSets : Finset (Finset (Sym2 (ZeroComp G))) :=
    Finset.univ.biUnion (fun i : Player ↦ ((eqSegs i).map (fun seg ↦ seg.walk.edges.toFinset)).toFinset)
  let allOptSegSets : Finset (Finset (Sym2 (ZeroComp G))) :=
    Finset.univ.biUnion (fun i : Player ↦ ((optSegs i).map (fun seg ↦ seg.walk.edges.toFinset)).toFinset)
  -- Segment properties for eqSegs
  have heqSeg_nonempty : ∀ i, ∀ seg ∈ eqSegs i, seg.walk.edges ≠ [] := by
    intro i seg hseg hemp
    have ⟨_, hne, _, _⟩ := splitWalkAtPorts_mem_spec ports (eqCompWalk G σ hNash i)
      (hsrc_port i) (hdst_port i) (eqCompWalk_isPath G σ hNash i) seg hseg
    rcases seg with ⟨u, v, hu, hv, w⟩
    cases w with
    | nil => exact hne rfl
    | cons _ _ => exact List.cons_ne_nil _ _ hemp
  have heqSeg_unique : ∀ {i₁ i₂ : Player} {s₁ s₂ : PortSegment (eqCompGraph G σ) ports},
      s₁ ∈ eqSegs i₁ → s₂ ∈ eqSegs i₂ →
      ∀ c, c ∈ s₁.walk.edges → c ∈ s₂.walk.edges →
        s(s₁.u, s₁.v) = s(s₂.u, s₂.v) ∧ s₁.walk.edges.toFinset = s₂.walk.edges.toFinset := by
    intro i₁ i₂ s₁ s₂ hs₁ hs₂ c hc1 hc2
    have hsp1 := splitWalkAtPorts_mem_spec ports (eqCompWalk G σ hNash i₁)
      (hsrc_port i₁) (hdst_port i₁) (eqCompWalk_isPath G σ hNash i₁) s₁ hs₁
    have hsp2 := splitWalkAtPorts_mem_spec ports (eqCompWalk G σ hNash i₂)
      (hsrc_port i₂) (hdst_port i₂) (eqCompWalk_isPath G σ hNash i₂) s₂ hs₂
    exact portPath_eq_of_shared_edge_deg_le_two heq_deg s₁.walk s₂.walk
      hsp1.1 hsp2.1 s₁.hu s₁.hv s₂.hu s₂.hv hsp1.2.2.1 hsp2.2.2.1 hc1 hc2
  have hoptSeg_nonempty : ∀ i, ∀ seg ∈ optSegs i, seg.walk.edges ≠ [] := by
    intro i seg hseg hemp
    have ⟨_, hne, _, _⟩ := splitWalkAtPorts_mem_spec ports (optPath i)
      (hsrc_port i) (hdst_port i) (hoptPath_path i) seg hseg
    rcases seg with ⟨u, v, hu, hv, w⟩
    cases w with
    | nil => exact hne rfl
    | cons _ _ => exact List.cons_ne_nil _ _ hemp
  have hoptSeg_unique : ∀ {i₁ i₂ : Player} {s₁ s₂ : PortSegment F_τ ports},
      s₁ ∈ optSegs i₁ → s₂ ∈ optSegs i₂ →
      ∀ c, c ∈ s₁.walk.edges → c ∈ s₂.walk.edges →
        s(s₁.u, s₁.v) = s(s₂.u, s₂.v) ∧ s₁.walk.edges.toFinset = s₂.walk.edges.toFinset := by
    intro i₁ i₂ s₁ s₂ hs₁ hs₂ c hc1 hc2
    have hsp1 := splitWalkAtPorts_mem_spec ports (optPath i₁)
      (hsrc_port i₁) (hdst_port i₁) (hoptPath_path i₁) s₁ hs₁
    have hsp2 := splitWalkAtPorts_mem_spec ports (optPath i₂)
      (hsrc_port i₂) (hdst_port i₂) (hoptPath_path i₂) s₂ hs₂
    exact portPath_eq_of_shared_edge_deg_le_two hopt_deg s₁.walk s₂.walk
      hsp1.1 hsp2.1 s₁.hu s₁.hv s₂.hu s₂.hv hsp1.2.2.1 hsp2.2.2.1 hc1 hc2
  -- Pick a canonical witness segment for every E ∈ allEqSegSets and every E ∈ allOptSegSets
  have heqSet_wit : ∀ E ∈ allEqSegSets, ∃ i : Player, ∃ seg ∈ eqSegs i,
      seg.walk.edges.toFinset = E := by
    intro E hE
    obtain ⟨i, _, hiE⟩ := Finset.mem_biUnion.mp hE
    rw [List.mem_toFinset] at hiE
    obtain ⟨seg, hseg, hEq⟩ := List.mem_map.mp hiE
    exact ⟨i, seg, hseg, hEq⟩
  have hoptSet_wit : ∀ E ∈ allOptSegSets, ∃ i : Player, ∃ seg ∈ optSegs i,
      seg.walk.edges.toFinset = E := by
    intro E hE
    obtain ⟨i, _, hiE⟩ := Finset.mem_biUnion.mp hE
    rw [List.mem_toFinset] at hiE
    obtain ⟨seg, hseg, hEq⟩ := List.mem_map.mp hiE
    exact ⟨i, seg, hseg, hEq⟩
  -- For any E ∈ allEqSegSets, all edges c ∈ E have the same player set (those with a segment = E)
  let segPlayers : Finset (Sym2 (ZeroComp G)) → Finset Player := fun E ↦
    Finset.univ.filter (fun i ↦ ∃ seg ∈ eqSegs i, seg.walk.edges.toFinset = E)
  let segLoad : Finset (Sym2 (ZeroComp G)) → ℕ := fun E ↦ (segPlayers E).card
  have hmem_seg_iff_mem_walk : ∀ {E : Finset (Sym2 (ZeroComp G))}, E ∈ allEqSegSets →
      ∀ c ∈ E, ∀ i : Player,
        c ∈ (eqCompWalk G σ hNash i).edges ↔ ∃ seg ∈ eqSegs i, seg.walk.edges.toFinset = E := by
    intro E hE c hc i
    obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := heqSet_wit E hE
    have hc₀ : c ∈ seg₀.walk.edges := List.mem_toFinset.mp (hE₀.symm ▸ hc)
    constructor
    · intro hci
      rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i) (hsrc_port i) (hdst_port i)] at hci
      obtain ⟨seg, hseg, hcseg⟩ := List.mem_flatMap.mp hci
      have ⟨_, hfin⟩ := heqSeg_unique hseg hseg₀ c hcseg hc₀
      exact ⟨seg, hseg, hfin.trans hE₀⟩
    · rintro ⟨seg, hseg, hEq⟩
      rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i) (hsrc_port i) (hdst_port i)]
      exact List.mem_flatMap.mpr ⟨seg, hseg, List.mem_toFinset.mp (hEq.symm ▸ hc)⟩
  have heqSeg_disj : ∀ {E₁ E₂ : Finset (Sym2 (ZeroComp G))},
      E₁ ∈ allEqSegSets → E₂ ∈ allEqSegSets → E₁ ≠ E₂ → Disjoint E₁ E₂ := by
    intro E₁ E₂ hE₁ hE₂ hne
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨i₁, s₁, hs₁, h1⟩ := heqSet_wit E₁ hE₁
    obtain ⟨i₂, s₂, hs₂, h2⟩ := heqSet_wit E₂ hE₂
    have ⟨_, hfin⟩ := heqSeg_unique hs₁ hs₂ c
      (List.mem_toFinset.mp (h1.symm ▸ hc1)) (List.mem_toFinset.mp (h2.symm ▸ hc2))
    exact hne (h1.symm.trans (hfin.trans h2))
  have hoptSeg_disj : ∀ {E₁ E₂ : Finset (Sym2 (ZeroComp G))},
      E₁ ∈ allOptSegSets → E₂ ∈ allOptSegSets → E₁ ≠ E₂ → Disjoint E₁ E₂ := by
    intro E₁ E₂ hE₁ hE₂ hne
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨i₁, s₁, hs₁, h1⟩ := hoptSet_wit E₁ hE₁
    obtain ⟨i₂, s₂, hs₂, h2⟩ := hoptSet_wit E₂ hE₂
    have ⟨_, hfin⟩ := hoptSeg_unique hs₁ hs₂ c
      (List.mem_toFinset.mp (h1.symm ▸ hc1)) (List.mem_toFinset.mp (h2.symm ▸ hc2))
    exact hne (h1.symm.trans (hfin.trans h2))
  -- Every c ∈ E (for E ∈ allEqSegSets) has eqOrigEdge c with edgeLoad = segLoad E
  have heqEdge_load : ∀ {E : Finset (Sym2 (ZeroComp G))}, E ∈ allEqSegSets →
      ∀ c ∈ E, G.edgeLoad σ (eqOrigEdge c) = segLoad E := by
    intro E hE c hc
    obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := heqSet_wit E hE
    have hci₀ : c ∈ (eqCompWalk G σ hNash i₀).edges := by
      rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₀) (hsrc_port i₀) (hdst_port i₀)]
      exact List.mem_flatMap.mpr ⟨seg₀, hseg₀, List.mem_toFinset.mp (hE₀.symm ▸ hc)⟩
    obtain ⟨hpos, hload, hmap⟩ := heqOrig_spec ⟨i₀, hci₀⟩
    unfold ShapleyNetworkGame.edgeLoad segLoad segPlayers
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← eqCompWalk_mem_edges_iff G σ hNash i hpos hload, hmap]
    exact hmem_seg_iff_mem_walk hE c hc i
  have hsegLoad_pos : ∀ {E : Finset (Sym2 (ZeroComp G))}, E ∈ allEqSegSets → 1 ≤ segLoad E := by
    intro E hE
    obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := heqSet_wit E hE
    have hi₀ : i₀ ∈ segPlayers E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, seg₀, hseg₀, hE₀⟩
    exact Finset.card_pos.mpr ⟨i₀, hi₀⟩
  -- Step 6: Define U, Heavy, Light, Opt and canonical endpoints
  let U := {x : ZeroComp G // x ∈ ports}
  let Heavy := {E : Finset (Sym2 (ZeroComp G)) // E ∈ allEqSegSets ∧ thresh < segLoad E}
  let Light := {E : Finset (Sym2 (ZeroComp G)) // E ∈ allEqSegSets ∧ segLoad E ≤ thresh}
  let Opt := {E : Finset (Sym2 (ZeroComp G)) // E ∈ allOptSegSets}
  let eqWitSeg : ∀ E ∈ allEqSegSets, PortSegment (eqCompGraph G σ) ports :=
    fun E hE ↦ (heqSet_wit E hE).choose_spec.choose
  have heqWitSeg_mem : ∀ E (hE : E ∈ allEqSegSets),
      eqWitSeg E hE ∈ eqSegs (heqSet_wit E hE).choose ∧
      (eqWitSeg E hE).walk.edges.toFinset = E :=
    fun E hE ↦ (heqSet_wit E hE).choose_spec.choose_spec
  let optWitSeg : ∀ E ∈ allOptSegSets, PortSegment F_τ ports :=
    fun E hE ↦ (hoptSet_wit E hE).choose_spec.choose
  have hoptWitSeg_mem : ∀ E (hE : E ∈ allOptSegSets),
      optWitSeg E hE ∈ optSegs (hoptSet_wit E hE).choose ∧
      (optWitSeg E hE).walk.edges.toFinset = E :=
    fun E hE ↦ (hoptSet_wit E hE).choose_spec.choose_spec
  let hu : Heavy → U := fun h ↦ ⟨(eqWitSeg h.1 h.2.1).u, (eqWitSeg h.1 h.2.1).hu⟩
  let hv : Heavy → U := fun h ↦ ⟨(eqWitSeg h.1 h.2.1).v, (eqWitSeg h.1 h.2.1).hv⟩
  let lu : Light → U := fun l ↦ ⟨(eqWitSeg l.1 l.2.1).u, (eqWitSeg l.1 l.2.1).hu⟩
  let lv : Light → U := fun l ↦ ⟨(eqWitSeg l.1 l.2.1).v, (eqWitSeg l.1 l.2.1).hv⟩
  let ou : Opt → U := fun o ↦ ⟨(optWitSeg o.1 o.2).u, (optWitSeg o.1 o.2).hu⟩
  let ov : Opt → U := fun o ↦ ⟨(optWitSeg o.1 o.2).v, (optWitSeg o.1 o.2).hv⟩
  let srcU : Player → U := fun i ↦ ⟨zeroProj G (G.src i), hsrc_port i⟩
  let dstU : Player → U := fun i ↦ ⟨zeroProj G (G.dst i), hdst_port i⟩
  -- Map each segment in eqSegs i to an OrigStep Heavy Light
  let segToOrigStep : ∀ (i : Player) (seg : PortSegment (eqCompGraph G σ) ports),
      seg ∈ eqSegs i → OrigStep Heavy Light := fun i seg hseg ↦
    let E := seg.walk.edges.toFinset
    have hE : E ∈ allEqSegSets := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨seg, hseg, rfl⟩)⟩
    let rev : Bool := decide (seg.u ≠ (eqWitSeg E hE).u)
    if hgt : thresh < segLoad E then
      .heavy ⟨E, hE, hgt⟩ rev
    else
      .light ⟨E, hE, Nat.le_of_not_lt hgt⟩ rev
  -- Check that segToOrigStep has the right src and dst
  have hsegToOrigStep_ends : ∀ (i : Player) (seg : PortSegment (eqCompGraph G σ) ports)
      (hseg : seg ∈ eqSegs i),
      (segToOrigStep i seg hseg).src hu hv lu lv = ⟨seg.u, seg.hu⟩ ∧
      (segToOrigStep i seg hseg).dst hu hv lu lv = ⟨seg.v, seg.hv⟩ := by
    intro i seg hseg
    set E := seg.walk.edges.toFinset
    have hE : E ∈ allEqSegSets := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨seg, hseg, rfl⟩)⟩
    have hne_seg : seg.walk.edges ≠ [] := heqSeg_nonempty i seg hseg
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne_seg
    have hc_wit : c ∈ (eqWitSeg E hE).walk.edges :=
      List.mem_toFinset.mp ((heqWitSeg_mem E hE).2.symm ▸ List.mem_toFinset.mpr hc)
    have ⟨hends, _⟩ := heqSeg_unique hseg (heqWitSeg_mem E hE).1 c hc hc_wit
    rw [Sym2.eq_iff] at hends
    simp only [segToOrigStep]
    split_ifs with hgt
    · by_cases hEq : seg.u = (eqWitSeg E hE).u
      · have hv_eq : seg.v = (eqWitSeg E hE).v := by
          rcases hends with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exfalso
            have hsp := splitWalkAtPorts_mem_spec ports (eqCompWalk G σ hNash i)
              (hsrc_port i) (hdst_port i) (eqCompWalk_isPath G σ hNash i) seg hseg
            exact hsp.2.1 (hEq.trans (h2.symm))
        dsimp only [E] at hEq hv_eq
        simp [OrigStep.src, OrigStep.dst, hu, hv, hEq, hv_eq]
      · have hswap : seg.u = (eqWitSeg E hE).v ∧ seg.v = (eqWitSeg E hE).u := by
          rcases hends with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact absurd h1 hEq
          · exact ⟨h1, h2⟩
        dsimp only [E] at hEq hswap
        simp only [OrigStep.src, OrigStep.dst, hu, hv, hEq, ne_eq, not_false_eq_true,
          decide_true]
        exact ⟨Subtype.ext hswap.1.symm, Subtype.ext hswap.2.symm⟩
    · by_cases hEq : seg.u = (eqWitSeg E hE).u
      · have hv_eq : seg.v = (eqWitSeg E hE).v := by
          rcases hends with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exfalso
            have hsp := splitWalkAtPorts_mem_spec ports (eqCompWalk G σ hNash i)
              (hsrc_port i) (hdst_port i) (eqCompWalk_isPath G σ hNash i) seg hseg
            exact hsp.2.1 (hEq.trans h2.symm)
        dsimp only [E] at hEq hv_eq
        simp [OrigStep.src, OrigStep.dst, lu, lv, hEq, hv_eq]
      · have hswap : seg.u = (eqWitSeg E hE).v ∧ seg.v = (eqWitSeg E hE).u := by
          rcases hends with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact absurd h1 hEq
          · exact ⟨h1, h2⟩
        dsimp only [E] at hEq hswap
        simp only [OrigStep.src, OrigStep.dst, lu, lv, hEq, ne_eq, not_false_eq_true,
          decide_true]
        exact ⟨Subtype.ext hswap.1.symm, Subtype.ext hswap.2.symm⟩
  -- Map each segment in optSegs i to (Opt × Bool)
  let segToOptStep : ∀ (i : Player) (seg : PortSegment F_τ ports),
      seg ∈ optSegs i → Opt × Bool := fun i seg hseg ↦
    let E := seg.walk.edges.toFinset
    have hE : E ∈ allOptSegSets := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨seg, hseg, rfl⟩)⟩
    (⟨E, hE⟩, decide (seg.u ≠ (optWitSeg E hE).u))
  have hsegToOptStep_ends : ∀ (i : Player) (seg : PortSegment F_τ ports)
      (hseg : seg ∈ optSegs i),
      (if (segToOptStep i seg hseg).2 then ov (segToOptStep i seg hseg).1
        else ou (segToOptStep i seg hseg).1) = ⟨seg.u, seg.hu⟩ ∧
      (if (segToOptStep i seg hseg).2 then ou (segToOptStep i seg hseg).1
        else ov (segToOptStep i seg hseg).1) = ⟨seg.v, seg.hv⟩ := by
    intro i seg hseg
    set E := seg.walk.edges.toFinset
    have hE : E ∈ allOptSegSets := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨seg, hseg, rfl⟩)⟩
    have hne_seg : seg.walk.edges ≠ [] := hoptSeg_nonempty i seg hseg
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne_seg
    have hc_wit : c ∈ (optWitSeg E hE).walk.edges :=
      List.mem_toFinset.mp ((hoptWitSeg_mem E hE).2.symm ▸ List.mem_toFinset.mpr hc)
    have ⟨hends, _⟩ := hoptSeg_unique hseg (hoptWitSeg_mem E hE).1 c hc hc_wit
    rw [Sym2.eq_iff] at hends
    simp only [segToOptStep]
    by_cases hEq : seg.u = (optWitSeg E hE).u
    · have hv_eq : seg.v = (optWitSeg E hE).v := by
        rcases hends with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exfalso
          have hsp := splitWalkAtPorts_mem_spec ports (optPath i)
            (hsrc_port i) (hdst_port i) (hoptPath_path i) seg hseg
          exact hsp.2.1 (hEq.trans h2.symm)
      dsimp only [E] at hEq hv_eq
      simp [ou, ov, hEq, hv_eq]
    · have hswap : seg.u = (optWitSeg E hE).v ∧ seg.v = (optWitSeg E hE).u := by
        rcases hends with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact absurd h1 hEq
        · exact ⟨h1, h2⟩
      dsimp only [E] at hEq hswap
      simp only [ou, ov, hEq, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact ⟨Subtype.ext hswap.1.symm, Subtype.ext hswap.2.symm⟩
  -- Define eqItin and optItin via List.attach
  let eqItin : Player → List (OrigStep Heavy Light) :=
    fun i ↦ (eqSegs i).attach.map (fun ⟨seg, hseg⟩ ↦ segToOrigStep i seg hseg)
  let optItin : Player → List (Opt × Bool) :=
    fun i ↦ (optSegs i).attach.map (fun ⟨seg, hseg⟩ ↦ segToOptStep i seg hseg)
  -- Step 7: Edge finsets and Nodup of segment edge sets per player
  let heavyEdges : Heavy → Finset (Sym2 V) := fun h ↦ h.1.image eqOrigEdge
  let lightEdges : Light → Finset (Sym2 V) := fun l ↦ l.1.image eqOrigEdge
  let optEdges : Opt → Finset (Sym2 V) := fun o ↦ o.1.image optOrigEdge
  have heqSegs_nodup : ∀ i : Player, ((eqSegs i).map (fun seg ↦ seg.walk.edges.toFinset)).Nodup := by
    intro i
    have hnd : ((eqSegs i).map (fun seg ↦ seg.walk.edges)).flatten.Nodup := by
      rw [← List.flatMap_def, splitWalkAtPorts_edges]
      exact (eqCompWalk_isPath G σ hNash i).edges_nodup
    have hne : ∀ l ∈ (eqSegs i).map (fun seg ↦ seg.walk.edges), l ≠ [] := by
      intro l hl
      obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp hl
      exact heqSeg_nonempty i seg hseg
    have h := list_map_toFinset_nodup_of_flatMap_nodup _ hne hnd
    simpa [List.map_map, Function.comp_def] using h
  -- Helper: countP on eqItin i for a given E ∈ allEqSegSets
  have hcountP_eqItin_heavy : ∀ (i : Player) (h : Heavy),
      (eqItin i).countP (fun s ↦ decide (s = .heavy h false ∨ s = .heavy h true)) =
        if ∃ seg ∈ eqSegs i, seg.walk.edges.toFinset = h.1 then 1 else 0 := by
    intro i h
    have h1 : (eqItin i).countP (fun s ↦ decide (s = .heavy h false ∨ s = .heavy h true)) =
        ((eqSegs i).map (fun seg ↦ seg.walk.edges.toFinset)).countP (fun E ↦ decide (E = h.1)) := by
      simp only [eqItin, List.countP_map, Function.comp_def]
      have hpred : ∀ x : {seg // seg ∈ eqSegs i},
          decide (segToOrigStep i x.1 x.2 = .heavy h false ∨
            segToOrigStep i x.1 x.2 = .heavy h true) =
          decide (x.1.walk.edges.toFinset = h.1) := by
        rintro ⟨seg, hseg⟩
        simp only [segToOrigStep]
        split_ifs with hgt
        · simp only [OrigStep.heavy.injEq, decide_eq_decide]
          constructor
          · rintro (⟨hEq, _⟩ | ⟨hEq, _⟩) <;> exact congrArg Subtype.val hEq
          · intro hEq
            have hsub : (⟨seg.walk.edges.toFinset, hEq.symm ▸ h.2.1, hgt⟩ : Heavy) = h :=
              Subtype.ext hEq
            cases decide (seg.u ≠ (eqWitSeg seg.walk.edges.toFinset (hEq.symm ▸ h.2.1)).u)
            · exact Or.inl ⟨hsub, rfl⟩
            · exact Or.inr ⟨hsub, rfl⟩
        · have hne : seg.walk.edges.toFinset ≠ h.1 := by
            intro hEq; exact hgt (hEq.symm ▸ h.2.2)
          simp [hne]
      calc ((eqSegs i).attach.countP fun x ↦
              decide (segToOrigStep i x.1 x.2 = .heavy h false ∨
                segToOrigStep i x.1 x.2 = .heavy h true))
          = (eqSegs i).attach.countP (fun x ↦ decide (x.1.walk.edges.toFinset = h.1)) :=
              List.countP_congr (fun x _ ↦ by rw [hpred x])
        _ = (eqSegs i).countP (fun seg ↦ decide (seg.walk.edges.toFinset = h.1)) := by
              have hmap := List.countP_map
                (p := fun seg : PortSegment (eqCompGraph G σ) ports ↦
                  decide (seg.walk.edges.toFinset = h.1))
                (f := Subtype.val) (l := (eqSegs i).attach)
              simpa [List.attach_map_subtype_val, Function.comp_def] using hmap.symm
    rw [h1, list_countP_eq_ite_of_nodup (heqSegs_nodup i) h.1]
    simp only [List.mem_map]
  have hcountP_eqItin_light : ∀ (i : Player) (l : Light),
      (eqItin i).countP (fun s ↦ decide (s = .light l false ∨ s = .light l true)) =
        if ∃ seg ∈ eqSegs i, seg.walk.edges.toFinset = l.1 then 1 else 0 := by
    intro i l
    have h1 : (eqItin i).countP (fun s ↦ decide (s = .light l false ∨ s = .light l true)) =
        ((eqSegs i).map (fun seg ↦ seg.walk.edges.toFinset)).countP (fun E ↦ decide (E = l.1)) := by
      simp only [eqItin, List.countP_map, Function.comp_def]
      have hpred : ∀ x : {seg // seg ∈ eqSegs i},
          decide (segToOrigStep i x.1 x.2 = .light l false ∨
            segToOrigStep i x.1 x.2 = .light l true) =
          decide (x.1.walk.edges.toFinset = l.1) := by
        rintro ⟨seg, hseg⟩
        simp only [segToOrigStep]
        split_ifs with hgt
        · have hne : seg.walk.edges.toFinset ≠ l.1 := by
            intro hEq; have := l.2.2; rw [← hEq] at this; omega
          simp [hne]
        · simp only [OrigStep.light.injEq, decide_eq_decide]
          constructor
          · rintro (⟨hEq, _⟩ | ⟨hEq, _⟩) <;> exact congrArg Subtype.val hEq
          · intro hEq
            have hsub : (⟨seg.walk.edges.toFinset, hEq.symm ▸ l.2.1, Nat.le_of_not_lt hgt⟩ : Light) = l :=
              Subtype.ext hEq
            cases decide (seg.u ≠ (eqWitSeg seg.walk.edges.toFinset (hEq.symm ▸ l.2.1)).u)
            · exact Or.inl ⟨hsub, rfl⟩
            · exact Or.inr ⟨hsub, rfl⟩
      calc ((eqSegs i).attach.countP fun x ↦
              decide (segToOrigStep i x.1 x.2 = .light l false ∨
                segToOrigStep i x.1 x.2 = .light l true))
          = (eqSegs i).attach.countP (fun x ↦ decide (x.1.walk.edges.toFinset = l.1)) :=
              List.countP_congr (fun x _ ↦ by rw [hpred x])
        _ = (eqSegs i).countP (fun seg ↦ decide (seg.walk.edges.toFinset = l.1)) := by
              have hmap := List.countP_map
                (p := fun seg : PortSegment (eqCompGraph G σ) ports ↦
                  decide (seg.walk.edges.toFinset = l.1))
                (f := Subtype.val) (l := (eqSegs i).attach)
              simpa [List.attach_map_subtype_val, Function.comp_def] using hmap.symm
    rw [h1, list_countP_eq_ite_of_nodup (heqSegs_nodup i) l.1]
    simp only [List.mem_map]
  -- Assemble the CompressedNetwork
  refine ⟨{
    U := U
    card_U_le := by simpa [U] using hports_card
    Heavy := Heavy
    Light := Light
    Opt := Opt
    hu := hu
    hv := hv
    lu := lu
    lv := lv
    ou := ou
    ov := ov
    src := srcU
    dst := dstU
    heavyEdges := heavyEdges
    lightEdges := lightEdges
    optEdges := optEdges
    heavyLoad := fun h ↦ segLoad h.1
    lightLoad := fun l ↦ segLoad l.1
    heavy_load_gt := fun h ↦ h.2.2
    light_load_pos := fun l ↦ hsegLoad_pos l.2.1
    light_load_le := fun l ↦ l.2.2
    heavy_edges_sub := by
      intro h e he
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := heqSet_wit h.1 h.2.1
      have hci₀ : c ∈ (eqCompWalk G σ hNash i₀).edges := by
        rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₀) (hsrc_port i₀) (hdst_port i₀)]
        exact List.mem_flatMap.mpr ⟨seg₀, hseg₀, List.mem_toFinset.mp (hE₀.symm ▸ hc)⟩
      exact (heqOrig_spec ⟨i₀, hci₀⟩).1
    light_edges_sub := by
      intro l e he
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := heqSet_wit l.1 l.2.1
      have hci₀ : c ∈ (eqCompWalk G σ hNash i₀).edges := by
        rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₀) (hsrc_port i₀) (hdst_port i₀)]
        exact List.mem_flatMap.mpr ⟨seg₀, hseg₀, List.mem_toFinset.mp (hE₀.symm ▸ hc)⟩
      exact (heqOrig_spec ⟨i₀, hci₀⟩).1
    opt_edges_sub := by
      intro o e he
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := hoptSet_wit o.1 o.2
      have hci₀ : c ∈ seg₀.walk.edges := List.mem_toFinset.mp (hE₀.symm ▸ hc)
      rcases c with ⟨u, v⟩
      have hadj : F_τ.Adj u v := seg₀.walk.edges_subset_edgeSet hci₀
      exact (hoptOrig_spec hadj).1
    heavy_edge_load := by
      intro h e he
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
      exact heqEdge_load h.2.1 c hc
    light_edge_load := by
      intro l e he
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
      exact heqEdge_load l.2.1 c hc
    heavy_disj := by
      intro h₁ h₂ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨c₁, hc1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨c₂, hc2, hEq⟩ := Finset.mem_image.mp he2
      obtain ⟨i₁, s₁, hs₁, hE₁⟩ := heqSet_wit h₁.1 h₁.2.1
      obtain ⟨i₂, s₂, hs₂, hE₂⟩ := heqSet_wit h₂.1 h₂.2.1
      have hci₁ : c₁ ∈ (eqCompWalk G σ hNash i₁).edges := by
        rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₁) (hsrc_port i₁) (hdst_port i₁)]
        exact List.mem_flatMap.mpr ⟨s₁, hs₁, List.mem_toFinset.mp (hE₁.symm ▸ hc1)⟩
      have hci₂ : c₂ ∈ (eqCompWalk G σ hNash i₂).edges := by
        rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₂) (hsrc_port i₂) (hdst_port i₂)]
        exact List.mem_flatMap.mpr ⟨s₂, hs₂, List.mem_toFinset.mp (hE₂.symm ▸ hc2)⟩
      have hcEq : c₁ = c₂ := by
        rw [← (heqOrig_spec ⟨i₁, hci₁⟩).2.2, ← hEq, (heqOrig_spec ⟨i₂, hci₂⟩).2.2]
      exact Finset.disjoint_left.mp
        (heqSeg_disj h₁.2.1 h₂.2.1 (fun h ↦ hne (Subtype.ext h))) hc1 (hcEq ▸ hc2)
    light_disj := by
      intro l₁ l₂ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨c₁, hc1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨c₂, hc2, hEq⟩ := Finset.mem_image.mp he2
      obtain ⟨i₁, s₁, hs₁, hE₁⟩ := heqSet_wit l₁.1 l₁.2.1
      obtain ⟨i₂, s₂, hs₂, hE₂⟩ := heqSet_wit l₂.1 l₂.2.1
      have hci₁ : c₁ ∈ (eqCompWalk G σ hNash i₁).edges := by
        rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₁) (hsrc_port i₁) (hdst_port i₁)]
        exact List.mem_flatMap.mpr ⟨s₁, hs₁, List.mem_toFinset.mp (hE₁.symm ▸ hc1)⟩
      have hci₂ : c₂ ∈ (eqCompWalk G σ hNash i₂).edges := by
        rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₂) (hsrc_port i₂) (hdst_port i₂)]
        exact List.mem_flatMap.mpr ⟨s₂, hs₂, List.mem_toFinset.mp (hE₂.symm ▸ hc2)⟩
      have hcEq : c₁ = c₂ := by
        rw [← (heqOrig_spec ⟨i₁, hci₁⟩).2.2, ← hEq, (heqOrig_spec ⟨i₂, hci₂⟩).2.2]
      exact Finset.disjoint_left.mp
        (heqSeg_disj l₁.2.1 l₂.2.1 (fun h ↦ hne (Subtype.ext h))) hc1 (hcEq ▸ hc2)
    heavy_light_disj := by
      intro h l
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 : G.edgeLoad σ e = segLoad h.1 := by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he1; exact heqEdge_load h.2.1 c hc
      have h2 : G.edgeLoad σ e = segLoad l.1 := by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he2; exact heqEdge_load l.2.1 c hc
      have hgt := h.2.2; have hle := l.2.2; omega
    opt_disj := by
      intro o₁ o₂ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨c₁, hc1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨c₂, hc2, hEq⟩ := Finset.mem_image.mp he2
      obtain ⟨i₁, s₁, hs₁, hE₁⟩ := hoptSet_wit o₁.1 o₁.2
      obtain ⟨i₂, s₂, hs₂, hE₂⟩ := hoptSet_wit o₂.1 o₂.2
      have hci₁ : c₁ ∈ s₁.walk.edges := List.mem_toFinset.mp (hE₁.symm ▸ hc1)
      have hci₂ : c₂ ∈ s₂.walk.edges := List.mem_toFinset.mp (hE₂.symm ▸ hc2)
      rcases c₁ with ⟨u₁, v₁⟩
      rcases c₂ with ⟨u₂, v₂⟩
      have hadj₁ : F_τ.Adj u₁ v₁ := s₁.walk.edges_subset_edgeSet hci₁
      have hadj₂ : F_τ.Adj u₂ v₂ := s₂.walk.edges_subset_edgeSet hci₂
      have hcEq : s(u₁, v₁) = s(u₂, v₂) := by
        rw [← (hoptOrig_spec hadj₁).2.2, ← hEq, (hoptOrig_spec hadj₂).2.2]
      exact Finset.disjoint_left.mp
        (hoptSeg_disj o₁.2 o₂.2 (fun h ↦ hne (Subtype.ext h))) hc1
        (by change s(u₁, v₁) ∈ o₂.1; rw [hcEq]; exact hc2)
    light_cover := by
      intro e he_pos hpos_load hle
      have hpos0 : 0 < G.edgeLoad σ e := by omega
      have hex : ∃ i : Player, e ∈ G.pathEdgeFinset (σ i) := by
        rw [ShapleyNetworkGame.edgeLoad, Finset.card_pos] at hpos0
        obtain ⟨i, hi⟩ := hpos0; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      obtain ⟨i, hi⟩ := hex
      have hc_walk : zeroProjSym2 G e ∈ (eqCompWalk G σ hNash i).edges :=
        (eqCompWalk_mem_edges_iff G σ hNash i he_pos hpos0).mpr hi
      rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i) (hsrc_port i) (hdst_port i)] at hc_walk
      obtain ⟨seg, hseg, hcseg⟩ := List.mem_flatMap.mp hc_walk
      set E := seg.walk.edges.toFinset
      have hE : E ∈ allEqSegSets := Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨seg, hseg, rfl⟩)⟩
      have hload_eq : segLoad E = G.edgeLoad σ e := by
        rw [← heqEdge_load hE (zeroProjSym2 G e) (List.mem_toFinset.mpr hcseg),
          heqOrig_eq_of_mem he_pos hpos0]
      refine ⟨⟨E, hE, hload_eq.symm ▸ hle⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨zeroProjSym2 G e, List.mem_toFinset.mpr hcseg,
        heqOrig_eq_of_mem he_pos hpos0⟩
    heavy_cover := by
      intro e he_pos hgt
      have hpos_load : 0 < G.edgeLoad σ e := by omega
      have hex : ∃ i : Player, e ∈ G.pathEdgeFinset (σ i) := by
        rw [ShapleyNetworkGame.edgeLoad, Finset.card_pos] at hpos_load
        obtain ⟨i, hi⟩ := hpos_load; exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      obtain ⟨i, hi⟩ := hex
      have hc_walk : zeroProjSym2 G e ∈ (eqCompWalk G σ hNash i).edges :=
        (eqCompWalk_mem_edges_iff G σ hNash i he_pos hpos_load).mpr hi
      rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i) (hsrc_port i) (hdst_port i)] at hc_walk
      obtain ⟨seg, hseg, hcseg⟩ := List.mem_flatMap.mp hc_walk
      set E := seg.walk.edges.toFinset
      have hE : E ∈ allEqSegSets := Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨seg, hseg, rfl⟩)⟩
      have hload_eq : segLoad E = G.edgeLoad σ e := by
        rw [← heqEdge_load hE (zeroProjSym2 G e) (List.mem_toFinset.mpr hcseg),
          heqOrig_eq_of_mem he_pos hpos_load]
      refine ⟨⟨E, hE, hload_eq.symm ▸ hgt⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨zeroProjSym2 G e, List.mem_toFinset.mpr hcseg,
        heqOrig_eq_of_mem he_pos hpos_load⟩
    opt_edges_in_tau := by
      intro o e he
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := hoptSet_wit o.1 o.2
      have hci₀ : c ∈ seg₀.walk.edges := List.mem_toFinset.mp (hE₀.symm ▸ hc)
      rcases c with ⟨u, v⟩
      exact (hoptOrig_spec (seg₀.walk.edges_subset_edgeSet hci₀)).2.1
    eqItin := eqItin
    optItin := optItin
    eq_chain := by
      intro i
      have hchain := splitWalkAtPorts_chain ports (eqCompWalk G σ hNash i)
        (hsrc_port i) (hdst_port i)
      have hgen : ∀ (L : List (PortSegment (eqCompGraph G σ) ports))
          (hL : ∀ seg ∈ L, seg ∈ eqSegs i) (a b : ZeroComp G) (ha : a ∈ ports) (hb : b ∈ ports),
          IsPortSegChain a b L →
          IsOrigChain hu hv lu lv ⟨a, ha⟩ ⟨b, hb⟩
            (L.attach.map (fun ⟨seg, hs⟩ ↦ segToOrigStep i seg (hL seg hs))) := by
        intro L
        induction L with
        | nil =>
          intro _ a b ha hb hch
          simp only [List.attach_nil, List.map_nil, IsOrigChain]
          exact Subtype.ext hch
        | cons seg rest ih =>
          intro hL a b ha hb hch
          simp only [List.attach_cons, List.map_cons, List.map_map, IsOrigChain]
          have hseg_mem := hL seg (List.mem_cons_self ..)
          obtain ⟨hs_u, hs_v⟩ := hsegToOrigStep_ends i seg hseg_mem
          refine ⟨hs_u.trans (Subtype.ext hch.1), ?_⟩
          rw [hs_v]
          have := ih (fun s hs ↦ hL s (List.mem_cons_of_mem _ hs)) seg.v b seg.hv hb hch.2
          simpa [Function.comp_def] using this
      exact hgen (eqSegs i) (fun _ h ↦ h) _ _ (hsrc_port i) (hdst_port i) hchain
    opt_chain := by
      intro i
      have hchain := splitWalkAtPorts_chain ports (optPath i) (hsrc_port i) (hdst_port i)
      have hgen : ∀ (L : List (PortSegment F_τ ports))
          (hL : ∀ seg ∈ L, seg ∈ optSegs i) (a b : ZeroComp G) (ha : a ∈ ports) (hb : b ∈ ports),
          IsPortSegChain a b L →
          IsOptChain ou ov Finset.univ ⟨a, ha⟩ ⟨b, hb⟩
            (L.attach.map (fun ⟨seg, hs⟩ ↦ segToOptStep i seg (hL seg hs))) := by
        intro L
        induction L with
        | nil =>
          intro _ a b ha hb hch
          simp only [List.attach_nil, List.map_nil, IsOptChain]
          exact ⟨Subtype.ext hch, Finset.mem_univ _⟩
        | cons seg rest ih =>
          intro hL a b ha hb hch
          simp only [List.attach_cons, List.map_cons, List.map_map, IsOptChain]
          have hseg_mem := hL seg (List.mem_cons_self ..)
          obtain ⟨hs_u, hs_v⟩ := hsegToOptStep_ends i seg hseg_mem
          refine ⟨Finset.mem_univ _, hs_u.trans (Subtype.ext hch.1), ?_⟩
          rw [hs_v]
          have := ih (fun s hs ↦ hL s (List.mem_cons_of_mem _ hs)) seg.v b seg.hv hb hch.2
          simpa [Function.comp_def] using this
      exact hgen (optSegs i) (fun _ h ↦ h) _ _ (hsrc_port i) (hdst_port i) hchain
    eq_heavy_count_eq := by
      intro i h
      rw [hcountP_eqItin_heavy i h]
      have hiff : (∃ seg ∈ eqSegs i, seg.walk.edges.toFinset = h.1) ↔
          ∀ e ∈ heavyEdges h, e ∈ G.pathEdgeFinset (σ i) := by
        constructor
        · rintro ⟨seg, hseg, hEq⟩ e he
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := heqSet_wit h.1 h.2.1
          have hci₀ : c ∈ (eqCompWalk G σ hNash i₀).edges := by
            rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₀) (hsrc_port i₀) (hdst_port i₀)]
            exact List.mem_flatMap.mpr ⟨seg₀, hseg₀, List.mem_toFinset.mp (hE₀.symm ▸ hc)⟩
          obtain ⟨hpos, hload, hmap⟩ := heqOrig_spec ⟨i₀, hci₀⟩
          rw [← eqCompWalk_mem_edges_iff G σ hNash i hpos hload, hmap]
          exact (hmem_seg_iff_mem_walk h.2.1 c hc i).mpr ⟨seg, hseg, hEq⟩
        · intro hall
          obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := heqSet_wit h.1 h.2.1
          obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (heqSeg_nonempty i₀ seg₀ hseg₀)
          have hcE : c ∈ h.1 := hE₀ ▸ List.mem_toFinset.mpr hc
          have hci₀ : c ∈ (eqCompWalk G σ hNash i₀).edges := by
            rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₀) (hsrc_port i₀) (hdst_port i₀)]
            exact List.mem_flatMap.mpr ⟨seg₀, hseg₀, hc⟩
          obtain ⟨hpos, hload, hmap⟩ := heqOrig_spec ⟨i₀, hci₀⟩
          have he_mem : eqOrigEdge c ∈ G.pathEdgeFinset (σ i) :=
            hall _ (Finset.mem_image.mpr ⟨c, hcE, rfl⟩)
          have hc_i : c ∈ (eqCompWalk G σ hNash i).edges := by
            rw [← hmap]; exact (eqCompWalk_mem_edges_iff G σ hNash i hpos hload).mpr he_mem
          exact (hmem_seg_iff_mem_walk h.2.1 c hcE i).mp hc_i
      by_cases hp : ∃ seg ∈ eqSegs i, seg.walk.edges.toFinset = h.1
      · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (mt hiff.mpr hp)]
    eq_light_count_eq := by
      intro i l
      rw [hcountP_eqItin_light i l]
      have hiff : (∃ seg ∈ eqSegs i, seg.walk.edges.toFinset = l.1) ↔
          ∀ e ∈ lightEdges l, e ∈ G.pathEdgeFinset (σ i) := by
        constructor
        · rintro ⟨seg, hseg, hEq⟩ e he
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := heqSet_wit l.1 l.2.1
          have hci₀ : c ∈ (eqCompWalk G σ hNash i₀).edges := by
            rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₀) (hsrc_port i₀) (hdst_port i₀)]
            exact List.mem_flatMap.mpr ⟨seg₀, hseg₀, List.mem_toFinset.mp (hE₀.symm ▸ hc)⟩
          obtain ⟨hpos, hload, hmap⟩ := heqOrig_spec ⟨i₀, hci₀⟩
          rw [← eqCompWalk_mem_edges_iff G σ hNash i hpos hload, hmap]
          exact (hmem_seg_iff_mem_walk l.2.1 c hc i).mpr ⟨seg, hseg, hEq⟩
        · intro hall
          obtain ⟨i₀, seg₀, hseg₀, hE₀⟩ := heqSet_wit l.1 l.2.1
          obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (heqSeg_nonempty i₀ seg₀ hseg₀)
          have hcE : c ∈ l.1 := hE₀ ▸ List.mem_toFinset.mpr hc
          have hci₀ : c ∈ (eqCompWalk G σ hNash i₀).edges := by
            rw [← splitWalkAtPorts_edges ports (eqCompWalk G σ hNash i₀) (hsrc_port i₀) (hdst_port i₀)]
            exact List.mem_flatMap.mpr ⟨seg₀, hseg₀, hc⟩
          obtain ⟨hpos, hload, hmap⟩ := heqOrig_spec ⟨i₀, hci₀⟩
          have he_mem : eqOrigEdge c ∈ G.pathEdgeFinset (σ i) :=
            hall _ (Finset.mem_image.mpr ⟨c, hcE, rfl⟩)
          have hc_i : c ∈ (eqCompWalk G σ hNash i).edges := by
            rw [← hmap]; exact (eqCompWalk_mem_edges_iff G σ hNash i hpos hload).mpr he_mem
          exact (hmem_seg_iff_mem_walk l.2.1 c hcE i).mp hc_i
      by_cases hp : ∃ seg ∈ eqSegs i, seg.walk.edges.toFinset = l.1
      · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (mt hiff.mpr hp)]
    sum_light_count := by
      intro l
      simp_rw [hcountP_eqItin_light]
      rw [← Finset.card_filter]
    sum_heavy_count := by
      intro h
      simp_rw [hcountP_eqItin_heavy]
      rw [← Finset.card_filter]
    portRep := fun u ↦ zeroRep G u.1
    src_zero := fun i ↦ (zeroProj_zeroRep G (zeroProj G (G.src i))).symm
    dst_zero := fun i ↦ (zeroProj_zeroRep G (zeroProj G (G.dst i))).symm
    heavy_walk := by
      intro h
      obtain ⟨wG, hwG⟩ := lift_compWalk_to_orig G eqOrigEdge heqOrig_adj (eqWitSeg h.1 h.2.1).walk
      refine ⟨wG, fun e he hpos ↦ ?_⟩
      obtain ⟨c, hc, rfl⟩ := hwG e he hpos
      exact Finset.mem_image.mpr
        ⟨c, (heqWitSeg_mem h.1 h.2.1).2 ▸ List.mem_toFinset.mpr hc, rfl⟩
    light_walk := by
      intro l
      obtain ⟨wG, hwG⟩ := lift_compWalk_to_orig G eqOrigEdge heqOrig_adj (eqWitSeg l.1 l.2.1).walk
      refine ⟨wG, fun e he hpos ↦ ?_⟩
      obtain ⟨c, hc, rfl⟩ := hwG e he hpos
      exact Finset.mem_image.mpr
        ⟨c, (heqWitSeg_mem l.1 l.2.1).2 ▸ List.mem_toFinset.mpr hc, rfl⟩
    opt_walk := by
      intro o
      obtain ⟨wG, hwG⟩ := lift_compWalk_to_orig G optOrigEdge hoptOrig_adj (optWitSeg o.1 o.2).walk
      refine ⟨wG, fun e he hpos ↦ ?_⟩
      obtain ⟨c, hc, rfl⟩ := hwG e he hpos
      exact Finset.mem_image.mpr
        ⟨c, (hoptWitSeg_mem o.1 o.2).2 ▸ List.mem_toFinset.mpr hc, rfl⟩
  }⟩

end CompressedNetworkConstruction

end TruthMines.Results.ShapleyPoSLogLog
