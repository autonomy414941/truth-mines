import TruthMines.UndirectedShapleyPoSAsymptotics.Homogenization

/-!
# General-Graph Branching Steiner Contraction Theorem

In Freeman, Haney, and Panigrahi (*WINE* 2016 / `arXiv:1610.06515`, Section 4), close-vertex
absorption bounds all equilibrium tree edges with `cost(e_v) ≥ 64 · dist_G(v, V(T★))` by `O(OPT)`
in *arbitrary* undirected graphs, whereas far-Steiner charging (`Lemma 11`) required
*quasi-bipartiteness* (no edges between two Steiner nonterminals) so that every Steiner vertex has a
terminal child in `V(T★)`.

This module eliminates the quasi-bipartite hypothesis across the entire contraction regime
`cost(E_v) ≤ γ · dist_G(v, U)` (`0 ≤ γ < 1`) on arbitrary undirected graphs:

1. **Exact Shortest-Walk Distance `distToVertexSet`**: Defined directly on `G.graph` as
   `sInf {G.walkCost w | u ∈ U, w : G.graph.Walk v u}`, with machine-checked nonnegativity,
   vanishing on `U`, and walk-reversal triangle inequality (`distToVertexSet_parent_le_child`).
2. **Branching Steiner Contraction (`steiner_branching_contraction_bound`)**: After contracting
   unbranched degree-2 nonterminal chains into super-edge walks `W u : G.graph.Walk u (parent u)`,
   every remaining nonterminal `v ∈ C` has at least `2` children in the tree. Averaging the
   triangle inequality across `≥ 2` children gains a factor of `1 / 2`, which beats `(1 + γ)`
   whenever `γ < 1` and telescopes across arbitrary Steiner-to-Steiner trees to
   `∑_{v ∈ C} walkCost(W v) ≤ ((1 + γ) / (1 - γ)) ∑_{w ∈ B \ C} (dist_G(w, U) + walkCost(W w))`.
3. **Explicit `γ = 1/2` Factor-`9` Bound (`far_steiner_superEdges_le_nine_mul_close`)**: Every
   far-Steiner forest with `walkCost(W v) ≤ (1/2) dist_G(v, U)` has total cost at most `9` times the
   cost of its `1/2`-close or terminal bottom boundary, isolating the entire general-multicast gap
   to the bounded-aspect-ratio band `(1/2) dist_G(v, V(T★)) < cost(E_v) ≤ 64 dist_G(v, V(T★))`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-! ## 1. Shortest-Walk Distance to a Reference Vertex Set -/

lemma walkCost_nonneg {u v : V} (w : G.graph.Walk u v) : 0 ≤ G.walkCost w := by
  induction w with
  | nil => simp [walkCost]
  | cons _ _ ih =>
    unfold walkCost
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons]
    exact add_nonneg (G.cost_nonneg _) ih

lemma walkCost_append {u v z : V} (w₁ : G.graph.Walk u v) (w₂ : G.graph.Walk v z) :
    G.walkCost (w₁.append w₂) = G.walkCost w₁ + G.walkCost w₂ := by
  unfold walkCost
  rw [Walk.edges_append, List.map_append, List.sum_append]

lemma walkCost_reverse {u v : V} (w : G.graph.Walk u v) :
    G.walkCost w.reverse = G.walkCost w := by
  unfold walkCost
  rw [Walk.edges_reverse, List.map_reverse, List.sum_reverse]

/-- Set of walk lengths from `v` to vertices in `U`. -/
def walkCostSetTo (U : Set V) (v : V) : Set ℝ :=
  {c : ℝ | ∃ u ∈ U, ∃ w : G.graph.Walk v u, c = G.walkCost w}

/-- Shortest-walk distance `δ_U(v) = dist_G(v, U)` from `v` to a vertex set `U` in `G.graph`. -/
noncomputable def distToVertexSet (U : Set V) (v : V) : ℝ :=
  sInf (G.walkCostSetTo U v)

lemma walkCostSetTo_bddBelow (U : Set V) (v : V) : BddBelow (G.walkCostSetTo U v) :=
  ⟨0, by rintro _ ⟨_, _, w, rfl⟩; exact G.walkCost_nonneg w⟩

lemma distToVertexSet_nonneg (U : Set V) (v : V) : 0 ≤ G.distToVertexSet U v := by
  unfold distToVertexSet
  by_cases hne : (G.walkCostSetTo U v).Nonempty
  · exact le_csInf hne (by rintro _ ⟨_, _, w, rfl⟩; exact G.walkCost_nonneg w)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma distToVertexSet_le_walkCost {U : Set V} {v u : V} (hu : u ∈ U) (w : G.graph.Walk v u) :
    G.distToVertexSet U v ≤ G.walkCost w :=
  csInf_le (G.walkCostSetTo_bddBelow U v) ⟨u, hu, w, rfl⟩

lemma distToVertexSet_eq_zero_of_mem {U : Set V} {v : V} (hv : v ∈ U) :
    G.distToVertexSet U v = 0 := by
  apply le_antisymm _ (G.distToVertexSet_nonneg U v)
  exact (G.distToVertexSet_le_walkCost hv Walk.nil).trans_eq (G.walkCost_nil v)

/-- Triangle inequality for `distToVertexSet` along any walk `w : G.graph.Walk v u` whenever `u` can
reach `U` in `G.graph`. -/
theorem distToVertexSet_le_add_walkCost {U : Set V} {v u : V}
    (hreach : ∃ z ∈ U, G.graph.Reachable u z) (w : G.graph.Walk v u) :
    G.distToVertexSet U v ≤ G.distToVertexSet U u + G.walkCost w := by
  rcases hreach with ⟨z, hzU, ⟨p₀⟩⟩
  have hne : (G.walkCostSetTo U u).Nonempty := ⟨G.walkCost p₀, z, hzU, p₀, rfl⟩
  have hsub : G.distToVertexSet U v - G.walkCost w ≤ G.distToVertexSet U u := by
    apply le_csInf hne
    rintro _ ⟨z', hz'U, p, rfl⟩
    have hvp := G.distToVertexSet_le_walkCost hz'U (w.append p)
    rw [G.walkCost_append] at hvp
    linarith
  linarith

/-- Reversing a child-to-parent walk `W : G.graph.Walk u p` yields
`distToVertexSet U p ≤ distToVertexSet U u + walkCost W`. -/
lemma distToVertexSet_parent_le_child {U : Set V} {u p : V}
    (hreach : ∃ z ∈ U, G.graph.Reachable u z) (W : G.graph.Walk u p) :
    G.distToVertexSet U p ≤ G.distToVertexSet U u + G.walkCost W := by
  have h := G.distToVertexSet_le_add_walkCost hreach W.reverse
  rwa [G.walkCost_reverse] at h

/-! ## 2. Branching Steiner Contraction Without Quasi-Bipartiteness -/

/-- **General-Graph Branching Steiner Contraction Theorem**:
Let `B : Finset V` be a finite set of non-root vertices in a degree-2-contracted rooted forest with
parent map `parent : V → V` and super-edge walks `W : ∀ u, G.graph.Walk u (parent u)`. For any
subset `C ⊆ B` of branching vertices (`2 ≤ |(B.filter (parent · = v))|`) whose super-edge costs
satisfy `walkCost (W v) ≤ γ · distToVertexSet U v` with `0 ≤ γ < 1`,
`∑_{v ∈ C} walkCost(W v) ≤ ((1 + γ) / (1 - γ)) ∑_{w ∈ B \ C} (distToVertexSet U w + walkCost(W w))`. -/
theorem steiner_branching_contraction_bound
    (U : Set V) (B C : Finset V) (hCB : C ⊆ B)
    (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hreach : ∀ u ∈ B, ∃ z ∈ U, G.graph.Reachable u z)
    (hbranch : ∀ v ∈ C, 2 ≤ (B.filter fun u ↦ parent u = v).card)
    {γ : ℝ} (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1)
    (hfar : ∀ v ∈ C, G.walkCost (W v) ≤ γ * G.distToVertexSet U v) :
    (∑ v ∈ C, G.walkCost (W v)) ≤
      ((1 + γ) / (1 - γ)) *
        ∑ w ∈ B \ C, (G.distToVertexSet U w + G.walkCost (W w)) := by
  let Φd : V → ℝ := fun u ↦ G.distToVertexSet U u + G.walkCost (W u)
  have hΦd_nn : ∀ u : V, 0 ≤ Φd u :=
    fun u ↦ add_nonneg (G.distToVertexSet_nonneg U u) (G.walkCost_nonneg (W u))
  have hv_bound :
      ∀ v ∈ C, Φd v ≤ ((1 + γ) / 2) * ∑ u ∈ B.filter (fun u ↦ parent u = v), Φd u := by
    intro v hvC
    let Ch := B.filter fun u ↦ parent u = v
    have hcard_ge : (2 : ℝ) ≤ (Ch.card : ℝ) := by exact_mod_cast hbranch v hvC
    have hchild_le : ∀ u ∈ Ch, G.distToVertexSet U v ≤ Φd u := by
      intro u huCh
      rcases mem_filter.mp huCh with ⟨huB, hpar⟩
      have htri := G.distToVertexSet_parent_le_child (hreach u huB) (W u)
      rw [← hpar]
      exact htri
    have h2dist :
        2 * G.distToVertexSet U v ≤ ∑ u ∈ Ch, Φd u := by
      calc 2 * G.distToVertexSet U v
          ≤ (Ch.card : ℝ) * G.distToVertexSet U v :=
            mul_le_mul_of_nonneg_right hcard_ge (G.distToVertexSet_nonneg U v)
        _ = ∑ _u ∈ Ch, G.distToVertexSet U v := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Ch, Φd u := sum_le_sum hchild_le
    have hΦv_le : Φd v ≤ (1 + γ) * G.distToVertexSet U v := by
      dsimp only [Φd]
      have hf := hfar v hvC
      linarith
    have h1γ_nn : 0 ≤ (1 + γ) / 2 := by linarith
    calc Φd v
        ≤ (1 + γ) * G.distToVertexSet U v := hΦv_le
      _ = ((1 + γ) / 2) * (2 * G.distToVertexSet U v) := by ring
      _ ≤ ((1 + γ) / 2) * ∑ u ∈ Ch, Φd u :=
          mul_le_mul_of_nonneg_left h2dist h1γ_nn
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
  have hwalk_le_Φd : (∑ v ∈ C, G.walkCost (W v)) ≤ ∑ v ∈ C, Φd v := by
    apply sum_le_sum
    intro v _
    dsimp only [Φd]
    linarith [G.distToVertexSet_nonneg U v]
  exact hwalk_le_Φd.trans hcancel

/-- **Closed-Form Boundary Charging Corollary (`(1 + γ)² / (γ (1 - γ))`)**:
When every bottom-boundary node `w ∈ B \ C` is either in `U` (e.g. a terminal in `V(T★)`) or
`γ`-close (`γ · distToVertexSet U w ≤ walkCost (W w)` for `0 < γ < 1`), the total cost of all far
branching Steiner super-edges in `C` is at most `((1 + γ)² / (γ (1 - γ))) · ∑_{w ∈ B \ C} walkCost(W w)`. -/
theorem far_steiner_superEdges_le_mul_close
    (U : Set V) (B C : Finset V) (hCB : C ⊆ B)
    (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hreach : ∀ u ∈ B, ∃ z ∈ U, G.graph.Reachable u z)
    (hbranch : ∀ v ∈ C, 2 ≤ (B.filter fun u ↦ parent u = v).card)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1)
    (hfar : ∀ v ∈ C, G.walkCost (W v) ≤ γ * G.distToVertexSet U v)
    (hclose : ∀ w ∈ B \ C, w ∈ U ∨ γ * G.distToVertexSet U w ≤ G.walkCost (W w)) :
    (∑ v ∈ C, G.walkCost (W v)) ≤
      ((1 + γ) ^ 2 / (γ * (1 - γ))) * ∑ w ∈ B \ C, G.walkCost (W w) := by
  have hbase := G.steiner_branching_contraction_bound U B C hCB parent W hreach hbranch
    hγ_pos.le hγ_lt hfar
  have hbound_w :
      ∀ w ∈ B \ C,
        G.distToVertexSet U w + G.walkCost (W w) ≤ ((1 + γ) / γ) * G.walkCost (W w) := by
    intro w hw
    have hdist_le : G.distToVertexSet U w ≤ (1 / γ) * G.walkCost (W w) := by
      rcases hclose w hw with hwU | hcl
      · rw [G.distToVertexSet_eq_zero_of_mem hwU]
        exact mul_nonneg (by positivity) (G.walkCost_nonneg (W w))
      · rw [one_div_mul_eq_div, le_div_iff₀ hγ_pos]
        linarith
    have halg : (1 / γ) * G.walkCost (W w) + G.walkCost (W w) = ((1 + γ) / γ) * G.walkCost (W w) := by
      have hne : γ ≠ 0 := hγ_pos.ne'
      field_simp
    linarith
  have hsum_w :
      (∑ w ∈ B \ C, (G.distToVertexSet U w + G.walkCost (W w))) ≤
        ((1 + γ) / γ) * ∑ w ∈ B \ C, G.walkCost (W w) := by
    calc (∑ w ∈ B \ C, (G.distToVertexSet U w + G.walkCost (W w)))
        ≤ ∑ w ∈ B \ C, ((1 + γ) / γ) * G.walkCost (W w) := sum_le_sum hbound_w
      _ = ((1 + γ) / γ) * ∑ w ∈ B \ C, G.walkCost (W w) := (mul_sum _ _ _).symm
  have hpos_coeff : 0 ≤ (1 + γ) / (1 - γ) := div_nonneg (by linarith) (by linarith)
  have hcoeff_eq :
      ((1 + γ) / (1 - γ)) * ((1 + γ) / γ) = (1 + γ) ^ 2 / (γ * (1 - γ)) := by
    have hne1 : 1 - γ ≠ 0 := by linarith
    have hne2 : γ ≠ 0 := hγ_pos.ne'
    field_simp
  calc (∑ v ∈ C, G.walkCost (W v))
      ≤ ((1 + γ) / (1 - γ)) * ∑ w ∈ B \ C, (G.distToVertexSet U w + G.walkCost (W w)) := hbase
    _ ≤ ((1 + γ) / (1 - γ)) * (((1 + γ) / γ) * ∑ w ∈ B \ C, G.walkCost (W w)) :=
        mul_le_mul_of_nonneg_left hsum_w hpos_coeff
    _ = ((1 + γ) ^ 2 / (γ * (1 - γ))) * ∑ w ∈ B \ C, G.walkCost (W w) := by
        rw [← mul_assoc, hcoeff_eq]

/-- At `γ = 1/2`, every far branching Steiner forest (`walkCost(W v) ≤ (1/2) dist_G(v, U)`) in an
arbitrary undirected graph has total cost at most `9` times the cost of its `1/2`-close or terminal
bottom boundary. -/
theorem far_steiner_superEdges_le_nine_mul_close
    (U : Set V) (B C : Finset V) (hCB : C ⊆ B)
    (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hreach : ∀ u ∈ B, ∃ z ∈ U, G.graph.Reachable u z)
    (hbranch : ∀ v ∈ C, 2 ≤ (B.filter fun u ↦ parent u = v).card)
    (hfar : ∀ v ∈ C, G.walkCost (W v) ≤ (1 / 2 : ℝ) * G.distToVertexSet U v)
    (hclose : ∀ w ∈ B \ C, w ∈ U ∨ (1 / 2 : ℝ) * G.distToVertexSet U w ≤ G.walkCost (W w)) :
    (∑ v ∈ C, G.walkCost (W v)) ≤ 9 * ∑ w ∈ B \ C, G.walkCost (W w) := by
  have h := G.far_steiner_superEdges_le_mul_close U B C hCB parent W hreach hbranch
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hfar hclose
  have h9 : ((1 + (1 / 2 : ℝ)) ^ 2 / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))) = 9 := by norm_num
  rwa [h9] at h

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
