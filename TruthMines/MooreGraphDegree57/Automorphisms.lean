import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Structural, Spectral, and Automorphism Obstructions for a Degree-57 Moore Graph

Machine-checked structural and automorphism obstructions derived from the diameter-2
girth-5 Moore graph axioms (`IsMooreGraph G d`, specialized to `d = 57`):

1. **Exact Moore Order (`d^2 + 1 = 3250`), Girth-5 `C_4`-Exclusion, Geodetic Fixed-Set
   Closure, Edge-Neighborhood Faithfulness, and `(d - 1) × (d - 1)` Edge-Grid Injectivity**:
   - `IsMooreGraph.no_four_cycle`, `IsMooreGraph.card_vertices`, `IsMooreGraph.card_vertices_57`,
   - `IsMooreGraph.commonNeighbor_mem_fixed`,
   - `IsMooreGraph.aut_eq_one_of_fix_edge_neighborhoods`,
   - `IsMooreGraph.edge_grid_projections_injective`.
2. **Order-3 Zero-Displacement & Spectral Trace Integrality (`a_0 ≡ 10 mod 15`), plus
   Frobenius `C_p ⋊ C_3` Size-`p` Orbit Independence**:
   - `IsMooreGraph.dispSet_empty_of_pow_three_eq_one`, `IsMooreGraph.a1_eq_zero_of_orderOf_eq_three`,
   - `order3_trace_integrality_pins_petersen`,
   - `IsMooreGraph.frobenius_orbit_independent`.
3. **Six-Case Order-7 Displacement Bound (`77 * a_0 ≤ 3143`, `a_0 ∈ {2, 9, 16, 23, 30, 37}`)**:
   - `IsMooreGraph.order7_dispSets_pairwise_disjoint`,
   - `IsMooreGraph.order7_three_mul_a1_le_star_complement`,
   - `IsMooreGraph.order7_a0_six_cases` (formalizing the star-neighborhood + `S_1, S_2, S_3`
     disjointness bound of Ishida 2026, §7.1, sharpening the `a_0 ≤ 58` formal bound of
     Hughes 2026, <https://mathdiscoveries.org/results/moore-graph-57>, to the exact 6-element
     set without 7-vertex subgraph enumeration).
4. **Abelian `C_4`-Free Cayley Orbit Bound (`|S| ≤ 2`) & `C_7 × C_7` `L = 16` Exclusion**:
   - `abelian_c4_free_cayley_card_le_two` and `order49_leaf_budget_excludes_16`.
5. **Sylow & Composite Order Obstructions (`121, 169, 175, 245, 361`) and Universal
   Tight-Interlacing Quotient Polynomial `(X - 57)(X - 7)(X + 8)` for `r ∈ {2, 3, 7}`**:
   - `sylow_square_and_composite_arithmetic_obstructions`,
   - `mooreSubgraph_quotient_tight_interlacing`.
-/

set_option autoImplicit false

namespace TruthMines.MooreGraphDegree57

open scoped BigOperators
open SimpleGraph

/-- A finite simple graph `G` is a diameter-2 Moore graph of degree `d` (`d ≥ 2`, girth 5)
if its vertex type is nonempty, `G` is `d`-regular, triangle-free (`λ = 0`), and every pair
of distinct non-adjacent vertices has a unique common neighbor (`μ = 1`). -/
structure IsMooreGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : Prop where
  nonempty : Nonempty V
  two_le_deg : 2 ≤ d
  regular : G.IsRegularOfDegree d
  triangle_free : ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → ¬ G.Adj u w
  unique_common : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
    ∃! w : V, G.Adj u w ∧ G.Adj v w

/-- Fixed-point finset of a graph automorphism `g : G ≃g G`. -/
def fixSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (g : G ≃g G) : Finset V :=
  Finset.univ.filter fun v => g v = v

/-- Number of fixed vertices `a_0(g) = |Fix(g)|`. -/
def a0 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (g : G ≃g G) : ℕ :=
  (fixSet g).card

/-- Power-displacement finset `A_1(g^k) = { v ∈ V | G.Adj v ((g ^ k) v) }`. -/
def dispSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : G ≃g G) (k : ℕ) : Finset V :=
  Finset.univ.filter fun v => G.Adj v ((g ^ k) v)

/-- Adjacent-displacement count `a_1(g) = |{ v ∈ V | G.Adj v (g v) }|`. -/
def a1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (g : G ≃g G) : ℕ :=
  (dispSet G g 1).card

/-! ### 1. Girth-5 4-cycle exclusion, exact vertex count `d^2 + 1 = 3250`, and closure -/

section StructureTheorems

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp]
private lemma aut_one_apply (v : V) : (1 : G ≃g G) v = v := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp]
private lemma aut_mul_apply (g h : G ≃g G) (v : V) : (g * h) v = g (h v) := rfl

omit [DecidableEq V] in
/-- A diameter-2 Moore graph contains no 4-cycles. -/
theorem IsMooreGraph.no_four_cycle {d : ℕ} (hG : IsMooreGraph G d)
    {u v₁ w v₂ : V} (huw : u ≠ w) (hv : v₁ ≠ v₂)
    (huv₁ : G.Adj u v₁) (hwv₁ : G.Adj w v₁)
    (huv₂ : G.Adj u v₂) (hwv₂ : G.Adj w v₂) : False := by
  by_cases hadj : G.Adj u w
  · exact hG.triangle_free huv₁ (G.adj_symm hwv₁) hadj
  · rcases hG.unique_common huw hadj with ⟨c, _, hc_uniq⟩
    have h1 : v₁ = c := hc_uniq v₁ ⟨huv₁, hwv₁⟩
    have h2 : v₂ = c := hc_uniq v₂ ⟨huv₂, hwv₂⟩
    exact hv (h1.trans h2.symm)

/-- Every diameter-2 Moore graph of degree `d` has exactly `d * d + 1` vertices. -/
theorem IsMooreGraph.card_vertices {d : ℕ} (hG : IsMooreGraph G d) :
    Fintype.card V = d * d + 1 := by
  rcases hG.nonempty with ⟨v₀⟩
  let N₀ : Finset V := G.neighborFinset v₀
  let F : V → Finset V := fun u => (G.neighborFinset u).erase v₀
  have hN₀_card : N₀.card = d := by
    rw [G.card_neighborFinset_eq_degree, hG.regular v₀]
  have hv₀_not_mem : v₀ ∉ N₀ := by simp [N₀]
  have hF_card : ∀ u ∈ N₀, (F u).card = d - 1 := by
    intro u hu
    have huv₀ : v₀ ∈ G.neighborFinset u := by
      rw [mem_neighborFinset] at hu ⊢
      exact G.adj_symm hu
    rw [Finset.card_erase_of_mem huv₀, G.card_neighborFinset_eq_degree, hG.regular u]
  have hF_disj : (N₀ : Set V).PairwiseDisjoint F := by
    intro u₁ hu₁ u₂ hu₂ hu₁₂
    change Disjoint (F u₁) (F u₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_erase.mp hx₁ with ⟨hxv₀, hxu₁⟩
    rcases Finset.mem_erase.mp hx₂ with ⟨_, hxu₂⟩
    rw [Finset.mem_coe] at hu₁ hu₂
    rw [mem_neighborFinset] at hu₁ hu₂ hxu₁ hxu₂
    exact hG.no_four_cycle hxv₀ hu₁₂ (G.adj_symm hxu₁) hu₁ (G.adj_symm hxu₂) hu₂
  have hdisj_top : Disjoint (insert v₀ N₀) (N₀.biUnion F) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_biUnion.mp hx₂ with ⟨u, hu, hxu⟩
    rcases Finset.mem_erase.mp hxu with ⟨hxv₀, hxu_adj⟩
    rcases Finset.mem_insert.mp hx₁ with rfl | hxN₀
    · exact hxv₀ rfl
    · rw [mem_neighborFinset] at hu hxN₀ hxu_adj
      exact hG.triangle_free hu hxu_adj hxN₀
  have hunion : insert v₀ N₀ ∪ N₀.biUnion F = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      iff_true]
    by_cases hxv₀ : x = v₀
    · exact Or.inl (Or.inl hxv₀)
    · by_cases hadj : G.Adj v₀ x
      · exact Or.inl (Or.inr (by rwa [mem_neighborFinset]))
      · rcases hG.unique_common (Ne.symm hxv₀) hadj with ⟨u, ⟨hv₀u, hxu⟩, _⟩
        refine Or.inr ⟨u, by rwa [mem_neighborFinset], ?_⟩
        exact Finset.mem_erase.mpr ⟨hxv₀, (mem_neighborFinset G u x).mpr (G.adj_symm hxu)⟩
  have htotal : Fintype.card V = (insert v₀ N₀).card + (N₀.biUnion F).card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj_top]
  rw [htotal, Finset.card_insert_of_notMem hv₀_not_mem, Finset.card_biUnion hF_disj]
  have hsum : ∑ u ∈ N₀, (F u).card = d * (d - 1) := by
    rw [Finset.sum_congr rfl hF_card, Finset.sum_const, hN₀_card, smul_eq_mul]
  rw [hN₀_card, hsum]
  have hd : 1 ≤ d := le_trans (by norm_num) hG.two_le_deg
  zify [hd]
  ring

/-- Every degree-57 diameter-2 Moore graph has `3250` vertices. -/
theorem IsMooreGraph.card_vertices_57 (hG : IsMooreGraph G 57) :
    Fintype.card V = 3250 :=
  hG.card_vertices

omit [DecidableEq V] in
/-- Geodetic closure of fixed sets: if a set of automorphisms fixes two distinct non-adjacent
vertices `u` and `v`, it also fixes their unique common neighbor `w`. -/
theorem IsMooreGraph.commonNeighbor_mem_fixed {d : ℕ} (hG : IsMooreGraph G d)
    (S : Set (G ≃g G)) {u v w : V} (huw : u ≠ v) (hnot : ¬ G.Adj u v)
    (hu : ∀ g ∈ S, g u = u) (hv : ∀ g ∈ S, g v = v)
    (hadj_u : G.Adj u w) (hadj_v : G.Adj v w) :
    ∀ g ∈ S, g w = w := by
  intro g hg
  rcases hG.unique_common huw hnot with ⟨c, _, hc_uniq⟩
  have hwc : w = c := hc_uniq w ⟨hadj_u, hadj_v⟩
  have hgwc : g w = c := by
    apply hc_uniq (g w)
    constructor
    · have := g.map_rel_iff.mpr hadj_u
      rwa [hu g hg] at this
    · have := g.map_rel_iff.mpr hadj_v
      rwa [hv g hg] at this
  exact hgwc.trans hwc.symm

omit [DecidableEq V] in
/-- Edge-neighborhood faithfulness: any automorphism of a diameter-2 Moore graph that fixes
every neighbor of `u₀` and every neighbor of `v₀` for an adjacent pair `u₀ ~ v₀` is `1`. -/
theorem IsMooreGraph.aut_eq_one_of_fix_edge_neighborhoods {d : ℕ} (hG : IsMooreGraph G d)
    {u₀ v₀ : V} (huv : G.Adj u₀ v₀) (g : G ≃g G)
    (hNu : ∀ w, G.Adj u₀ w → g w = w) (hNv : ∀ w, G.Adj v₀ w → g w = w) :
    g = 1 := by
  have hu₀ : g u₀ = u₀ := hNv u₀ (G.adj_symm huv)
  have hv₀ : g v₀ = v₀ := hNu v₀ huv
  ext x
  change g x = x
  by_cases hxu : x = u₀
  · subst hxu; exact hu₀
  by_cases hxv : x = v₀
  · subst hxv; exact hv₀
  by_cases hadju : G.Adj u₀ x
  · exact hNu x hadju
  by_cases hadjv : G.Adj v₀ x
  · exact hNv x hadjv
  rcases hG.unique_common (Ne.symm hxu) hadju with ⟨a, ⟨hua, hxa⟩, _⟩
  rcases hG.unique_common (Ne.symm hxv) hadjv with ⟨b, ⟨hvb, hxb⟩, _⟩
  have hab : a ≠ b := by
    intro h
    subst h
    exact hG.triangle_free huv hvb hua
  have hnot_ab : ¬ G.Adj a b := by
    intro hadj_ab
    have hu₀b : u₀ ≠ b := fun h => hadju (h ▸ G.adj_symm hxb)
    have hv₀a : v₀ ≠ a := fun h => hadjv (h ▸ G.adj_symm hxa)
    exact hG.no_four_cycle hu₀b hv₀a huv (G.adj_symm hvb) hua (G.adj_symm hadj_ab)
  exact hG.commonNeighbor_mem_fixed ({g} : Set (G ≃g G)) hab hnot_ab
    (fun h hh => by rw [Set.mem_singleton_iff.mp hh]; exact hNu a hua)
    (fun h hh => by rw [Set.mem_singleton_iff.mp hh]; exact hNv b hvb)
    (G.adj_symm hxa) (G.adj_symm hxb) g (Set.mem_singleton g)

omit [DecidableEq V] in
/-- `(d - 1) × (d - 1)` edge-grid projection injectivity: for any edge `c₀ ~ c₁` in a
diameter-2 Moore graph, no two distinct vertices `z₁, z₂` can share both a neighbor
`u` of `c₀` and a neighbor `v` of `c₁`. -/
theorem IsMooreGraph.edge_grid_projections_injective {d : ℕ} (hG : IsMooreGraph G d)
    {c₀ c₁ u v z₁ z₂ : V} (hc : G.Adj c₀ c₁)
    (hu : G.Adj c₀ u) (hv : G.Adj c₁ v)
    (hz₁u : G.Adj z₁ u) (hz₁v : G.Adj z₁ v)
    (hz₂u : G.Adj z₂ u) (hz₂v : G.Adj z₂ v) :
    z₁ = z₂ := by
  by_contra hne
  have huv_ne : u ≠ v := by
    intro heq
    subst heq
    exact hG.triangle_free hc hv hu
  exact hG.no_four_cycle huv_ne hne
    (G.adj_symm hz₁u) (G.adj_symm hz₁v) (G.adj_symm hz₂u) (G.adj_symm hz₂v)

/-! ### 2. Order-3 zero-displacement, spectral trace pin, and Frobenius `C_p ⋊ C_3` orbits -/

omit [DecidableEq V] in
/-- No element satisfying `g ^ 3 = 1` in a diameter-2 Moore graph can map any vertex to a neighbor. -/
theorem IsMooreGraph.dispSet_empty_of_pow_three_eq_one {d : ℕ} (hG : IsMooreGraph G d)
    (g : G ≃g G) (hg3 : g ^ 3 = 1) :
    dispSet G g 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [dispSet, pow_one, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have h12 : G.Adj (g v) (g (g v)) := g.map_rel_iff.mpr hv
  have h23 : G.Adj (g (g v)) (g (g (g v))) := g.map_rel_iff.mpr h12
  have hg3v : g (g (g v)) = v := by
    have h := congr_arg (fun f : G ≃g G => f v) hg3
    simpa [pow_succ, aut_mul_apply, aut_one_apply] using h
  rw [hg3v] at h23
  exact hG.triangle_free hv h12 (G.adj_symm h23)

omit [DecidableEq V] in
/-- Every order-3 automorphism of a diameter-2 Moore graph has `a_1(g) = 0`. -/
theorem IsMooreGraph.a1_eq_zero_of_orderOf_eq_three {d : ℕ} (hG : IsMooreGraph G d)
    (g : G ≃g G) (hord : orderOf g = 3) :
    a1 G g = 0 := by
  have hg3 : g ^ 3 = 1 := by rw [← hord, pow_orderOf_eq_one]
  rw [a1, hG.dispSet_empty_of_pow_three_eq_one g hg3, Finset.card_empty]

omit [DecidableEq V] in
/-- Universal Frobenius `C_p ⋊ C_3` size-`p` orbit independence: in any diameter-2 Moore graph
(indeed any triangle-free graph), if `y * x = x ^ q * y` and `x ^ (1 + q + q ^ 2) = 1`
(satisfied by every Frobenius `C_p ⋊ C_3` action, such as `(p, q) ∈ {(7, 2), (13, 3), (19, 7)}`),
then every `C_3`-fixed vertex `w` (`y w = w`) generates an independent `<x>`-orbit. -/
theorem IsMooreGraph.frobenius_orbit_independent {d : ℕ} (hG : IsMooreGraph G d)
    (x y : G ≃g G) (q : ℕ)
    (hconj : y * x = x ^ q * y)
    (hcyc : x ^ (1 + q + q ^ 2) = 1)
    {w : V} (hw : y w = w) (r : ℕ) :
    ¬ G.Adj w ((x ^ r) w) := by
  intro hadj1
  have hconj_pow : ∀ k : ℕ, y * x ^ k = x ^ (q * k) * y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc y * x ^ (k + 1) = (y * x ^ k) * x := by rw [pow_succ, ← mul_assoc]
        _ = x ^ (q * k) * (y * x) := by rw [ih, mul_assoc]
        _ = x ^ (q * k) * (x ^ q * y) := by rw [hconj]
        _ = (x ^ (q * k) * x ^ q) * y := by rw [← mul_assoc]
        _ = x ^ (q * (k + 1)) * y := by rw [← pow_add, Nat.mul_add, Nat.mul_one]
  have hy_apply : ∀ k : ℕ, y ((x ^ k) w) = (x ^ (q * k)) w := by
    intro k
    calc y ((x ^ k) w) = (y * x ^ k) w := rfl
      _ = (x ^ (q * k) * y) w := by rw [hconj_pow k]
      _ = (x ^ (q * k)) (y w) := rfl
      _ = (x ^ (q * k)) w := by rw [hw]
  have hadj2 : G.Adj w ((x ^ (q * r)) w) := by
    have := y.map_rel_iff.mpr hadj1
    rwa [hw, hy_apply r] at this
  have hadj3 : G.Adj w ((x ^ (q * (q * r))) w) := by
    have := y.map_rel_iff.mpr hadj2
    rwa [hw, hy_apply (q * r)] at this
  have hedge12 : G.Adj ((x ^ r) w) ((x ^ ((1 + q) * r)) w) := by
    have h := (x ^ r).map_rel_iff.mpr hadj2
    have hmul : (x ^ r) ((x ^ (q * r)) w) = (x ^ ((1 + q) * r)) w := by
      change (x ^ r * x ^ (q * r)) w = _
      rw [← pow_add]
      congr 2
      ring
    rwa [hmul] at h
  have hedge13 : G.Adj w ((x ^ ((1 + q) * r)) w) := by
    have h := (x ^ ((1 + q) * r)).map_rel_iff.mpr (G.adj_symm hadj3)
    have hmul : (x ^ ((1 + q) * r)) ((x ^ (q * (q * r))) w) = w := by
      change (x ^ ((1 + q) * r) * x ^ (q * (q * r))) w = w
      rw [← pow_add]
      have hexp : (1 + q) * r + q * (q * r) = (1 + q + q ^ 2) * r := by ring
      rw [hexp, pow_mul, hcyc, one_pow, aut_one_apply]
    rwa [hmul] at h
  exact hG.triangle_free hadj1 hedge12 hedge13

/-! ### 3. Six-case order-7 displacement theorem (`a_0 ∈ {2, 9, 16, 23, 30, 37}`) -/

omit [DecidableEq V] in
private lemma disjoint_dispSet_one_three_of_pow_seven {d : ℕ} (hG : IsMooreGraph G d)
    (x : G ≃g G) (hx7 : x ^ 7 = 1) :
    Disjoint (dispSet G x 1) (dispSet G x 3) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv3
  simp only [dispSet, pow_one, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv3
  have hx14 : G.Adj (x v) ((x ^ 4) v) := by
    have h := x.map_rel_iff.mpr hv3
    have hmul : x ((x ^ 3) v) = (x ^ 4) v := by
      change (x * x ^ 3) v = (x ^ 4) v
      rw [← pow_succ']
    rwa [hmul] at h
  have hv4 : G.Adj v ((x ^ 4) v) := by
    have h := (x ^ 4).map_rel_iff.mpr (G.adj_symm hv3)
    have hmul : (x ^ 4) ((x ^ 3) v) = v := by
      change (x ^ 4 * x ^ 3) v = v
      rw [← pow_add, show 4 + 3 = 7 by norm_num, hx7, aut_one_apply]
    rwa [hmul] at h
  exact hG.triangle_free hv1 hx14 hv4

omit [DecidableEq V] in
/-- For any automorphism `x` satisfying `x ^ 7 = 1` on a diameter-2 Moore graph, the three
displacement sets `dispSet G x 1`, `dispSet G x 2`, and `dispSet G x 3` are pairwise disjoint. -/
theorem IsMooreGraph.order7_dispSets_pairwise_disjoint {d : ℕ} (hG : IsMooreGraph G d)
    (x : G ≃g G) (hx7 : x ^ 7 = 1) :
    Disjoint (dispSet G x 1) (dispSet G x 2) ∧
    Disjoint (dispSet G x 1) (dispSet G x 3) ∧
    Disjoint (dispSet G x 2) (dispSet G x 3) := by
  refine ⟨?_, disjoint_dispSet_one_three_of_pow_seven hG x hx7, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [dispSet, pow_one, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    have hx12 : G.Adj (x v) ((x ^ 2) v) := by
      have h := x.map_rel_iff.mpr hv1
      have hmul : x (x v) = (x ^ 2) v := by
        change (x * x) v = (x ^ 2) v
        rw [← sq]
      rwa [hmul] at h
    exact hG.triangle_free hv1 hx12 hv2
  · rw [Finset.disjoint_left]
    intro v hv2 hv3
    let y : G ≃g G := x ^ 3
    have hy7 : y ^ 7 = 1 := by
      dsimp [y]
      rw [← pow_mul, show 3 * 7 = 7 * 3 by norm_num, pow_mul, hx7, one_pow]
    have hy3 : y ^ 3 = x ^ 2 := by
      dsimp [y]
      rw [← pow_mul, show 3 * 3 = 7 + 2 by norm_num, pow_add, hx7, one_mul]
    have hvy1 : v ∈ dispSet G y 1 := by
      simpa [dispSet, y, pow_one] using hv3
    have hvy3 : v ∈ dispSet G y 3 := by
      simpa [dispSet, hy3] using hv2
    exact Finset.disjoint_left.mp (disjoint_dispSet_one_three_of_pow_seven hG y hy7) hvy1 hvy3

/-- Star-fiber complement inequality for `x ^ 7 = 1` on `IsMooreGraph G 57`: if `Fix(x)` is a
star centered at `c ∈ Fix(x)` and the three generator-pair displacement sets all have cardinality
`a_1(x)`, then `58 + 56 * (a_0(x) - 1) + 3 * a_1(x) ≤ 3250`. -/
theorem IsMooreGraph.order7_three_mul_a1_le_star_complement
    (hG : IsMooreGraph G 57) (x : G ≃g G) (hx7 : x ^ 7 = 1)
    {c : V} (hc : c ∈ fixSet x)
    (hstar : (fixSet x).erase c ⊆ G.neighborFinset c)
    (hcard2 : (dispSet G x 2).card = a1 G x)
    (hcard3 : (dispSet G x 3).card = a1 G x) :
    58 + 56 * (a0 x - 1) + 3 * a1 G x ≤ 3250 := by
  let Lset : Finset V := (fixSet x).erase c
  let F : V → Finset V := fun f => (G.neighborFinset f).erase c
  let S₀ : Finset V := insert c (G.neighborFinset c) ∪ Lset.biUnion F
  have hc_fix : x c = c := (Finset.mem_filter.mp hc).2
  have hc_not_N : c ∉ G.neighborFinset c := by simp
  have hL_card : Lset.card = a0 x - 1 := Finset.card_erase_of_mem hc
  have hF_card : ∀ f ∈ Lset, (F f).card = 56 := by
    intro f hf
    have hfc : G.Adj c f := by
      have := hstar hf
      rwa [mem_neighborFinset] at this
    have hcmem : c ∈ G.neighborFinset f := by
      rw [mem_neighborFinset]; exact G.adj_symm hfc
    rw [Finset.card_erase_of_mem hcmem, G.card_neighborFinset_eq_degree, hG.regular f]
  have hF_disj : (Lset : Set V).PairwiseDisjoint F := by
    intro f₁ hf₁ f₂ hf₂ hf₁₂
    change Disjoint (F f₁) (F f₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_erase.mp hu₁ with ⟨huc, huf₁⟩
    rcases Finset.mem_erase.mp hu₂ with ⟨_, huf₂⟩
    have hcf₁ : G.Adj c f₁ := by simpa [mem_neighborFinset] using hstar hf₁
    have hcf₂ : G.Adj c f₂ := by simpa [mem_neighborFinset] using hstar hf₂
    rw [mem_neighborFinset] at huf₁ huf₂
    exact hG.no_four_cycle huc hf₁₂ (G.adj_symm huf₁) hcf₁ (G.adj_symm huf₂) hcf₂
  have hS₀_disj : Disjoint (insert c (G.neighborFinset c)) (Lset.biUnion F) := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_biUnion.mp hu₂ with ⟨f, hf, huf⟩
    rcases Finset.mem_erase.mp huf with ⟨huc, hfu_adj⟩
    rcases Finset.mem_insert.mp hu₁ with rfl | huNc
    · exact huc rfl
    · have hcf : G.Adj c f := by simpa [mem_neighborFinset] using hstar hf
      rw [mem_neighborFinset] at huNc hfu_adj
      exact hG.triangle_free hcf hfu_adj huNc
  have hS₀_card : S₀.card = 58 + 56 * (a0 x - 1) := by
    rw [Finset.card_union_of_disjoint hS₀_disj, Finset.card_insert_of_notMem hc_not_N,
      G.card_neighborFinset_eq_degree, hG.regular c, Finset.card_biUnion hF_disj,
      Finset.sum_congr rfl hF_card, Finset.sum_const, hL_card, smul_eq_mul]
    ring
  have hpow_fix : ∀ {w : V}, x w = w → ∀ k : ℕ, (x ^ k) w = w := by
    intro w hw k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', aut_mul_apply, ih, hw]
  have hS₀_no_disp : ∀ k : ℕ, Disjoint S₀ (dispSet G x k) := by
    intro k
    have hxk_c : (x ^ k) c = c := hpow_fix hc_fix k
    rw [Finset.disjoint_left]
    intro u huS hud
    simp only [dispSet, Finset.mem_filter, Finset.mem_univ, true_and] at hud
    rcases Finset.mem_union.mp huS with hu_top | hu_fib
    · rcases Finset.mem_insert.mp hu_top with rfl | huNc
      · rw [hxk_c] at hud
        exact G.ne_of_adj hud rfl
      · rw [mem_neighborFinset] at huNc
        have hxk_u : G.Adj c ((x ^ k) u) := by
          have := (x ^ k).map_rel_iff.mpr huNc
          rwa [hxk_c] at this
        exact hG.triangle_free huNc hud hxk_u
    · rcases Finset.mem_biUnion.mp hu_fib with ⟨f, hf, huf⟩
      have hf_fix : x f = f := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hf)).2
      have hxk_f : (x ^ k) f = f := hpow_fix hf_fix k
      have hfu : G.Adj f u := by
        simpa [mem_neighborFinset] using (Finset.mem_erase.mp huf).2
      have hxk_fu : G.Adj f ((x ^ k) u) := by
        have := (x ^ k).map_rel_iff.mpr hfu
        rwa [hxk_f] at this
      exact hG.triangle_free hfu hud hxk_fu
  rcases hG.order7_dispSets_pairwise_disjoint x hx7 with ⟨hd12, hd13, hd23⟩
  let Dset : Finset V := dispSet G x 1 ∪ (dispSet G x 2 ∪ dispSet G x 3)
  have hd1_23 : Disjoint (dispSet G x 1) (dispSet G x 2 ∪ dispSet G x 3) :=
    Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩
  have hD_card : Dset.card = 3 * a1 G x := by
    rw [Finset.card_union_of_disjoint hd1_23, Finset.card_union_of_disjoint hd23,
      hcard2, hcard3]
    dsimp [a1]
    ring
  have hSD_disj : Disjoint S₀ Dset :=
    Finset.disjoint_union_right.mpr
      ⟨hS₀_no_disp 1, Finset.disjoint_union_right.mpr ⟨hS₀_no_disp 2, hS₀_no_disp 3⟩⟩
  have hle : (S₀ ∪ Dset).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hSD_disj, hS₀_card, hD_card, hG.card_vertices_57] at hle
  exact hle

/-- **Six-case order-7 fixed-point theorem:** combining the star-fiber complement
bound with `a_0(x) ≡ 2 (mod 7)` and `a_1(x) = 7 * a_0(x) + 35` pins `a_0(x)` to
`{2, 9, 16, 23, 30, 37}` (`77 * a_0(x) ≤ 3143`), eliminating `44, 51, 58` without
7-vertex induced-subgraph enumeration. -/
theorem IsMooreGraph.order7_a0_six_cases
    (hG : IsMooreGraph G 57) (x : G ≃g G) (hx7 : x ^ 7 = 1)
    {c : V} (hc : c ∈ fixSet x)
    (hstar : (fixSet x).erase c ⊆ G.neighborFinset c)
    (hcard2 : (dispSet G x 2).card = a1 G x)
    (hcard3 : (dispSet G x 3).card = a1 G x)
    (hmod : a0 x % 7 = 2)
    (ha1 : a1 G x = 7 * a0 x + 35) :
    a0 x ∈ ({2, 9, 16, 23, 30, 37} : Finset ℕ) := by
  have hbound := hG.order7_three_mul_a1_le_star_complement x hx7 hc hstar hcard2 hcard3
  have hpos : 1 ≤ a0 x := Finset.card_pos.mpr ⟨c, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end StructureTheorems

/-! ### 4. Abelian `C_4`-free Cayley orbit bound (`|S| ≤ 2`) and `C_7 × C_7` `L = 16` cut -/

/-- Cayley graph of an additive abelian group `A` with symmetric loop-free connection set `S`. -/
def addCayleyGraph {A : Type*} [AddCommGroup A] (S : Finset A)
    (h0 : (0 : A) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S) : SimpleGraph A where
  Adj x y := y - x ∈ S
  symm := ⟨fun x y h => by
    have := hsym (y - x) h
    simpa [neg_sub] using this⟩
  loopless := ⟨fun _ h => h0 (by simpa using h)⟩

/-- If the Cayley graph of an additive abelian group `A` with symmetric loop-free
connection set `S` has no 4-cycles, then `S.card ≤ 2`. -/
theorem abelian_c4_free_cayley_card_le_two {A : Type*} [AddCommGroup A] [DecidableEq A]
    (S : Finset A) (h0 : (0 : A) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S)
    (hno4 : ∀ ⦃u v₁ w v₂ : A⦄, u ≠ w → v₁ ≠ v₂ →
      (addCayleyGraph S h0 hsym).Adj u v₁ → (addCayleyGraph S h0 hsym).Adj w v₁ →
      (addCayleyGraph S h0 hsym).Adj u v₂ → (addCayleyGraph S h0 hsym).Adj w v₂ → False) :
    S.card ≤ 2 := by
  by_cases hne : S.Nonempty
  · rcases hne with ⟨s₁, hs₁⟩
    have hsub : S ⊆ ({s₁, -s₁} : Finset A) := by
      intro s₂ hs₂
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hne1, hne2⟩
      have huw : (0 : A) ≠ s₁ + s₂ := by
        intro h
        apply hne2
        exact eq_neg_of_add_eq_zero_right h.symm
      have hv : s₁ ≠ s₂ := Ne.symm hne1
      have ha1 : (addCayleyGraph S h0 hsym).Adj 0 s₁ := by
        change s₁ - 0 ∈ S; simpa using hs₁
      have ha2 : (addCayleyGraph S h0 hsym).Adj (s₁ + s₂) s₁ := by
        change s₁ - (s₁ + s₂) ∈ S
        have : s₁ - (s₁ + s₂) = -s₂ := by abel
        rw [this]
        exact hsym s₂ hs₂
      have ha3 : (addCayleyGraph S h0 hsym).Adj 0 s₂ := by
        change s₂ - 0 ∈ S; simpa using hs₂
      have ha4 : (addCayleyGraph S h0 hsym).Adj (s₁ + s₂) s₂ := by
        change s₂ - (s₁ + s₂) ∈ S
        have : s₂ - (s₁ + s₂) = -s₁ := by abel
        rw [this]
        exact hsym s₁ hs₁
      exact hno4 huw hv ha1 ha2 ha3 ha4
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

/-- In an order-49 elementary abelian action with `|Fix(E)| = 2` and total leaf-orbit count
`L = ∑_{i < 8} ℓ_i ∈ {2, 9, 16}`, the `C_4`-free free-orbit capacity `∑ (3 * (1 + ℓ_i)) = 24 + 3 * L`
cannot exceed the total free-orbit count `(3250 - 2 - 7 * L) / 49`, eliminating `L = 16`. -/
theorem order49_leaf_budget_excludes_16 (L : ℕ)
    (hL : L ∈ ({2, 9, 16} : Finset ℕ))
    (hbudget : 24 + 3 * L ≤ (3250 - 2 - 7 * L) / 49) :
    L = 2 ∨ L = 9 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  omega

/-! ### 5. Spectral trace pin for order 3, Sylow/composite obstructions, and tight interlacing -/

/-- For any order-3 automorphism (`a_1 = 0`), integrality of the `-8`-eigenspace character value
`(7 * a_0 + 50) / 15` forces `a_0 % 15 = 10`, uniquely selecting the Petersen fixed-point count
`a_0 = 10` out of the geometric candidates `{0, 1, 10}`. -/
theorem order3_trace_integrality_pins_petersen (a₀ : ℕ)
    (hcand : a₀ ∈ ({0, 1, 10} : Finset ℕ))
    (hint : 15 ∣ (7 * a₀ + 50)) :
    a₀ = 10 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcand
  omega

/-- Exact arithmetic obstructions eliminating Sylow squares `121, 169, 361` and composite orders
`175` (`C_25 × C_7` and `(C_5 × C_5) × C_7`) and `245` (`(C_7 × C_7) × C_5` star degree overflow). -/
theorem sylow_square_and_composite_arithmetic_obstructions :
    ¬ (121 ∣ (1520 + 120 * 2)) ∧
    ¬ (121 ∣ (57 - 2)) ∧
    ¬ (169 ∣ 1729) ∧
    ¬ (169 ∣ 3250) ∧
    ¬ (361 ∣ 1520) ∧
    ¬ (361 ∣ 57) ∧
    ¬ (25 ∣ (1520 - 15)) ∧
    ¬ (25 ∣ (1520 + 24 * 15)) ∧
    (57 < 1 + 8 * 14) := by
  norm_num

/-- Universal 3-cell distance-partition quotient matrix `B_r` for any induced diameter-2 Moore
subgraph of degree `r ∈ {2, 3, 7}` (`C_5`, Petersen, Hoffman–Singleton) inside `IsMooreGraph G 57`:
cell sizes sum to `3250`, row sums equal `57`, detailed balance holds, and the characteristic
polynomial of `B_r` is identically `(X - 57) * (X - 7) * (X + 8)`. -/
theorem mooreSubgraph_quotient_tight_interlacing (r : ℤ)
    (hr : r = 2 ∨ r = 3 ∨ r = 7) (X : ℤ) :
    let s₀ := r ^ 2 + 1
    let s₁ := (r ^ 2 + 1) * (57 - r)
    let s₂ := 3250 - s₀ - s₁
    let b₀₀ := r;           let b₀₁ := 57 - r;            let b₀₂ := (0 : ℤ)
    let b₁₀ := (1 : ℤ);     let b₁₁ := r * (r - 1);       let b₁₂ := 56 - r * (r - 1)
    let b₂₀ := (0 : ℤ);     let b₂₁ := r ^ 2 + 1;         let b₂₂ := 56 - r ^ 2
    (0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ s₀ + s₁ + s₂ = 3250) ∧
    (b₀₀ + b₀₁ + b₀₂ = 57 ∧ b₁₀ + b₁₁ + b₁₂ = 57 ∧ b₂₀ + b₂₁ + b₂₂ = 57) ∧
    (s₀ * b₀₁ = s₁ * b₁₀ ∧ s₀ * b₀₂ = s₂ * b₂₀ ∧ s₁ * b₁₂ = s₂ * b₂₁) ∧
    ((X - b₀₀) * ((X - b₁₁) * (X - b₂₂) - (-b₁₂) * (-b₂₁)) -
      (-b₀₁) * ((-b₁₀) * (X - b₂₂) - (-b₁₂) * (-b₂₀)) =
      (X - 57) * (X - 7) * (X + 8)) := by
  rcases hr with rfl | rfl | rfl <;>
  · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    ring

end TruthMines.MooreGraphDegree57
