/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

/-!
# Proper Edge Colorings, Chromatic Index, and Kempe Chains

This module develops the foundational API for proper edge colorings of simple graphs on top of
Mathlib's `SimpleGraph`, `SimpleGraph.EdgeLabeling`, `SimpleGraph.Subgraph.IsMatching`, and
`SimpleGraph.maxDegree`:

* `ProperEdgeColoring G α`: an `EdgeLabeling G α` assigning distinct colors to distinct incident
  edges, together with its equivalence to incident-edge properness, to decomposing `G.edgeSet`
  into matchings (`colorClassSubgraph_isMatching`, `exists_properEdgeColoring_iff_matching_cover`),
  and to vertex colorings of Mathlib's line graph (`equivLineGraphColoring`,
  `edgeColorable_iff_lineGraph_colorable`, `chromaticIndex_eq_lineGraph_chromaticNumber`).
* `EdgeColorable G k` and `chromaticIndex G : ℕ∞`: defined in direct analogy with Mathlib's
  `SimpleGraph.Colorable` and `SimpleGraph.chromaticNumber`, with monotonicity under subgraph
  inclusion and the degree lower bound `maxDegree_le_chromaticIndex`.
* `PartialEdgeColoring G α`: partial proper edge colorings `G.EdgeLabeling (Option α)` with
  missing-color predicates (`IsMissing`), single-edge updates (`erase`, `set`), missing-color
  existence (`exists_missing_of_degree_lt`, `exists_missing_of_uncolored_edge`), and the
  extension-induction principle (`exists_properEdgeColoring_of_step`).
* **Kempe Chains (`kempeGraph`, `swapKempeComponent`)**: swapping two colors `a, b` on a
  connected component of the `(a, b)`-bicolored subgraph preserves properness and colored-edge
  count, fixes all colors outside `{a, b}`, and swaps missingness of `a` and `b` within the
  component. We also prove `kempe_not_reachable_both`: in a graph of maximum degree `≤ 2`, three
  pairwise distinct vertices of degree `≤ 1` cannot lie in the same connected component (used in
  Vizing's theorem and Vizing's adjacency lemma).

## References

* R. Diestel, *Graph Theory*, 5th ed., Springer (2017), §5.3.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer (2008), Chapter 17.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Combinatorics.EdgeColoring

open SimpleGraph

section ProperEdgeColoringSection

variable {V α β : Type*} {G H : SimpleGraph V}

/-- A proper edge coloring of a simple graph `G` with colors in `α`: an `EdgeLabeling G α` such
that any two distinct edges sharing a vertex receive distinct colors. -/
structure ProperEdgeColoring (G : SimpleGraph V) (α : Type*) where
  /-- The underlying edge labeling of `G`. -/
  toEdgeLabeling : G.EdgeLabeling α
  /-- Distinct neighbors of any vertex receive distinct edge colors. -/
  proper : ∀ ⦃u v w : V⦄ (huv : G.Adj u v) (huw : G.Adj u w),
    v ≠ w → toEdgeLabeling.get u v huv ≠ toEdgeLabeling.get u w huw

instance : CoeFun (ProperEdgeColoring G α) (fun _ => G.edgeSet → α) where
  coe c := c.toEdgeLabeling

namespace ProperEdgeColoring

/-- Color of an edge `u ~ v` in a proper edge coloring. -/
def get (c : ProperEdgeColoring G α) (u v : V) (h : G.Adj u v) : α :=
  c.toEdgeLabeling.get u v h

@[simp]
theorem get_eq (c : ProperEdgeColoring G α) (u v : V) (h : G.Adj u v) :
    c.get u v h = c ⟨s(u, v), h⟩ := rfl

theorem get_comm (c : ProperEdgeColoring G α) (u v : V) (h : G.Adj u v) :
    c.get v u h.symm = c.get u v h :=
  c.toEdgeLabeling.get_comm u v h.symm

@[ext]
theorem ext {c₁ c₂ : ProperEdgeColoring G α}
    (h : ∀ e : G.edgeSet, c₁ e = c₂ e) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr
  exact funext h

theorem eq_of_get_eq (c : ProperEdgeColoring G α) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w)
    (heq : c.get u v huv = c.get u w huw) : v = w := by
  by_contra hne
  exact c.proper huv huw hne heq

/-- Properness stated directly in terms of distinct incident edges in `G.edgeSet`. -/
theorem proper_of_incident (c : ProperEdgeColoring G α) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) (hinc : ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) :
    c e₁ ≠ c e₂ := by
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  rcases hinc with ⟨v, hv₁, hv₂⟩
  induction s₁ using Sym2.inductionOn with
  | _ a₁ b₁ =>
    induction s₂ using Sym2.inductionOn with
    | _ a₂ b₂ =>
      simp only [Sym2.mem_iff] at hv₁ hv₂
      have hex₁ : ∃ w₁, s(a₁, b₁) = s(v, w₁) := by
        rcases hv₁ with rfl | rfl
        · exact ⟨b₁, rfl⟩
        · exact ⟨a₁, Sym2.eq_swap⟩
      have hex₂ : ∃ w₂, s(a₂, b₂) = s(v, w₂) := by
        rcases hv₂ with rfl | rfl
        · exact ⟨b₂, rfl⟩
        · exact ⟨a₂, Sym2.eq_swap⟩
      rcases hex₁ with ⟨w₁, hw₁⟩
      rcases hex₂ with ⟨w₂, hw₂⟩
      have hadj₁ : G.Adj v w₁ := by
        rw [← mem_edgeSet, ← hw₁]
        exact hs₁
      have hadj₂ : G.Adj v w₂ := by
        rw [← mem_edgeSet, ← hw₂]
        exact hs₂
      have hwne : w₁ ≠ w₂ := by
        intro h
        apply hne
        exact Subtype.ext (hw₁.trans (by rw [h, ← hw₂]))
      have h1 : c ⟨s(a₁, b₁), hs₁⟩ = c.get v w₁ hadj₁ := by
        change c.toEdgeLabeling ⟨s(a₁, b₁), hs₁⟩ = c.toEdgeLabeling ⟨s(v, w₁), hadj₁⟩
        congr 1
        exact Subtype.ext hw₁
      have h2 : c ⟨s(a₂, b₂), hs₂⟩ = c.get v w₂ hadj₂ := by
        change c.toEdgeLabeling ⟨s(a₂, b₂), hs₂⟩ = c.toEdgeLabeling ⟨s(v, w₂), hadj₂⟩
        congr 1
        exact Subtype.ext hw₂
      rw [h1, h2]
      exact c.proper hadj₁ hadj₂ hwne

/-- Construct a `ProperEdgeColoring` from an `EdgeLabeling` that distinguishes distinct incident
edges. -/
def ofIncident (L : G.EdgeLabeling α)
    (hinc : ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ≠ e₂ →
      (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → L e₁ ≠ L e₂) :
    ProperEdgeColoring G α where
  toEdgeLabeling := L
  proper := by
    intro u v w huv huw hne
    have hene : (⟨s(u, v), huv⟩ : G.edgeSet) ≠ ⟨s(u, w), huw⟩ := by
      intro heq
      have hs : s(u, v) = s(u, w) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact G.loopless.irrefl _ huv
    exact hinc hene ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩

/-- Restrict a proper edge coloring along a subgraph inclusion `H ≤ G`. -/
def ofLE (h : H ≤ G) (c : ProperEdgeColoring G α) : ProperEdgeColoring H α where
  toEdgeLabeling := c.toEdgeLabeling.pullback (SimpleGraph.Hom.ofLE h)
  proper := by
    intro u v w huv huw hne
    exact c.proper (h huv) (h huw) hne

/-- Recolor a proper edge coloring along an injective map on colors. -/
def recolor (c : ProperEdgeColoring G α) (f : α → β) (hf : Function.Injective f) :
    ProperEdgeColoring G β where
  toEdgeLabeling := c.toEdgeLabeling.compRight f
  proper := by
    intro u v w huv huw hne hEq
    exact c.proper huv huw hne (hf hEq)

/-- The color class of `a : α` as a subgraph of `G` supported on vertices incident to an `a`-edge. -/
def colorClassSubgraph (c : ProperEdgeColoring G α) (a : α) : G.Subgraph where
  verts := {v : V | ∃ w, (c.toEdgeLabeling.labelGraph a).Adj v w}
  Adj u v := (c.toEdgeLabeling.labelGraph a).Adj u v
  adj_sub hadj := c.toEdgeLabeling.labelGraph_le hadj
  edge_vert hadj := ⟨_, hadj⟩
  symm := ⟨fun _ _ hadj => hadj.symm⟩

/-- Every color class of a proper edge coloring is a matching of `G`. -/
theorem colorClassSubgraph_isMatching (c : ProperEdgeColoring G α) (a : α) :
    (c.colorClassSubgraph a).IsMatching := by
  intro v hv
  rcases hv with ⟨w, hw⟩
  refine ⟨w, hw, ?_⟩
  intro w' hw'
  change (c.toEdgeLabeling.labelGraph a).Adj v w' at hw'
  rw [EdgeLabeling.labelGraph_adj] at hw hw'
  rcases hw with ⟨hvw, hcw⟩
  rcases hw' with ⟨hvw', hcw'⟩
  exact c.eq_of_get_eq hvw' hvw (hcw'.trans hcw.symm)

theorem mem_colorClassSubgraph_edgeSet_iff (c : ProperEdgeColoring G α) (a : α)
    {e : Sym2 V} :
    e ∈ (c.colorClassSubgraph a).edgeSet ↔ ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = a := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    change (c.toEdgeLabeling.labelGraph a).Adj u v ↔ _
    exact EdgeLabeling.labelGraph_adj u v

/-- The color-class matchings partition `G.edgeSet`. -/
theorem existsUnique_colorClassSubgraph_mem (c : ProperEdgeColoring G α)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃! a : α, e ∈ (c.colorClassSubgraph a).edgeSet := by
  refine ⟨c ⟨e, he⟩, (c.mem_colorClassSubgraph_edgeSet_iff _).2 ⟨he, rfl⟩, ?_⟩
  intro a ha
  rcases (c.mem_colorClassSubgraph_edgeSet_iff a).1 ha with ⟨_, hca⟩
  exact hca.symm

/-- A graph admits a proper `α`-edge-coloring iff `G.edgeSet` can be covered by an `α`-indexed
family of matchings (equivalently, partitioned into `α`-indexed matchings). -/
theorem exists_properEdgeColoring_iff_matching_cover :
    Nonempty (ProperEdgeColoring G α) ↔
      ∃ M : α → G.Subgraph,
        (∀ a, (M a).IsMatching) ∧ (∀ e ∈ G.edgeSet, ∃ a, e ∈ (M a).edgeSet) := by
  constructor
  · rintro ⟨c⟩
    refine ⟨c.colorClassSubgraph, c.colorClassSubgraph_isMatching, fun e he => ?_⟩
    exact ⟨c ⟨e, he⟩, (c.mem_colorClassSubgraph_edgeSet_iff _).2 ⟨he, rfl⟩⟩
  · rintro ⟨M, hM, hcov⟩
    classical
    refine ⟨⟨fun e => (hcov e.1 e.2).choose, ?_⟩⟩
    intro u v w huv huw hne heq
    have hv : s(u, v) ∈ (M (hcov s(u, v) huv).choose).edgeSet := (hcov s(u, v) huv).choose_spec
    have hw : s(u, w) ∈ (M (hcov s(u, w) huw).choose).edgeSet := (hcov s(u, w) huw).choose_spec
    change (hcov s(u, v) huv).choose = (hcov s(u, w) huw).choose at heq
    rw [← heq] at hw
    have hadjv : (M (hcov s(u, v) huv).choose).Adj u v := hv
    have hadjw : (M (hcov s(u, v) huv).choose).Adj u w := hw
    have huniq := hM (hcov s(u, v) huv).choose hadjv.fst_mem
    exact hne (huniq.unique hadjv hadjw)

/-- For a finite graph, the degree of every vertex is at most the number of colors in any proper
edge coloring. -/
theorem degree_le_card [Fintype V] [DecidableRel G.Adj] [Fintype α]
    (c : ProperEdgeColoring G α) (v : V) :
    G.degree v ≤ Fintype.card α := by
  classical
  have hinj : Function.Injective
      (fun w : G.neighborFinset v => c.get v w.1 ((G.mem_neighborFinset v w.1).1 w.2)) := by
    intro w₁ w₂ h
    exact Subtype.ext (c.eq_of_get_eq ((G.mem_neighborFinset v w₁.1).1 w₁.2)
      ((G.mem_neighborFinset v w₂.1).1 w₂.2) h)
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact hcard

/-- For a finite graph, `G.maxDegree` is a lower bound on the number of colors in any proper
edge coloring. -/
theorem maxDegree_le_card [Fintype V] [DecidableRel G.Adj] [Fintype α]
    (c : ProperEdgeColoring G α) :
    G.maxDegree ≤ Fintype.card α := by
  by_cases hV : Nonempty V
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    exact c.degree_le_card v
  · have : IsEmpty V := not_nonempty_iff.1 hV
    have h0 : G.maxDegree = 0 := by
      simp [SimpleGraph.maxDegree]
    omega

/-- Canonical equivalence between proper edge colorings of `G` and vertex colorings of its line
graph `G.lineGraph`. -/
def equivLineGraphColoring : ProperEdgeColoring G α ≃ G.lineGraph.Coloring α where
  toFun c := SimpleGraph.Coloring.mk c fun h =>
    let ⟨hne, hinc⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
    c.proper_of_incident hne hinc
  invFun f := ProperEdgeColoring.ofIncident (fun e => f e) fun _ _ hne hinc =>
    f.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, hinc⟩)
  left_inv _ := rfl
  right_inv _ := rfl

end ProperEdgeColoring

/-- A simple graph `G` is `k`-edge-colorable if it admits a proper edge coloring with `Fin k`. -/
def EdgeColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty (ProperEdgeColoring G (Fin k))

/-- The chromatic index `χ'(G)` of a simple graph `G`: the smallest `k : ℕ` such that `G` is
`k`-edge-colorable, or `⊤` if `G` is not finitely edge-colorable. -/
noncomputable def chromaticIndex (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : EdgeColorable G k), (k : ℕ∞)

theorem EdgeColorable.mono_color {k m : ℕ} (hkm : k ≤ m) (h : EdgeColorable G k) :
    EdgeColorable G m := by
  rcases h with ⟨c⟩
  exact ⟨c.recolor (Fin.castLE hkm) (Fin.castLE_injective hkm)⟩

theorem EdgeColorable.mono {k : ℕ} (hHG : H ≤ G) (h : EdgeColorable G k) :
    EdgeColorable H k := by
  rcases h with ⟨c⟩
  exact ⟨c.ofLE hHG⟩

theorem EdgeColorable.chromaticIndex_le {k : ℕ} (h : EdgeColorable G k) :
    chromaticIndex G ≤ k :=
  iInf₂_le k h

theorem le_chromaticIndex_iff_edgeColorable {n : ℕ} :
    (n : ℕ∞) ≤ chromaticIndex G ↔ ∀ m, EdgeColorable G m → n ≤ m := by
  simp [chromaticIndex]

theorem chromaticIndex_mono (hHG : H ≤ G) :
    chromaticIndex H ≤ chromaticIndex G := by
  refine le_iInf₂ fun k hk => ?_
  exact (hk.mono hHG).chromaticIndex_le

theorem maxDegree_le_of_edgeColorable [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (h : EdgeColorable G k) :
    G.maxDegree ≤ k := by
  rcases h with ⟨c⟩
  simpa using c.maxDegree_le_card

/-- Elementary lower bound: `Δ(G) ≤ χ'(G)` for every finite simple graph `G`. -/
theorem maxDegree_le_chromaticIndex [Fintype V] [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ chromaticIndex G :=
  le_chromaticIndex_iff_edgeColorable.2 fun _ h => maxDegree_le_of_edgeColorable h

theorem chromaticIndex_eq_maxDegree_of_edgeColorable [Fintype V] [DecidableRel G.Adj]
    (h : EdgeColorable G G.maxDegree) :
    chromaticIndex G = G.maxDegree :=
  le_antisymm h.chromaticIndex_le maxDegree_le_chromaticIndex

/-- `G` is `k`-edge-colorable iff its line graph `G.lineGraph` is `k`-colorable. -/
theorem edgeColorable_iff_lineGraph_colorable {k : ℕ} :
    EdgeColorable G k ↔ G.lineGraph.Colorable k :=
  ⟨fun ⟨c⟩ => ⟨ProperEdgeColoring.equivLineGraphColoring c⟩,
   fun ⟨f⟩ => ⟨ProperEdgeColoring.equivLineGraphColoring.symm f⟩⟩

/-- The chromatic index of `G` equals the chromatic number of its line graph `G.lineGraph`. -/
theorem chromaticIndex_eq_lineGraph_chromaticNumber :
    chromaticIndex G = G.lineGraph.chromaticNumber := by
  simp only [chromaticIndex, SimpleGraph.chromaticNumber, Set.mem_ofPred_eq,
    edgeColorable_iff_lineGraph_colorable]

end ProperEdgeColoringSection

section PartialEdgeColoringSection

variable {V α : Type*} {G : SimpleGraph V}

/-- A partial proper edge coloring of `G` with colors in `α`: each edge is either uncolored
(`none`) or assigned a color (`some a`), with distinct incident colored edges receiving distinct
colors. -/
structure PartialEdgeColoring (G : SimpleGraph V) (α : Type*) where
  /-- Partial edge assignment (`none` = uncolored, `some a` = color `a`). -/
  color : G.EdgeLabeling (Option α)
  /-- Distinct edges incident to the same vertex cannot share a color. -/
  proper : ∀ ⦃u v w : V⦄ (huv : G.Adj u v) (huw : G.Adj u w) {a : α},
    color.get u v huv = some a → color.get u w huw = some a → v = w

namespace PartialEdgeColoring

/-- The empty partial edge coloring in which every edge is uncolored. -/
def empty (G : SimpleGraph V) (α : Type*) : PartialEdgeColoring G α where
  color _ := none
  proper := by
    intro _ _ _ _ _ _ h
    cases h

/-- A color `a : α` is *missing* (free/available) at vertex `v` in `c` if no edge incident to `v`
has color `a`. -/
def IsMissing (c : PartialEdgeColoring G α) (v : V) (a : α) : Prop :=
  ∀ w (h : G.Adj v w), c.color.get v w h ≠ some a

/-- Convert a totally colored `PartialEdgeColoring` into a `ProperEdgeColoring`. -/
def toProperEdgeColoring (c : PartialEdgeColoring G α)
    (htot : ∀ e : G.edgeSet, (c.color e).isSome) :
    ProperEdgeColoring G α where
  toEdgeLabeling e := (c.color e).get (htot e)
  proper := by
    intro u v w huv huw hne heq
    have hv : c.color.get u v huv = some ((c.color ⟨s(u, v), huv⟩).get (htot ⟨s(u, v), huv⟩)) :=
      (Option.some_get (htot ⟨s(u, v), huv⟩)).symm
    have hw : c.color.get u w huw = some ((c.color ⟨s(u, w), huw⟩).get (htot ⟨s(u, w), huw⟩)) :=
      (Option.some_get (htot ⟨s(u, w), huw⟩)).symm
    change (c.color ⟨s(u, v), huv⟩).get (htot ⟨s(u, v), huv⟩) =
      (c.color ⟨s(u, w), huw⟩).get (htot ⟨s(u, w), huw⟩) at heq
    rw [heq] at hv
    exact hne (c.proper huv huw hv hw)

/-- Number of colored edges in a partial edge coloring of a finite graph. -/
noncomputable def coloredCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c : PartialEdgeColoring G α) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : G.edgeSet => (c.color e).isSome)).card

theorem coloredCount_le_card_edgeFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c : PartialEdgeColoring G α) :
    c.coloredCount ≤ G.edgeFinset.card := by
  classical
  rw [coloredCount]
  calc
    (Finset.univ.filter (fun e : G.edgeSet => (c.color e).isSome)).card
      ≤ (Finset.univ : Finset G.edgeSet).card := Finset.card_filter_le _ _
    _ = G.edgeFinset.card := by
      simp [SimpleGraph.edgeFinset]

theorem isSome_of_coloredCount_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c : PartialEdgeColoring G α) (h : c.coloredCount = G.edgeFinset.card)
    (e : G.edgeSet) : (c.color e).isSome := by
  classical
  rw [coloredCount] at h
  have hcard : (Finset.univ : Finset G.edgeSet).card = G.edgeFinset.card := by
    simp [SimpleGraph.edgeFinset]
  rw [← hcard] at h
  have hEq : Finset.univ.filter (fun e : G.edgeSet => (c.color e).isSome) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq h.symm)
  have he : e ∈ Finset.univ.filter (fun e : G.edgeSet => (c.color e).isSome) := by
    rw [hEq]
    exact Finset.mem_univ e
  exact (Finset.mem_filter.1 he).2

/-- Uncolor a single edge `s(u, v)` in `c`. -/
noncomputable def erase (c : PartialEdgeColoring G α) (u v : V) :
    PartialEdgeColoring G α where
  color e := by
    classical
    exact if e.1 = s(u, v) then none else c.color e
  proper := by
    classical
    intro x y z hxy hxz a hy hz
    simp only [EdgeLabeling.get] at hy hz
    by_cases h1 : s(x, y) = s(u, v)
    · simp [h1] at hy
    · simp [h1] at hy
      by_cases h2 : s(x, z) = s(u, v)
      · simp [h2] at hz
      · simp [h2] at hz
        exact c.proper hxy hxz hy hz

theorem erase_get_self (c : PartialEdgeColoring G α) {u v : V} (huv : G.Adj u v) :
    (c.erase u v).color.get u v huv = none := by
  classical
  simp [erase, EdgeLabeling.get]

theorem erase_get_of_ne (c : PartialEdgeColoring G α) {u v x y : V} (hxy : G.Adj x y)
    (hne : s(x, y) ≠ s(u, v)) :
    (c.erase u v).color.get x y hxy = c.color.get x y hxy := by
  classical
  simp [erase, EdgeLabeling.get, hne]

theorem erase_isMissing_of_isMissing (c : PartialEdgeColoring G α) {u v x : V} {a : α}
    (h : c.IsMissing x a) :
    (c.erase u v).IsMissing x a := by
  classical
  intro w hxw heq
  simp only [erase, EdgeLabeling.get] at heq
  by_cases hEq : s(x, w) = s(u, v)
  · simp [hEq] at heq
  · simp [hEq] at heq
    exact h w hxw heq

theorem erase_isMissing_left (c : PartialEdgeColoring G α) {u v : V} (huv : G.Adj u v) {a : α}
    (hcol : c.color.get u v huv = some a) :
    (c.erase u v).IsMissing u a := by
  intro w huw heq
  by_cases hvw : w = v
  · subst hvw
    rw [c.erase_get_self huv] at heq
    cases heq
  · have hne : s(u, w) ≠ s(u, v) := by
      intro hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvw rfl
      · exact G.loopless.irrefl _ huv
    rw [c.erase_get_of_ne huw hne] at heq
    exact hvw (c.proper huw huv heq hcol)

theorem erase_coloredCount_add_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c : PartialEdgeColoring G α) {u v : V} (huv : G.Adj u v)
    (hsome : (c.color.get u v huv).isSome) :
    (c.erase u v).coloredCount + 1 = c.coloredCount := by
  classical
  let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
  have hmem : e₀ ∈ Finset.univ.filter (fun e : G.edgeSet => (c.color e).isSome) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hsome⟩
  have hfilt : Finset.univ.filter (fun e : G.edgeSet => ((c.erase u v).color e).isSome) =
      (Finset.univ.filter (fun e : G.edgeSet => (c.color e).isSome)).erase e₀ := by
    ext e
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases he : e = e₀
    · subst he
      simp [erase, e₀]
    · have hval : e.1 ≠ s(u, v) := fun hv => he (Subtype.ext hv)
      simp [erase, he, hval]
  rw [coloredCount, coloredCount, hfilt, Finset.card_erase_add_one hmem]

/-- Assign color `a` to an edge `s(u, v)` when `a` is missing at both `u` and `v`. -/
noncomputable def set (c : PartialEdgeColoring G α) {u v : V} (huv : G.Adj u v) (a : α)
    (hu : c.IsMissing u a) (hv : c.IsMissing v a) :
    PartialEdgeColoring G α where
  color e := by
    classical
    exact if e.1 = s(u, v) then some a else c.color e
  proper := by
    classical
    intro x y z hxy hxz b hy hz
    simp only [EdgeLabeling.get] at hy hz
    by_cases h1 : s(x, y) = s(u, v)
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      by_cases h2 : s(x, z) = s(u, v)
      · rw [Sym2.eq_iff] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h2 with ⟨_, rfl⟩ | ⟨huv', rfl⟩
          · rfl
          · exfalso; exact G.loopless.irrefl _ (huv' ▸ huv)
        · rcases h2 with ⟨hvu', rfl⟩ | ⟨_, rfl⟩
          · exfalso; exact G.loopless.irrefl _ (hvu' ▸ huv)
          · rfl
      · simp only [h2, ↓reduceIte] at hz
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso; exact hu z hxz hz
        · exfalso; exact hv z hxz hz
    · simp only [h1, ↓reduceIte] at hy
      by_cases h2 : s(x, z) = s(u, v)
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso; exact hu y hxy hy
        · exfalso; exact hv y hxy hy
      · simp only [h2, ↓reduceIte] at hz
        exact c.proper hxy hxz hy hz

theorem set_get_self (c : PartialEdgeColoring G α) {u v : V} (huv : G.Adj u v) (a : α)
    (hu : c.IsMissing u a) (hv : c.IsMissing v a) :
    (c.set huv a hu hv).color.get u v huv = some a := by
  classical
  simp [set, EdgeLabeling.get]

theorem set_get_of_ne (c : PartialEdgeColoring G α) {u v x y : V} (huv : G.Adj u v)
    (a : α) (hu : c.IsMissing u a) (hv : c.IsMissing v a)
    (hxy : G.Adj x y) (hne : s(x, y) ≠ s(u, v)) :
    (c.set huv a hu hv).color.get x y hxy = c.color.get x y hxy := by
  classical
  simp [set, EdgeLabeling.get, hne]

theorem set_isMissing_of_ne_color (c : PartialEdgeColoring G α) {u v x : V} (huv : G.Adj u v)
    {a b : α} (hu : c.IsMissing u a) (hv : c.IsMissing v a) (hab : b ≠ a)
    (hx : c.IsMissing x b) :
    (c.set huv a hu hv).IsMissing x b := by
  classical
  intro w hxw heq
  simp only [set, EdgeLabeling.get] at heq
  by_cases hEq : s(x, w) = s(u, v)
  · simp only [hEq, ↓reduceIte, Option.some.injEq] at heq
    exact hab heq.symm
  · simp only [hEq, ↓reduceIte] at heq
    exact hx w hxw heq

theorem set_isMissing_of_not_mem (c : PartialEdgeColoring G α) {u v x : V} (huv : G.Adj u v)
    {a b : α} (hu : c.IsMissing u a) (hv : c.IsMissing v a)
    (hxu : x ≠ u) (hxv : x ≠ v) (hx : c.IsMissing x b) :
    (c.set huv a hu hv).IsMissing x b := by
  intro w hxw heq
  have hne : s(x, w) ≠ s(u, v) := by
    intro hs
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hxu rfl
    · exact hxv rfl
  rw [c.set_get_of_ne huv a hu hv hxw hne] at heq
  exact hx w hxw heq

theorem set_coloredCount_of_none [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c : PartialEdgeColoring G α) {u v : V} (huv : G.Adj u v) (a : α)
    (hu : c.IsMissing u a) (hv : c.IsMissing v a)
    (hnone : c.color.get u v huv = none) :
    (c.set huv a hu hv).coloredCount = c.coloredCount + 1 := by
  classical
  let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
  have hnmem : e₀ ∉ Finset.univ.filter (fun e : G.edgeSet => (c.color e).isSome) := by
    intro hmem
    have hsome : (c.color e₀).isSome := (Finset.mem_filter.1 hmem).2
    change (c.color.get u v huv).isSome at hsome
    rw [hnone] at hsome
    cases hsome
  have hfilt : Finset.univ.filter (fun e : G.edgeSet => ((c.set huv a hu hv).color e).isSome) =
      insert e₀ (Finset.univ.filter (fun e : G.edgeSet => (c.color e).isSome)) := by
    ext e
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases he : e = e₀
    · subst he
      simp [set, e₀]
    · have hval : e.1 ≠ s(u, v) := fun hv => he (Subtype.ext hv)
      simp [set, he, hval]
  rw [coloredCount, coloredCount, hfilt, Finset.card_insert_of_notMem hnmem]

/-- If `G.degree v < Fintype.card α`, then `v` has at least one missing color in `c`. -/
theorem exists_missing_of_degree_lt [Fintype V] [DecidableRel G.Adj] [Fintype α]
    (c : PartialEdgeColoring G α) (v : V) (hdeg : G.degree v < Fintype.card α) :
    ∃ a : α, c.IsMissing v a := by
  classical
  let used : Finset α := (G.neighborFinset v).biUnion fun w =>
    if h : G.Adj v w then (c.color.get v w h).toFinset else ∅
  have hcard : used.card ≤ G.degree v := by
    calc
      used.card ≤ ∑ w ∈ G.neighborFinset v,
          (if h : G.Adj v w then (c.color.get v w h).toFinset else ∅).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighborFinset v, 1 := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hadj : G.Adj v w := (G.mem_neighborFinset v w).1 hw
        simp only [hadj, ↓reduceDIte]
        cases c.color.get v w hadj <;> simp
      _ = G.degree v := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  have hlt : used.card < (Finset.univ : Finset α).card := by
    simpa using lt_of_le_of_lt hcard hdeg
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun w hvw hEq => ha ?_⟩
  refine Finset.mem_biUnion.2 ⟨w, (G.mem_neighborFinset v w).2 hvw, ?_⟩
  simp [hvw, hEq]

/-- If `v` is incident to an uncolored edge `v ~ u` and `G.degree v ≤ Fintype.card α`, then `v`
has at least one missing color in `c`. -/
theorem exists_missing_of_uncolored_edge [Fintype V] [DecidableRel G.Adj] [Fintype α]
    (c : PartialEdgeColoring G α) {v u : V} (hvu : G.Adj v u)
    (hnone : c.color.get v u hvu = none)
    (hdeg : G.degree v ≤ Fintype.card α) :
    ∃ a : α, c.IsMissing v a := by
  classical
  let used : Finset α := ((G.neighborFinset v).erase u).biUnion fun w =>
    if h : G.Adj v w then (c.color.get v w h).toFinset else ∅
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).2 hvu
  have hpos : 0 < G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨u, hu_mem⟩
  have hcard : used.card ≤ G.degree v - 1 := by
    calc
      used.card ≤ ∑ w ∈ (G.neighborFinset v).erase u,
          (if h : G.Adj v w then (c.color.get v w h).toFinset else ∅).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ (G.neighborFinset v).erase u, 1 := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hadj : G.Adj v w := (G.mem_neighborFinset v w).1 (Finset.mem_of_mem_erase hw)
        simp only [hadj, ↓reduceDIte]
        cases c.color.get v w hadj <;> simp
      _ = ((G.neighborFinset v).erase u).card := by simp
      _ = G.degree v - 1 := by
        rw [Finset.card_erase_of_mem hu_mem, SimpleGraph.card_neighborFinset_eq_degree]
  have hlt : used.card < (Finset.univ : Finset α).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun w hvw hEq => ha ?_⟩
  have hwu : w ≠ u := by
    rintro rfl
    rw [hnone] at hEq
    cases hEq
  refine Finset.mem_biUnion.2 ⟨w, Finset.mem_erase.2 ⟨hwu, (G.mem_neighborFinset v w).2 hvw⟩, ?_⟩
  simp [hvw, hEq]

/-- Induction principle for constructing a total `ProperEdgeColoring`: if every partial coloring
with an uncolored edge `u ~ v` can be transformed into a partial coloring with strictly more
colored edges, then `G` admits a `ProperEdgeColoring G α`. -/
theorem exists_properEdgeColoring_of_step [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hstep : ∀ c : PartialEdgeColoring G α,
      ∀ u v (huv : G.Adj u v), c.color.get u v huv = none →
      ∃ c' : PartialEdgeColoring G α, c.coloredCount < c'.coloredCount) :
    Nonempty (ProperEdgeColoring G α) := by
  have haux : ∀ (rem : ℕ) (c : PartialEdgeColoring G α),
      G.edgeFinset.card - c.coloredCount ≤ rem →
      Nonempty (ProperEdgeColoring G α) := by
    intro rem
    induction rem with
    | zero =>
      intro c hrem
      have hle := c.coloredCount_le_card_edgeFinset
      have heq : c.coloredCount = G.edgeFinset.card := by omega
      exact ⟨c.toProperEdgeColoring (c.isSome_of_coloredCount_eq heq)⟩
    | succ k ih =>
      intro c hrem
      by_cases htot : ∀ e : G.edgeSet, (c.color e).isSome
      · exact ⟨c.toProperEdgeColoring htot⟩
      · push Not at htot
        rcases htot with ⟨⟨e, he⟩, hnot⟩
        induction e using Sym2.inductionOn with
        | _ u v =>
          have hnone : c.color.get u v he = none := by
            cases hc : c.color.get u v he with
            | none => rfl
            | some a =>
              exfalso
              exact hnot (by simp [EdgeLabeling.get] at hc; simp [hc])
          obtain ⟨c', hlt⟩ := hstep c u v he hnone
          have hle := c'.coloredCount_le_card_edgeFinset
          exact ih c' (by omega)
  exact haux G.edgeFinset.card (PartialEdgeColoring.empty G α) (Nat.sub_le _ _)

section Kempe

/-- The `(a, b)`-bicolored Kempe subgraph of `G` under partial coloring `c`: edges colored `a`
or `b`. -/
def kempeGraph (c : PartialEdgeColoring G α) (a b : α) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, c.color.get u v h = some a ∨ c.color.get u v h = some b
  symm := ⟨fun u v ⟨h, hc⟩ =>
    ⟨h.symm, by simpa [c.color.get_comm u v h.symm] using hc⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

theorem kempeGraph_le (c : PartialEdgeColoring G α) (a b : α) :
    c.kempeGraph a b ≤ G := by
  intro _ _ ⟨h, _⟩
  exact h

/-- Every vertex has at most two neighbors in `kempeGraph a b`. -/
theorem kempeGraph_deg_le_two (c : PartialEdgeColoring G α) (a b : α)
    {v w₁ w₂ w₃ : V}
    (h₁ : (c.kempeGraph a b).Adj v w₁)
    (h₂ : (c.kempeGraph a b).Adj v w₂)
    (h₃ : (c.kempeGraph a b).Adj v w₃) :
    w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  rcases h₁ with ⟨g₁, c₁ | c₁⟩ <;>
  rcases h₂ with ⟨g₂, c₂ | c₂⟩ <;>
  rcases h₃ with ⟨g₃, c₃ | c₃⟩
  · exact Or.inl (c.proper g₁ g₂ c₁ c₂)
  · exact Or.inl (c.proper g₁ g₂ c₁ c₂)
  · exact Or.inr (Or.inl (c.proper g₁ g₃ c₁ c₃))
  · exact Or.inr (Or.inr (c.proper g₂ g₃ c₂ c₃))
  · exact Or.inr (Or.inr (c.proper g₂ g₃ c₂ c₃))
  · exact Or.inr (Or.inl (c.proper g₁ g₃ c₁ c₃))
  · exact Or.inl (c.proper g₁ g₂ c₁ c₂)
  · exact Or.inl (c.proper g₁ g₂ c₁ c₂)

/-- A vertex missing color `a` has at most one neighbor in `kempeGraph a b`. -/
theorem kempeGraph_deg_le_one_left (c : PartialEdgeColoring G α) (a b : α)
    {v w₁ w₂ : V} (hv : c.IsMissing v a)
    (h₁ : (c.kempeGraph a b).Adj v w₁) (h₂ : (c.kempeGraph a b).Adj v w₂) :
    w₁ = w₂ := by
  rcases h₁ with ⟨g₁, c₁ | c₁⟩
  · exact (hv w₁ g₁ c₁).elim
  · rcases h₂ with ⟨g₂, c₂ | c₂⟩
    · exact (hv w₂ g₂ c₂).elim
    · exact c.proper g₁ g₂ c₁ c₂

/-- A vertex missing color `b` has at most one neighbor in `kempeGraph a b`. -/
theorem kempeGraph_deg_le_one_right (c : PartialEdgeColoring G α) (a b : α)
    {v w₁ w₂ : V} (hv : c.IsMissing v b)
    (h₁ : (c.kempeGraph a b).Adj v w₁) (h₂ : (c.kempeGraph a b).Adj v w₂) :
    w₁ = w₂ := by
  rcases h₁ with ⟨g₁, c₁ | c₁⟩
  · rcases h₂ with ⟨g₂, c₂ | c₂⟩
    · exact c.proper g₁ g₂ c₁ c₂
    · exact (hv w₂ g₂ c₂).elim
  · exact (hv w₁ g₁ c₁).elim

/-- Invert (swap) colors `a` and `b` on all edges in the connected component of `v₀` in
`kempeGraph a b`. -/
noncomputable def swapKempeComponent [DecidableEq α] (c : PartialEdgeColoring G α)
    (a b : α) (v₀ : V) : PartialEdgeColoring G α where
  color := EdgeLabeling.mk
    (fun u w h => by
      classical
      exact if (c.kempeGraph a b).Reachable v₀ u then
        (c.color.get u w h).map (Equiv.swap a b)
      else c.color.get u w h)
    (fun u w h => by
      classical
      have hcomm : c.color.get w u h.symm = c.color.get u w h := c.color.get_comm u w h.symm
      rw [hcomm]
      by_cases hcol : c.color.get u w h = some a ∨ c.color.get u w h = some b
      · have hadj : (c.kempeGraph a b).Adj u w := ⟨h, hcol⟩
        have hiff : (c.kempeGraph a b).Reachable v₀ w ↔ (c.kempeGraph a b).Reachable v₀ u :=
          ⟨fun hr => hr.trans hadj.symm.reachable, fun hr => hr.trans hadj.reachable⟩
        simp [hiff]
      · have hfix : (c.color.get u w h).map (Equiv.swap a b) = c.color.get u w h := by
          cases hc : c.color.get u w h with
          | none => rfl
          | some d =>
            have hda : d ≠ a := fun hEq => hcol (Or.inl (hc.trans (by rw [hEq])))
            have hdb : d ≠ b := fun hEq => hcol (Or.inr (hc.trans (by rw [hEq])))
            simp [Equiv.swap_apply_of_ne_of_ne hda hdb]
        split_ifs <;> simp [hfix])
  proper := by
    classical
    intro u v w huv huw d hv hw
    simp only [EdgeLabeling.get_mk] at hv hw
    by_cases hr : (c.kempeGraph a b).Reachable v₀ u
    · simp only [hr, ↓reduceIte] at hv hw
      have hinj : Function.Injective (Option.map (Equiv.swap a b)) :=
        Option.map_injective (Equiv.swap a b).injective
      have heq : c.color.get u v huv = c.color.get u w huw := hinj (hv.trans hw.symm)
      cases hc : c.color.get u v huv with
      | none =>
        rw [hc] at hv
        cases hv
      | some d' =>
        rw [hc] at heq
        exact c.proper huv huw hc heq.symm
    · simp only [hr, ↓reduceIte] at hv hw
      exact c.proper huv huw hv hw

theorem swapKempeComponent_get_of_reachable [DecidableEq α] (c : PartialEdgeColoring G α)
    (a b : α) (v₀ u w : V) (h : G.Adj u w)
    (hr : (c.kempeGraph a b).Reachable v₀ u) :
    (c.swapKempeComponent a b v₀).color.get u w h =
      (c.color.get u w h).map (Equiv.swap a b) := by
  classical
  simp [swapKempeComponent, EdgeLabeling.get_mk, hr]

theorem swapKempeComponent_get_of_not_reachable [DecidableEq α] (c : PartialEdgeColoring G α)
    (a b : α) (v₀ u w : V) (h : G.Adj u w)
    (hr : ¬ (c.kempeGraph a b).Reachable v₀ u) :
    (c.swapKempeComponent a b v₀).color.get u w h = c.color.get u w h := by
  classical
  simp [swapKempeComponent, EdgeLabeling.get_mk, hr]

theorem swapKempeComponent_get_eq_none_iff [DecidableEq α] (c : PartialEdgeColoring G α)
    (a b : α) (v₀ u w : V) (h : G.Adj u w) :
    (c.swapKempeComponent a b v₀).color.get u w h = none ↔ c.color.get u w h = none := by
  by_cases hr : (c.kempeGraph a b).Reachable v₀ u
  · rw [c.swapKempeComponent_get_of_reachable a b v₀ u w h hr]
    cases c.color.get u w h <;> simp
  · rw [c.swapKempeComponent_get_of_not_reachable a b v₀ u w h hr]

theorem swapKempeComponent_get_of_ne [DecidableEq α] (c : PartialEdgeColoring G α)
    (a b d : α) (v₀ u w : V) (h : G.Adj u w) (hda : d ≠ a) (hdb : d ≠ b) :
    (c.swapKempeComponent a b v₀).color.get u w h = some d ↔ c.color.get u w h = some d := by
  by_cases hr : (c.kempeGraph a b).Reachable v₀ u
  · rw [c.swapKempeComponent_get_of_reachable a b v₀ u w h hr]
    cases hc : c.color.get u w h with
    | none => simp
    | some e =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro heq
        have := congrArg (Equiv.swap a b) heq
        simpa [Equiv.swap_apply_of_ne_of_ne hda hdb] using this
      · rintro rfl
        exact Equiv.swap_apply_of_ne_of_ne hda hdb
  · rw [c.swapKempeComponent_get_of_not_reachable a b v₀ u w h hr]

theorem swapKempeComponent_coloredCount [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [DecidableEq α] (c : PartialEdgeColoring G α) (a b : α) (v₀ : V) :
    (c.swapKempeComponent a b v₀).coloredCount = c.coloredCount := by
  classical
  rw [coloredCount, coloredCount]
  congr 1
  ext ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u w =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ((c.swapKempeComponent a b v₀).color.get u w he).isSome ↔
      (c.color.get u w he).isSome
    by_cases hr : (c.kempeGraph a b).Reachable v₀ u
    · rw [c.swapKempeComponent_get_of_reachable a b v₀ u w he hr]
      simp
    · rw [c.swapKempeComponent_get_of_not_reachable a b v₀ u w he hr]

theorem swapKempeComponent_isMissing_of_reachable [DecidableEq α] (c : PartialEdgeColoring G α)
    (a b d : α) (v₀ u : V) (hr : (c.kempeGraph a b).Reachable v₀ u) :
    (c.swapKempeComponent a b v₀).IsMissing u d ↔ c.IsMissing u (Equiv.swap a b d) := by
  constructor
  · intro h w huw heq
    apply h w huw
    rw [c.swapKempeComponent_get_of_reachable a b v₀ u w huw hr, heq]
    simp
  · intro h w huw heq
    rw [c.swapKempeComponent_get_of_reachable a b v₀ u w huw hr] at heq
    cases hc : c.color.get u w huw with
    | none =>
      rw [hc] at heq
      cases heq
    | some e =>
      rw [hc] at heq
      have hde : Equiv.swap a b e = d := Option.some.inj heq
      have hed : e = Equiv.swap a b d := by
        rw [← hde]
        simp
      exact h w huw (by rw [hc, hed])

theorem swapKempeComponent_isMissing_of_not_reachable [DecidableEq α] (c : PartialEdgeColoring G α)
    (a b d : α) (v₀ u : V) (hr : ¬ (c.kempeGraph a b).Reachable v₀ u) :
    (c.swapKempeComponent a b v₀).IsMissing u d ↔ c.IsMissing u d := by
  constructor <;> intro h w huw heq
  · apply h w huw
    rwa [c.swapKempeComponent_get_of_not_reachable a b v₀ u w huw hr]
  · rw [c.swapKempeComponent_get_of_not_reachable a b v₀ u w huw hr] at heq
    exact h w huw heq

theorem swapKempeComponent_isMissing_of_ne [DecidableEq α] (c : PartialEdgeColoring G α)
    (a b d : α) (v₀ u : V) (hda : d ≠ a) (hdb : d ≠ b) :
    (c.swapKempeComponent a b v₀).IsMissing u d ↔ c.IsMissing u d := by
  by_cases hr : (c.kempeGraph a b).Reachable v₀ u
  · rw [c.swapKempeComponent_isMissing_of_reachable a b d v₀ u hr,
      Equiv.swap_apply_of_ne_of_ne hda hdb]
  · exact c.swapKempeComponent_isMissing_of_not_reachable a b d v₀ u hr

/-- In any graph where every vertex has degree `≤ 2`, two simple paths sharing their first step
and terminating at vertices of degree `≤ 1` must terminate at the same vertex. -/
private theorem eq_end_of_path_deg_le_two {K : SimpleGraph V}
    (hdeg2 : ∀ v w₁ w₂ w₃, K.Adj v w₁ → K.Adj v w₂ → K.Adj v w₃ →
      w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a x b c : V} (hax : K.Adj a x)
    (q₁ : K.Walk x b) (hq₁ : (Walk.cons hax q₁).IsPath)
    (hb : ∀ w₁ w₂, K.Adj b w₁ → K.Adj b w₂ → w₁ = w₂)
    (q₂ : K.Walk x c) (hq₂ : (Walk.cons hax q₂).IsPath)
    (hc : ∀ w₁ w₂, K.Adj c w₁ → K.Adj c w₂ → w₁ = w₂) :
    b = c := by
  induction q₁ generalizing a c with
  | nil =>
    cases q₂ with
    | nil => rfl
    | cons hxy q₂' =>
      have hya : _ = a := hb _ a hxy hax.symm
      rw [Walk.cons_isPath_iff] at hq₂
      have ha_mem : a ∈ (Walk.cons hxy q₂').support := by
        rw [Walk.support_cons, List.mem_cons]
        exact Or.inr (hya ▸ q₂'.start_mem_support)
      exact (hq₂.2 ha_mem).elim
  | @cons x y₁ b hxy₁ q₁' ih =>
    cases q₂ with
    | nil =>
      have hya : y₁ = a := hc y₁ a hxy₁ hax.symm
      rw [Walk.cons_isPath_iff] at hq₁
      have ha_mem : a ∈ (Walk.cons hxy₁ q₁').support := by
        rw [Walk.support_cons, List.mem_cons]
        exact Or.inr (hya ▸ q₁'.start_mem_support)
      exact (hq₁.2 ha_mem).elim
    | @cons _ y₂ _ hxy₂ q₂' =>
      have hy₁a : y₁ ≠ a := by
        intro heq
        rw [Walk.cons_isPath_iff] at hq₁
        have ha_mem : a ∈ (Walk.cons hxy₁ q₁').support := by
          rw [Walk.support_cons, List.mem_cons]
          exact Or.inr (heq ▸ q₁'.start_mem_support)
        exact hq₁.2 ha_mem
      have hy₂a : y₂ ≠ a := by
        intro heq
        rw [Walk.cons_isPath_iff] at hq₂
        have ha_mem : a ∈ (Walk.cons hxy₂ q₂').support := by
          rw [Walk.support_cons, List.mem_cons]
          exact Or.inr (heq ▸ q₂'.start_mem_support)
        exact hq₂.2 ha_mem
      have hy : y₁ = y₂ := by
        rcases hdeg2 x a y₁ y₂ hax.symm hxy₁ hxy₂ with h | h | h
        · exact (hy₁a h.symm).elim
        · exact (hy₂a h.symm).elim
        · exact h
      subst hy
      rw [Walk.cons_isPath_iff] at hq₁ hq₂
      exact ih hxy₁ hq₁.1 hb q₂' hq₂.1 hc

/-- **Three-Endpoint Kempe Obstruction**: in `kempeGraph a b`, if `u, v₁, v₂` are three pairwise
distinct vertices each missing at least one of `{a, b}` (hence of degree `≤ 1` in `kempeGraph a b`),
then `u` cannot reach both `v₁` and `v₂` in `kempeGraph a b`. -/
theorem kempe_not_reachable_both (c : PartialEdgeColoring G α) (a b : α)
    {u v₁ v₂ : V} (huv₁ : u ≠ v₁) (huv₂ : u ≠ v₂) (hv₁₂ : v₁ ≠ v₂)
    (hu : c.IsMissing u a ∨ c.IsMissing u b)
    (hv₁ : c.IsMissing v₁ a ∨ c.IsMissing v₁ b)
    (hv₂ : c.IsMissing v₂ a ∨ c.IsMissing v₂ b) :
    ¬ ((c.kempeGraph a b).Reachable u v₁ ∧ (c.kempeGraph a b).Reachable u v₂) := by
  classical
  rintro ⟨⟨w₁⟩, ⟨w₂⟩⟩
  have hdeg1 : ∀ {z : V}, (c.IsMissing z a ∨ c.IsMissing z b) →
      ∀ x₁ x₂, (c.kempeGraph a b).Adj z x₁ → (c.kempeGraph a b).Adj z x₂ → x₁ = x₂ := by
    intro z hz x₁ x₂ h₁ h₂
    rcases hz with hza | hzb
    · exact c.kempeGraph_deg_le_one_left a b hza h₁ h₂
    · exact c.kempeGraph_deg_le_one_right a b hzb h₁ h₂
  let p₁ := w₁.toPath
  let p₂ := w₂.toPath
  cases hp₁ : p₁.1 with
  | nil => exact huv₁ rfl
  | @cons _ x₁ _ h₁ q₁ =>
    cases hp₂ : p₂.1 with
    | nil => exact huv₂ rfl
    | @cons _ x₂ _ h₂ q₂ =>
      have hx : x₁ = x₂ := hdeg1 hu x₁ x₂ h₁ h₂
      subst hx
      have hp₁' : (Walk.cons h₁ q₁).IsPath := hp₁ ▸ p₁.2
      have hp₂' : (Walk.cons h₂ q₂).IsPath := hp₂ ▸ p₂.2
      exact hv₁₂ (eq_end_of_path_deg_le_two (fun _ _ _ _ => c.kempeGraph_deg_le_two a b)
        h₁ q₁ hp₁' (hdeg1 hv₁) q₂ hp₂' (hdeg1 hv₂))

end Kempe

end PartialEdgeColoring

end PartialEdgeColoringSection

end TruthMines.Core.Combinatorics.EdgeColoring
