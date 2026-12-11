import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Vizing Fans, Kempe Alternating Chains, Vizing's Edge-Coloring Theorem, and Vizing's Adjacency Lemma

Pure-kernel development of proper edge colorings, two-color Kempe chains, Vizing fans,
**Vizing's Edge-Coloring Theorem (1964)** (`χ'(G) ≤ Δ(G) + 1`), and **Vizing's Adjacency Lemma
(1965)** for edge-`Δ`-critical simple graphs:

* **Proper Edge Colorings and `G.edgeSet` Equivalence (`ProperEdgeColoring`, `IsEdgeColorable`,
  `isEdgeColorable_iff_edgeSetColoring`, `IsEdgeCritical`)**:
  Symmetric edge colorings `V → V → Fin k` injective on incident edges, proved equivalent for every
  `k ≥ 1` to proper `Fin k`-colorings of `G.edgeSet`.
* **Two-Color Kempe Chains (`kempeGraph`, `not_kempeReachable_both_of_missing`, `kempeSwap`)**:
  In any proper `Fin k`-edge-coloring, the `{α, β}`-Kempe subgraph (`α ≠ β`) has maximum degree at
  most `2`, degree at most `1` at vertices missing `α` or `β`, satisfies
  `2 |S| ≤ ∑_{u ∈ S} deg(u) + 2` on every reachable component `S`, and therefore connects a vertex
  `x` missing `α` to at most one distinct vertex missing `β`. Swapping `α ↔ β` on a Kempe
  component preserves properness and leaves missing-color sets invariant at all vertices missing
  neither `α` nor `β`.
* **Vizing Fans, Vizing's Adjacency Lemma, and Vizing's Edge-Coloring Theorem
  (`not_isEdgeColorable_maxDegree_neighbors_ge`, `vizing_adjacency_lemma`,
  `vizing_edge_coloring_theorem`)**:
  If `∀ u, G.degree u ≤ k`, `¬ IsEdgeColorable G k`, `G.Adj x y`, and `G - {x, y}` is
  `k`-edge-colorable, then `x` has at least `k + 1 - G.degree y` neighbors of degree `k` in
  `N_G(x) \ {y}`. Specializing `k = Δ` yields Vizing's Adjacency Lemma on edge-`Δ`-critical graphs
  (together with `d(x) + d(y) ≥ Δ + 2`, `δ(G) ≥ 2`, and at least two degree-`Δ` neighbors per
  vertex), while specializing `k = Δ + 1` by induction on `|E(G)|` yields Vizing's theorem
  `IsEdgeColorable G (Δ + 1)`.
-/

set_option autoImplicit false

namespace TruthMines.VizingEdgeCriticalGraphs

open Finset SimpleGraph

section ProperEdgeColoring

private lemma ite_pos {P : Prop} [Decidable P] {α : Type*} (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg {P : Prop} [Decidable P] {α : Type*} (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl


/-- A proper `Fin k`-edge-coloring of a simple graph `G`, represented as a symmetric function on
vertex pairs assigning distinct colors to distinct edges sharing an endpoint. -/
structure ProperEdgeColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  color : V → V → Fin k
  symm : ∀ u v : V, color u v = color v u
  proper : ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v ≠ w → color u v ≠ color u w

/-- `G` admits a proper `Fin k`-edge-coloring. -/
def IsEdgeColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty (ProperEdgeColoring G k)

/-- For every `k ≥ 1`, `IsEdgeColorable G k` is equivalent to a proper `Fin k`-coloring of
`G.edgeSet` (assigning distinct colors to distinct edges sharing an incident vertex). -/
theorem isEdgeColorable_iff_edgeSetColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    IsEdgeColorable G k ↔
      ∃ φ : G.edgeSet → Fin k,
        ∀ ⦃eLeft eRight : G.edgeSet⦄, eLeft ≠ eRight →
          (∃ u : V, u ∈ (eLeft : Sym2 V) ∧ u ∈ (eRight : Sym2 V)) → φ eLeft ≠ φ eRight := by
  classical
  constructor
  · rintro ⟨c⟩
    let liftSym : Sym2 V → Fin k :=
      Sym2.lift ⟨c.color, fun a b => c.symm a b⟩
    refine ⟨fun e => liftSym e.val, ?_⟩
    rintro ⟨eLeft, heLeft⟩ ⟨eRight, heRight⟩ hne ⟨u, huLeft, huRight⟩
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp huLeft
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp huRight
    have hvw : v ≠ w := by
      intro h
      apply hne
      subst h
      rfl
    exact c.proper (G.mem_edgeSet.mp heLeft) (G.mem_edgeSet.mp heRight) hvw
  · rintro ⟨φ, hφ⟩
    let dflt : Fin k := ⟨0, hk⟩
    refine ⟨{
      color := fun u v =>
        if h : s(u, v) ∈ G.edgeSet then φ ⟨s(u, v), h⟩ else dflt
      symm := fun u v => by
        have heq : (s(u, v) : Sym2 V) = s(v, u) := Sym2.eq_swap
        simp only [heq]
      proper := fun u v w huv huw hvw => by
        have hev : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr huv
        have hew : s(u, w) ∈ G.edgeSet := G.mem_edgeSet.mpr huw
        simp only [hev, hew, ↓reduceDIte]
        refine hφ ?_ ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩
        intro hsub
        have hsym : (s(u, v) : Sym2 V) = s(u, w) := congrArg Subtype.val hsub
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨rfl, rfl⟩
        · exact hvw h
        · exact huv.ne rfl
    }⟩

/-- Monotonicity of proper edge colorings under passing to a subgraph `H ≤ G`. -/
def ProperEdgeColoring.mono {V : Type*} {G H : SimpleGraph V} {k : ℕ}
    (hle : H ≤ G) (c : ProperEdgeColoring G k) : ProperEdgeColoring H k where
  color := c.color
  symm := c.symm
  proper := fun _ _ _ huv huw hvw => c.proper (hle huv) (hle huw) hvw

lemma IsEdgeColorable.mono {V : Type*} {G H : SimpleGraph V} {k : ℕ}
    (hle : H ≤ G) (hc : IsEdgeColorable G k) : IsEdgeColorable H k :=
  hc.map (ProperEdgeColoring.mono hle)

/-- A finite simple graph `G` is edge-`Δ`-critical if it has no isolated vertices, maximum degree
`Δ`, is not `Δ`-edge-colorable, and deleting any single edge yields a `Δ`-edge-colorable graph. -/
structure IsEdgeCritical {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : Prop where
  no_isolated : ∀ u : V, 1 ≤ G.degree u
  degree_le : ∀ u : V, G.degree u ≤ Δ
  exists_max_degree : ∃ u : V, G.degree u = Δ
  not_colorable : ¬ IsEdgeColorable G Δ
  delete_edge_colorable :
    ∀ ⦃x y : V⦄, G.Adj x y → IsEdgeColorable (G.deleteEdges {s(x, y)}) Δ

end ProperEdgeColoring

section MissingColors

/-- Colors appearing on edges of `G` incident to `u`. -/
def usedColors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (u : V) : Finset (Fin k) :=
  (G.neighborFinset u).image (c.color u)

/-- Colors in `Fin k` missing at vertex `u` under `c`. -/
def missingColors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (u : V) : Finset (Fin k) :=
  Finset.univ \ usedColors G c u

lemma mem_usedColors_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (u : V) (α : Fin k) :
    α ∈ usedColors G c u ↔ ∃ v : V, G.Adj u v ∧ c.color u v = α := by
  simp [usedColors, G.mem_neighborFinset]

lemma mem_missingColors_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : ProperEdgeColoring G k) (u : V) (α : Fin k) :
    α ∈ missingColors G c u ↔ ∀ v : V, G.Adj u v → c.color u v ≠ α := by
  simp [missingColors, mem_usedColors_iff]

lemma card_usedColors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (u : V) :
    (usedColors G c u).card = G.degree u := by
  unfold usedColors
  rw [Finset.card_image_of_injOn, card_neighborFinset_eq_degree]
  intro v hv w hw heq
  by_contra hne
  exact c.proper ((G.mem_neighborFinset u v).mp hv) ((G.mem_neighborFinset u w).mp hw) hne heq

lemma card_missingColors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (u : V) :
    (missingColors G c u).card = k - G.degree u := by
  unfold missingColors
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_usedColors,
    Finset.card_univ, Fintype.card_fin]

lemma missingColors_nonempty_of_degree_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) {u : V} (hlt : G.degree u < k) :
    (missingColors G c u).Nonempty := by
  rw [← Finset.card_pos, card_missingColors]
  omega

/-- Extending a coloring of `G - {x, y}` to `G` when a common color `β` is missing at both `x` and
`y`. -/
def extendDeletedEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {x y : V}
    (hxy : G.Adj x y) (c : ProperEdgeColoring (G.deleteEdges {s(x, y)}) k) {β : Fin k}
    (hx : β ∈ missingColors (G.deleteEdges {s(x, y)}) c x)
    (hy : β ∈ missingColors (G.deleteEdges {s(x, y)}) c y) :
    ProperEdgeColoring G k where
  color := fun u v =>
    if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then β else c.color u v
  symm := fun u v => by
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · have h' : (v = x ∧ u = y) ∨ (v = y ∧ u = x) := h.symm.imp And.symm And.symm
      rw [ite_pos h, ite_pos h']
    · have h' : ¬ ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) :=
        fun hc => h (hc.symm.imp And.symm And.symm)
      rw [ite_neg h, ite_neg h', c.symm u v]
  proper := fun u v w huv huw hvw => by
    have hneq : x ≠ y := hxy.ne
    by_cases hv : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · have hw : ¬ ((u = x ∧ w = y) ∨ (u = y ∧ w = x)) := by
        rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rintro (⟨_, rfl⟩ | ⟨hxy', _⟩); exact hvw rfl; exact hneq hxy'
        · rintro (⟨hyx, _⟩ | ⟨_, rfl⟩); exact hneq hyx.symm; exact hvw rfl
      rw [ite_pos hv, ite_neg hw]
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hadj' : (G.deleteEdges {s(u, v)}).Adj u w := by
          rw [deleteEdges_adj]
          refine ⟨huw, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨_, rfl⟩ | ⟨huv', _⟩); exact hvw rfl; exact hneq huv'
        exact ((mem_missingColors_iff _ c u β).mp hx w hadj').symm
      · have hadj' : (G.deleteEdges {s(v, u)}).Adj u w := by
          rw [deleteEdges_adj]
          refine ⟨huw, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨hvu, _⟩ | ⟨_, rfl⟩); exact hneq hvu.symm; exact hvw rfl
        exact ((mem_missingColors_iff _ c u β).mp hy w hadj').symm
    · by_cases hw : (u = x ∧ w = y) ∨ (u = y ∧ w = x)
      · rw [ite_neg hv, ite_pos hw]
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hadj' : (G.deleteEdges {s(u, w)}).Adj u v := by
            rw [deleteEdges_adj]
            refine ⟨huv, ?_⟩
            simp only [Set.mem_singleton_iff, Sym2.eq_iff]
            rintro (⟨_, rfl⟩ | ⟨huw', _⟩); exact hvw rfl; exact hneq huw'
          exact (mem_missingColors_iff _ c u β).mp hx v hadj'
        · have hadj' : (G.deleteEdges {s(w, u)}).Adj u v := by
            rw [deleteEdges_adj]
            refine ⟨huv, ?_⟩
            simp only [Set.mem_singleton_iff, Sym2.eq_iff]
            rintro (⟨hwu, _⟩ | ⟨_, rfl⟩); exact hneq hwu.symm; exact hvw rfl
          exact (mem_missingColors_iff _ c u β).mp hy v hadj'
      · rw [ite_neg hv, ite_neg hw]
        have hadjv : (G.deleteEdges {s(x, y)}).Adj u v := by
          rw [deleteEdges_adj]
          refine ⟨huv, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          exact hv
        have hadjw : (G.deleteEdges {s(x, y)}).Adj u w := by
          rw [deleteEdges_adj]
          refine ⟨huw, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          exact hw
        exact c.proper hadjv hadjw hvw

/-- Recoloring an existing edge `{x, z}` of `H` to a color `β` missing at both `x` and `z`. -/
def recolorSingleEdge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ}
    (c : ProperEdgeColoring H k) {x z : V} (hxz : H.Adj x z) {β : Fin k}
    (hx : β ∈ missingColors H c x) (hz : β ∈ missingColors H c z) :
    ProperEdgeColoring H k where
  color := fun u v =>
    if (u = x ∧ v = z) ∨ (u = z ∧ v = x) then β else c.color u v
  symm := fun u v => by
    by_cases h : (u = x ∧ v = z) ∨ (u = z ∧ v = x)
    · have h' : (v = x ∧ u = z) ∨ (v = z ∧ u = x) := h.symm.imp And.symm And.symm
      rw [ite_pos h, ite_pos h']
    · have h' : ¬ ((v = x ∧ u = z) ∨ (v = z ∧ u = x)) :=
        fun hc => h (hc.symm.imp And.symm And.symm)
      rw [ite_neg h, ite_neg h', c.symm u v]
  proper := fun u v w huv huw hvw => by
    have hneq : x ≠ z := hxz.ne
    by_cases hv : (u = x ∧ v = z) ∨ (u = z ∧ v = x)
    · have hw : ¬ ((u = x ∧ w = z) ∨ (u = z ∧ w = x)) := by
        rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rintro (⟨_, rfl⟩ | ⟨hxz', _⟩); exact hvw rfl; exact hneq hxz'
        · rintro (⟨hzx, _⟩ | ⟨_, rfl⟩); exact hneq hzx.symm; exact hvw rfl
      rw [ite_pos hv, ite_neg hw]
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ((mem_missingColors_iff H c u β).mp hx w huw).symm
      · exact ((mem_missingColors_iff H c u β).mp hz w huw).symm
    · by_cases hw : (u = x ∧ w = z) ∨ (u = z ∧ w = x)
      · rw [ite_neg hv, ite_pos hw]
        rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (mem_missingColors_iff H c u β).mp hx v huv
        · exact (mem_missingColors_iff H c u β).mp hz v huv
      · rw [ite_neg hv, ite_neg hw]
        exact c.proper huv huw hvw

lemma recolorSingleEdge_missingColors_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ}
    (c : ProperEdgeColoring H k) {x z : V} (hxz : H.Adj x z) {β : Fin k}
    (hx : β ∈ missingColors H c x) (hz : β ∈ missingColors H c z)
    {u : V} (hux : u ≠ x) (huz : u ≠ z) :
    missingColors H (recolorSingleEdge H c hxz hx hz) u = missingColors H c u := by
  ext α
  simp only [mem_missingColors_iff, recolorSingleEdge]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  have hnot : ¬ ((u = x ∧ v = z) ∨ (u = z ∧ v = x)) := by
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exact hux rfl; exact huz rfl
  rw [ite_neg hnot]

lemma oldColor_mem_recolorSingleEdge_missingColors {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ}
    (c : ProperEdgeColoring H k) {x z : V} (hxz : H.Adj x z) {β : Fin k}
    (hx : β ∈ missingColors H c x) (hz : β ∈ missingColors H c z) :
    c.color x z ∈ missingColors H (recolorSingleEdge H c hxz hx hz) x := by
  rw [mem_missingColors_iff]
  intro w hxw
  change (if (x = x ∧ w = z) ∨ (x = z ∧ w = x) then β else c.color x w) ≠ c.color x z
  by_cases hwz : w = z
  · subst hwz
    have hhit : (x = x ∧ w = w) ∨ (x = w ∧ w = x) := Or.inl ⟨rfl, rfl⟩
    rw [ite_pos hhit]
    exact ((mem_missingColors_iff H c x β).mp hx w hxz).symm
  · have hmiss : ¬ ((x = x ∧ w = z) ∨ (x = z ∧ w = x)) := by
      rintro (⟨_, rfl⟩ | ⟨rfl, _⟩); exact hwz rfl; exact hxz.ne rfl
    rw [ite_neg hmiss]
    exact c.proper hxw hxz hwz

end MissingColors

section KempeChains

/-- Transposition swapping two colors `α` and `β` in `Fin k`. -/
def swapTwoColors {k : ℕ} (α β γ : Fin k) : Fin k :=
  if γ = α then β else if γ = β then α else γ

lemma swapTwoColors_involutive {k : ℕ} (α β : Fin k) :
    Function.Involutive (swapTwoColors α β) := by
  intro γ
  unfold swapTwoColors
  by_cases hα : γ = α
  · subst hα; by_cases hβ : γ = β <;> simp [hβ]
  · by_cases hβ : γ = β
    · subst hβ; simp
    · simp [hα, hβ]

lemma swapTwoColors_injective {k : ℕ} (α β : Fin k) :
    Function.Injective (swapTwoColors α β) :=
  (swapTwoColors_involutive α β).injective

/-- Two-color Kempe subgraph of `G` spanned by edges colored `α` or `β`. -/
def kempeGraph {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : ProperEdgeColoring G k)
    (α β : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (c.color u v = α ∨ c.color u v = β)
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [c.symm v u]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1.ne rfl⟩

instance instDecidableRelKempeGraphAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : ProperEdgeColoring G k) (α β : Fin k) :
    DecidableRel (kempeGraph G c α β).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ (c.color u v = α ∨ c.color u v = β)))

lemma kempeGraph_degree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) {α β : Fin k} :
    ∀ u : V, (kempeGraph G c α β).degree u ≤ 2 := by
  intro u
  let K := kempeGraph G c α β
  rw [← card_neighborFinset_eq_degree]
  have hsub : (K.neighborFinset u).image (c.color u) ⊆ ({α, β} : Finset (Fin k)) := by
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨v, hv, rfl⟩
    have hadj : K.Adj u v := (K.mem_neighborFinset u v).mp hv
    rcases hadj.2 with h | h <;> simp [h]
  have hinj : Set.InjOn (c.color u) (K.neighborFinset u) := by
    intro v hv w hw heq
    by_contra hne
    exact c.proper ((K.mem_neighborFinset u v).mp hv).1 ((K.mem_neighborFinset u w).mp hw).1 hne heq
  calc (K.neighborFinset u).card
      = ((K.neighborFinset u).image (c.color u)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({α, β} : Finset (Fin k)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

lemma kempeGraph_degree_le_one_of_missing_left {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) {α β : Fin k} {u : V} (hmiss : α ∈ missingColors G c u) :
    (kempeGraph G c α β).degree u ≤ 1 := by
  let K := kempeGraph G c α β
  rw [← card_neighborFinset_eq_degree]
  have hsub : (K.neighborFinset u).image (c.color u) ⊆ ({β} : Finset (Fin k)) := by
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨v, hv, rfl⟩
    have hadj : K.Adj u v := (K.mem_neighborFinset u v).mp hv
    have hne : c.color u v ≠ α := (mem_missingColors_iff G c u α).mp hmiss v hadj.1
    rcases hadj.2 with h | h
    · exact False.elim (hne h)
    · simp [h]
  have hinj : Set.InjOn (c.color u) (K.neighborFinset u) := by
    intro v hv w hw heq
    by_contra hne
    exact c.proper ((K.mem_neighborFinset u v).mp hv).1 ((K.mem_neighborFinset u w).mp hw).1 hne heq
  calc (K.neighborFinset u).card
      = ((K.neighborFinset u).image (c.color u)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({β} : Finset (Fin k)).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton β

lemma kempeGraph_degree_le_one_of_missing_right {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) {α β : Fin k} {u : V} (hmiss : β ∈ missingColors G c u) :
    (kempeGraph G c α β).degree u ≤ 1 := by
  let K := kempeGraph G c α β
  rw [← card_neighborFinset_eq_degree]
  have hsub : (K.neighborFinset u).image (c.color u) ⊆ ({α} : Finset (Fin k)) := by
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨v, hv, rfl⟩
    have hadj : K.Adj u v := (K.mem_neighborFinset u v).mp hv
    have hne : c.color u v ≠ β := (mem_missingColors_iff G c u β).mp hmiss v hadj.1
    rcases hadj.2 with h | h
    · simp [h]
    · exact False.elim (hne h)
  have hinj : Set.InjOn (c.color u) (K.neighborFinset u) := by
    intro v hv w hw heq
    by_contra hne
    exact c.proper ((K.mem_neighborFinset u v).mp hv).1 ((K.mem_neighborFinset u w).mp hw).1 hne heq
  calc (K.neighborFinset u).card
      = ((K.neighborFinset u).image (c.color u)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({α} : Finset (Fin k)).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton α

/-- Any walk from `x ∈ T` to `w ∉ T` crosses an edge from `T` to `V \ T` reachable from `x`. -/
private lemma exists_boundary_edge_of_reachable {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) {x w : V}
    (hr : H.Reachable x w) {T : Finset V} (hx : x ∈ T) (hw : w ∉ T) :
    ∃ u ∈ T, ∃ v : V, v ∉ T ∧ H.Adj u v ∧ H.Reachable x v := by
  rw [reachable_eq_reflTransGen] at hr
  induction hr with
  | refl => exact False.elim (hw hx)
  | @tail b c hxb hbc ih =>
    by_cases hb : b ∈ T
    · refine ⟨b, hb, c, hw, hbc, ?_⟩
      rw [reachable_eq_reflTransGen]
      exact hxb.tail hbc
    · exact ih hb

/-- In any finite simple graph `H`, the reachable component `S` of `x` satisfies the spanning-tree
degree-sum inequality `2 |S| ≤ (∑ u ∈ S, H.degree u) + 2`. -/
lemma two_mul_card_reachable_le_sum_degree_add_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) [DecidablePred (H.Reachable x)] :
    2 * (Finset.univ.filter (H.Reachable x)).card ≤
      (∑ u ∈ Finset.univ.filter (H.Reachable x), H.degree u) + 2 := by
  set S : Finset V := Finset.univ.filter (H.Reachable x)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Reachable.refl x⟩
  have hgrow : ∀ m : ℕ, 1 ≤ m → m ≤ S.card →
      ∃ T : Finset V, T ⊆ S ∧ x ∈ T ∧ T.card = m ∧
        2 * T.card ≤ (∑ u ∈ T, (T.filter (H.Adj u)).card) + 2 := by
    intro m hm1
    induction m with
    | zero => omega
    | succ m ih =>
      intro hms
      by_cases hmZero : m = 0
      · subst hmZero
        refine ⟨{x}, Finset.singleton_subset_iff.mpr hxS, Finset.mem_singleton_self x,
          Finset.card_singleton x, ?_⟩
        simp
      · have hm_ge : 1 ≤ m := by omega
        obtain ⟨T, hTS, hxT, hTcard, hTsum⟩ := ih hm_ge (by omega)
        have hlt : T.card < S.card := by omega
        obtain ⟨w, hwS, hwT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hrw : H.Reachable x w := (Finset.mem_filter.mp hwS).2
        obtain ⟨u, huT, v, hvT, huv, hrv⟩ := exists_boundary_edge_of_reachable H hrw hxT hwT
        have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hrv⟩
        let Tnext : Finset V := insert v T
        have hTnext_sub : Tnext ⊆ S := Finset.insert_subset_iff.mpr ⟨hvS, hTS⟩
        have hxTnext : x ∈ Tnext := Finset.mem_insert_of_mem hxT
        have hTnext_card : Tnext.card = m + 1 := by
          rw [Finset.card_insert_of_notMem hvT, hTcard]
        have hv_deg : 1 ≤ (Tnext.filter (H.Adj v)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem huT, huv.symm⟩⟩
        have hu_deg : (T.filter (H.Adj u)).card + 1 ≤ (Tnext.filter (H.Adj u)).card := by
          have hv_not : v ∉ T.filter (H.Adj u) := fun h => hvT (Finset.mem_filter.mp h).1
          rw [← Finset.card_insert_of_notMem hv_not]
          refine Finset.card_le_card ?_
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self z T, huv⟩
          · rcases Finset.mem_filter.mp hz' with ⟨hzT, huzz⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hzT, huzz⟩
        have hother_deg : ∀ z ∈ T.erase u,
            (T.filter (H.Adj z)).card ≤ (Tnext.filter (H.Adj z)).card := by
          intro z _
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert v T))
        have hsum_T : ∑ z ∈ T, (T.filter (H.Adj z)).card =
            (T.filter (H.Adj u)).card + ∑ z ∈ T.erase u, (T.filter (H.Adj z)).card :=
          (Finset.add_sum_erase T (fun z => (T.filter (H.Adj z)).card) huT).symm
        have hsum_Tnext : ∑ z ∈ Tnext, (Tnext.filter (H.Adj z)).card =
            (Tnext.filter (H.Adj v)).card +
              ((Tnext.filter (H.Adj u)).card + ∑ z ∈ T.erase u, (Tnext.filter (H.Adj z)).card) := by
          dsimp only [Tnext]
          rw [Finset.sum_insert hvT,
            ← Finset.add_sum_erase T (fun z => ((insert v T).filter (H.Adj z)).card) huT]
        have herase_le : ∑ z ∈ T.erase u, (T.filter (H.Adj z)).card ≤
            ∑ z ∈ T.erase u, (Tnext.filter (H.Adj z)).card :=
          Finset.sum_le_sum hother_deg
        refine ⟨Tnext, hTnext_sub, hxTnext, hTnext_card, ?_⟩
        omega
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hxS⟩
  obtain ⟨T, hTS, _, hTcard, hTsum⟩ := hgrow S.card hScard_pos le_rfl
  have hTeq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
  rw [hTeq] at hTsum
  have hsub_deg : ∀ u ∈ S, (S.filter (H.Adj u)).card ≤ H.degree u := by
    intro u _
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card ?_
    intro z hz
    exact (H.mem_neighborFinset u z).mpr (Finset.mem_filter.mp hz).2
  have hsum_le : ∑ u ∈ S, (S.filter (H.Adj u)).card ≤ ∑ u ∈ S, H.degree u :=
    Finset.sum_le_sum hsub_deg
  omega

/-- A vertex `x` missing color `α` cannot reach two distinct vertices `wLeft ≠ wRight` (both
distinct from `x`) that both miss color `β` in the `{α, β}`-Kempe graph. -/
lemma not_kempeReachable_both_of_missing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) {α β : Fin k} {x wLeft wRight : V}
    (hx : α ∈ missingColors G c x)
    (hwLeft : β ∈ missingColors G c wLeft) (hwRight : β ∈ missingColors G c wRight)
    (hxwLeft : wLeft ≠ x) (hxwRight : wRight ≠ x) (hwLR : wLeft ≠ wRight) :
    ¬ ((kempeGraph G c α β).Reachable x wLeft ∧ (kempeGraph G c α β).Reachable x wRight) := by
  classical
  rintro ⟨hrLeft, hrRight⟩
  let H := kempeGraph G c α β
  have hconn := two_mul_card_reachable_le_sum_degree_add_two H x
  set S : Finset V := Finset.univ.filter (H.Reachable x)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Reachable.refl x⟩
  have hwLeftS : wLeft ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ wLeft, hrLeft⟩
  have hwRightS : wRight ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ wRight, hrRight⟩
  have hdx : H.degree x ≤ 1 := kempeGraph_degree_le_one_of_missing_left G c hx
  have hdwLeft : H.degree wLeft ≤ 1 := kempeGraph_degree_le_one_of_missing_right G c hwLeft
  have hdwRight : H.degree wRight ≤ 1 := kempeGraph_degree_le_one_of_missing_right G c hwRight
  let T : Finset V := {x, wLeft, wRight}
  have hTS : T ⊆ S := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hTcard : T.card = 3 := by
    have hnot : x ∉ ({wLeft, wRight} : Finset V) := by
      simp [hxwLeft.symm, hxwRight.symm]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hwLR]
  have hsum_split : ∑ u ∈ S, H.degree u =
      (∑ u ∈ S \ T, H.degree u) + ∑ u ∈ T, H.degree u := by
    conv_lhs => rw [← Finset.sdiff_union_of_subset hTS]
    exact Finset.sum_union Finset.sdiff_disjoint
  have hsum_T : ∑ u ∈ T, H.degree u ≤ 3 := by
    have hnotLeft : x ∉ ({wLeft, wRight} : Finset V) := by simp [hxwLeft.symm, hxwRight.symm]
    have hnotRight : wLeft ∉ ({wRight} : Finset V) := by simp [hwLR]
    dsimp [T]
    rw [Finset.sum_insert hnotLeft, Finset.sum_insert hnotRight, Finset.sum_singleton]
    omega
  have hsum_rest : ∑ u ∈ S \ T, H.degree u ≤ 2 * (S \ T).card := by
    calc ∑ u ∈ S \ T, H.degree u ≤ ∑ _u ∈ S \ T, 2 :=
          Finset.sum_le_sum fun u _ => kempeGraph_degree_le_two G c u
      _ = 2 * (S \ T).card := by simp [Nat.mul_comm]
  have hcard_split : S.card = (S \ T).card + T.card :=
    (Finset.card_sdiff_add_card_eq_card hTS).symm
  omega

/-- Swapping `α ↔ β` on the `{α, β}`-Kempe component of root `r` yields a valid proper
`Fin k`-edge-coloring of `G`. -/
noncomputable def kempeSwap {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (α β : Fin k) (r : V) :
    ProperEdgeColoring G k := by
  classical
  let H := kempeGraph G c α β
  refine {
    color := fun u v =>
      if H.Reachable r u ∧ H.Reachable r v then swapTwoColors α β (c.color u v) else c.color u v
    symm := fun u v => by
      by_cases h : H.Reachable r u ∧ H.Reachable r v
      · have h' : H.Reachable r v ∧ H.Reachable r u := ⟨h.2, h.1⟩
        rw [ite_pos h, ite_pos h', c.symm u v]
      · have h' : ¬ (H.Reachable r v ∧ H.Reachable r u) := fun hc => h ⟨hc.2, hc.1⟩
        rw [ite_neg h, ite_neg h', c.symm u v]
    proper := fun u v w huv huw hvw => ?_
  }
  have hpointwise : ∀ z : V, G.Adj u z →
      (if H.Reachable r u ∧ H.Reachable r z then swapTwoColors α β (c.color u z) else c.color u z) =
        if H.Reachable r u then swapTwoColors α β (c.color u z) else c.color u z := by
    intro z huz
    by_cases hru : H.Reachable r u
    · by_cases hrz : H.Reachable r z
      · simp [hru, hrz]
      · simp only [hru, hrz, and_false, ↓reduceIte]
        have hnot_ab : ¬ (c.color u z = α ∨ c.color u z = β) := by
          intro hab
          exact hrz (hru.trans (Adj.reachable ⟨huz, hab⟩))
        push Not at hnot_ab
        unfold swapTwoColors
        simp [hnot_ab.1, hnot_ab.2]
    · simp [hru]
  rw [hpointwise v huv, hpointwise w huw]
  by_cases hru : H.Reachable r u
  · simp only [hru, ↓reduceIte]
    exact fun heq => c.proper huv huw hvw (swapTwoColors_injective α β heq)
  · simp only [hru, ↓reduceIte]
    exact c.proper huv huw hvw

lemma kempeSwap_color_of_not_reachable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (α β : Fin k) (r : V) {u : V}
    (hnr : ¬ (kempeGraph G c α β).Reachable r u) (v : V) :
    (kempeSwap G c α β r).color u v = c.color u v := by
  classical
  change (if (kempeGraph G c α β).Reachable r u ∧ (kempeGraph G c α β).Reachable r v
    then swapTwoColors α β (c.color u v) else c.color u v) = c.color u v
  simp [hnr]

lemma kempeSwap_color_of_reachable_adj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (α β : Fin k) (r : V) {u v : V}
    (hr : (kempeGraph G c α β).Reachable r u) (huv : G.Adj u v) :
    (kempeSwap G c α β r).color u v = swapTwoColors α β (c.color u v) := by
  classical
  change (if (kempeGraph G c α β).Reachable r u ∧ (kempeGraph G c α β).Reachable r v
    then swapTwoColors α β (c.color u v) else c.color u v) = swapTwoColors α β (c.color u v)
  by_cases hrv : (kempeGraph G c α β).Reachable r v
  · simp [hr, hrv]
  · simp only [hr, hrv, and_false, ↓reduceIte]
    have hnot_ab : ¬ (c.color u v = α ∨ c.color u v = β) := by
      intro hab
      exact hrv (hr.trans (Adj.reachable ⟨huv, hab⟩))
    push Not at hnot_ab
    unfold swapTwoColors
    simp [hnot_ab.1, hnot_ab.2]

lemma kempeSwap_missingColors_of_not_reachable {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (α β : Fin k) (r : V) {u : V}
    (hnr : ¬ (kempeGraph G c α β).Reachable r u) :
    missingColors G (kempeSwap G c α β r) u = missingColors G c u := by
  ext γ
  simp only [mem_missingColors_iff]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [kempeSwap_color_of_not_reachable G c α β r hnr v]

lemma mem_kempeSwap_missingColors_of_reachable {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (α β : Fin k) (r : V) {u : V}
    (hr : (kempeGraph G c α β).Reachable r u) (γ : Fin k) :
    swapTwoColors α β γ ∈ missingColors G (kempeSwap G c α β r) u ↔
      γ ∈ missingColors G c u := by
  simp only [mem_missingColors_iff]
  refine forall_congr' fun v => imp_congr_right fun huv => ?_
  rw [kempeSwap_color_of_reachable_adj G c α β r hr huv]
  exact (swapTwoColors_injective α β).ne_iff

/-- If `u` misses neither `α` nor `β` under `c`, then `kempeSwap G c α β r` leaves
`missingColors` at `u` completely unchanged regardless of whether `u` is reachable from `r`. -/
lemma kempeSwap_missingColors_of_not_missing_both {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : ProperEdgeColoring G k) (α β : Fin k) (r : V) {u : V}
    (hα : α ∉ missingColors G c u) (hβ : β ∉ missingColors G c u) :
    missingColors G (kempeSwap G c α β r) u = missingColors G c u := by
  by_cases hr : (kempeGraph G c α β).Reachable r u
  · ext γ
    have hinv := swapTwoColors_involutive α β γ
    conv_lhs => rw [← hinv]
    rw [mem_kempeSwap_missingColors_of_reachable G c α β r hr (swapTwoColors α β γ)]
    by_cases hγα : γ = α
    · subst hγα
      have hswap : swapTwoColors γ β γ = β := by unfold swapTwoColors; simp
      rw [hswap]
      exact iff_of_false hβ hα
    · by_cases hγβ : γ = β
      · subst hγβ
        have hswap : swapTwoColors α γ γ = α := by
          unfold swapTwoColors
          rw [ite_neg hγα]
          simp
        rw [hswap]
        exact iff_of_false hα hβ
      · have hswap : swapTwoColors α β γ = γ := by
          unfold swapTwoColors
          rw [ite_neg hγα, ite_neg hγβ]
        rw [hswap]
  · exact kempeSwap_missingColors_of_not_reachable G c α β r hr

end KempeChains

section VizingFansAndAdjacencyLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Vizing fan at pivot `x` starting from `y` for a proper coloring `c` of `G - {x, y}`:
a duplicate-free list `F` of `G`-neighbors of `x` beginning with `y` such that for every `1 ≤ i`,
the color `c(x, F[i])` is missing in `G - {x, y}` at some earlier fan vertex `F[j]` (`j < i`). -/
structure IsVizingFan (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (x y : V)
    (c : ProperEdgeColoring (G.deleteEdges {s(x, y)}) k) (F : List V) : Prop where
  nodup : F.Nodup
  nonempty : F ≠ []
  head_eq : ∀ h : F ≠ [], F.head h = y
  adj : ∀ z ∈ F, G.Adj x z
  fan_step :
    ∀ (i : ℕ) (hi : i < F.length), 1 ≤ i →
      ∃ (j : ℕ) (hj : j < i),
        c.color x (F[i]'hi) ∈
          missingColors (G.deleteEdges {s(x, y)}) c (F[j]'(lt_trans hj hi))

lemma isVizingFan_singleton (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {x y : V}
    (hxy : G.Adj x y) (c : ProperEdgeColoring (G.deleteEdges {s(x, y)}) k) :
    IsVizingFan G x y c [y] where
  nodup := List.nodup_singleton y
  nonempty := List.cons_ne_nil y []
  head_eq := fun _ => rfl
  adj := fun z hz => by
    simp only [List.mem_singleton] at hz
    subst hz
    exact hxy
  fan_step := fun i hi hiPos => by
    simp at hi
    omega

lemma IsVizingFan.getElem_zero_eq {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {x y : V}
    {c : ProperEdgeColoring (G.deleteEdges {s(x, y)}) k} {F : List V}
    (hF : IsVizingFan G x y c F) (hPos : 0 < F.length) :
    F[0]'hPos = y := by
  cases F with
  | nil => exact False.elim (hF.nonempty rfl)
  | cons hd tl => exact hF.head_eq (List.cons_ne_nil hd tl)

lemma IsVizingFan.take {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {x y : V}
    {c : ProperEdgeColoring (G.deleteEdges {s(x, y)}) k} {F : List V}
    (hF : IsVizingFan G x y c F) {m : ℕ} (hmPos : 1 ≤ m) (hm : m ≤ F.length) :
    IsVizingFan G x y c (F.take m) where
  nodup := hF.nodup.take
  nonempty := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp [Nat.min_eq_left hm] at hlen
    omega
  head_eq := fun hne => by
    have hlen : 0 < (F.take m).length := List.length_pos_iff.mpr hne
    have hPos : 0 < F.length := by omega
    calc (F.take m).head hne = (F.take m)[0]'hlen := List.head_eq_getElem_zero hne
      _ = F[0]'hPos := List.getElem_take
      _ = y := hF.getElem_zero_eq hPos
  adj := fun z hz => hF.adj z (List.mem_of_mem_take hz)
  fan_step := fun i hi hiPos => by
    have hiF : i < F.length := lt_of_lt_of_le (by simp at hi; exact hi.1) hm
    obtain ⟨j, hj, hmiss⟩ := hF.fan_step i hiF hiPos
    refine ⟨j, hj, ?_⟩
    simp only [List.getElem_take]
    exact hmiss

/-- **Vizing Fan Shifting Lemma**: if any vertex `F[m]` in a Vizing fan shares a missing color `β`
with the pivot `x` in `G - {x, y}`, then `G` is `k`-edge-colorable. -/
lemma vizingFan_shift_recolor (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {x y : V}
    (hxy : G.Adj x y) :
    ∀ (m : ℕ) (c : ProperEdgeColoring (G.deleteEdges {s(x, y)}) k) (F : List V),
      IsVizingFan G x y c F → ∀ (hm : m < F.length) {β : Fin k},
      β ∈ missingColors (G.deleteEdges {s(x, y)}) c x →
      β ∈ missingColors (G.deleteEdges {s(x, y)}) c (F[m]'hm) →
      IsEdgeColorable G k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro c F hF hm β hβx hβm
    by_cases hmZero : m = 0
    · subst hmZero
      have hy : F[0]'hm = y := hF.getElem_zero_eq hm
      rw [hy] at hβm
      exact ⟨extendDeletedEdge G hxy c hβx hβm⟩
    · have hmPos : 1 ≤ m := by omega
      let G' := G.deleteEdges {s(x, y)}
      let z := F[m]'hm
      have hPos : 0 < F.length := by omega
      have hzy : z ≠ y := by
        rw [← hF.getElem_zero_eq hPos]
        intro heq
        have hidx : m = 0 := (hF.nodup.getElem_inj_iff (hi := hm) (hj := hPos)).mp heq
        omega
      have hxz : G.Adj x z := hF.adj z (List.getElem_mem hm)
      have hxz' : G'.Adj x z := by
        dsimp only [G']
        rw [deleteEdges_adj]
        refine ⟨hxz, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨_, rfl⟩ | ⟨hxy', _⟩); exact hzy rfl; exact hxy.ne hxy'
      obtain ⟨j, hjm, hγj⟩ := hF.fan_step m hm hmPos
      let cNext := recolorSingleEdge G' c hxz' hβx hβm
      have hγxNext : c.color x z ∈ missingColors G' cNext x :=
        oldColor_mem_recolorSingleEdge_missingColors G' c hxz' hβx hβm
      let fPref := F.take (j + 1)
      have hjF : j < F.length := lt_trans hjm hm
      have hjSuccLe : j + 1 ≤ F.length := by omega
      have hF_prefix : IsVizingFan G x y c fPref := hF.take (by omega) hjSuccLe
      have hPrefLen : fPref.length = j + 1 := by
        simp [fPref, Nat.min_eq_left hjSuccLe]
      have hne_z : ∀ (t : ℕ) (ht : t < fPref.length), fPref[t]'ht ≠ z := by
        intro t ht
        have htF : t < F.length := by omega
        have heq_elem : fPref[t]'ht = F[t]'htF := List.getElem_take
        rw [heq_elem]
        intro hsame
        have hidx : t = m := (hF.nodup.getElem_inj_iff (hi := htF) (hj := hm)).mp hsame
        omega
      have hne_x : ∀ (t : ℕ) (ht : t < fPref.length), fPref[t]'ht ≠ x := by
        intro t ht hsame
        have hadj := hF_prefix.adj (fPref[t]'ht) (List.getElem_mem ht)
        rw [hsame] at hadj
        exact hadj.ne rfl
      have hfPrefNext : IsVizingFan G x y cNext fPref := {
        nodup := hF_prefix.nodup
        nonempty := hF_prefix.nonempty
        head_eq := hF_prefix.head_eq
        adj := hF_prefix.adj
        fan_step := fun i hi hiPos => by
          obtain ⟨r, hri, hmiss_r⟩ := hF_prefix.fan_step i hi hiPos
          refine ⟨r, hri, ?_⟩
          have hr_lt : r < fPref.length := lt_trans hri hi
          have hmiss_eq :
              missingColors G' cNext (fPref[r]'hr_lt) = missingColors G' c (fPref[r]'hr_lt) :=
            recolorSingleEdge_missingColors_of_ne G' c hxz' hβx hβm (hne_x r hr_lt) (hne_z r hr_lt)
          have hcol_eq : cNext.color x (fPref[i]'hi) = c.color x (fPref[i]'hi) := by
            change (if (x = x ∧ fPref[i]'hi = z) ∨ (x = z ∧ fPref[i]'hi = x)
              then β else c.color x (fPref[i]'hi)) = c.color x (fPref[i]'hi)
            have hnot : ¬ ((x = x ∧ fPref[i]'hi = z) ∨ (x = z ∧ fPref[i]'hi = x)) := by
              rintro (⟨_, hiz⟩ | ⟨hxz_eq, _⟩)
              · exact hne_z i hi hiz
              · exact hxz.ne hxz_eq
            exact ite_neg hnot _ _
          change cNext.color x (fPref[i]'hi) ∈ missingColors G' cNext (fPref[r]'hr_lt)
          rw [hmiss_eq, hcol_eq]
          exact hmiss_r
      }
      have hj_lt_pref : j < fPref.length := by omega
      have hγjNext : c.color x z ∈ missingColors G' cNext (fPref[j]'hj_lt_pref) := by
        rw [recolorSingleEdge_missingColors_of_ne G' c hxz' hβx hβm
          (hne_x j hj_lt_pref) (hne_z j hj_lt_pref)]
        have helem : fPref[j]'hj_lt_pref = F[j]'hjF := List.getElem_take
        rw [helem]
        exact hγj
      exact ih j hjm cNext fPref hfPrefNext hj_lt_pref hγxNext hγjNext

/-- When `G` is not `k`-edge-colorable and `G.degree x ≤ k`, the missing-color sets of all vertices
in any Vizing fan `F` at `(x, y)` are pairwise disjoint. -/
lemma vizingFan_pairwiseDisjoint_missingColors (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {x y : V} (hxy : G.Adj x y) (hdegx : G.degree x ≤ k) (hnc : ¬ IsEdgeColorable G k) :
    ∀ (iHigh : ℕ) (c : ProperEdgeColoring (G.deleteEdges {s(x, y)}) k) (F : List V),
      IsVizingFan G x y c F → ∀ (hiHigh : iHigh < F.length) (iLow : ℕ) (hiOrder : iLow < iHigh),
      Disjoint (missingColors (G.deleteEdges {s(x, y)}) c (F[iLow]'(lt_trans hiOrder hiHigh)))
        (missingColors (G.deleteEdges {s(x, y)}) c (F[iHigh]'hiHigh)) := by
  let G' := G.deleteEdges {s(x, y)}
  have hdegx' : G'.degree x < k := by
    have hsub : G'.neighborFinset x ⊆ (G.neighborFinset x).erase y := by
      intro z hz
      have hadj : G'.Adj x z := (G'.mem_neighborFinset x z).mp hz
      dsimp only [G'] at hadj
      rw [deleteEdges_adj] at hadj
      refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset x z).mpr hadj.1⟩
      intro hzy
      subst hzy
      exact hadj.2 (Set.mem_singleton _)
    have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    have hcard_le : G'.degree x ≤ ((G.neighborFinset x).erase y).card := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hy_mem, card_neighborFinset_eq_degree] at hcard_le
    have hpos : 1 ≤ G.degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, hy_mem⟩
    omega
  intro iHigh
  induction iHigh using Nat.strong_induction_on with
  | h iHigh ih =>
    intro c F hF hiHigh iLow hiOrder
    rw [Finset.disjoint_left]
    intro β hβLow hβHigh
    obtain ⟨α, hαx⟩ := missingColors_nonempty_of_degree_lt G' c hdegx'
    have hnot_α : ∀ (t : ℕ) (ht : t < F.length), α ∉ missingColors G' c (F[t]'ht) := by
      intro t ht hαt
      exact hnc (vizingFan_shift_recolor G hxy t c F hF ht hαx hαt)
    have hαβ : α ≠ β := by
      intro heq
      subst heq
      exact hnot_α iHigh hiHigh hβHigh
    have hnot_β_before : ∀ (t : ℕ) (ht : t < iHigh), t ≠ iLow →
        β ∉ missingColors G' c (F[t]'(lt_trans ht hiHigh)) := by
      intro t ht hne hβt
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdisj := ih iLow hiOrder c F hF (lt_trans hiOrder hiHigh) t hlt
        exact Finset.disjoint_left.mp hdisj hβt hβLow
      · have hdisj := ih t ht c F hF (lt_trans ht hiHigh) iLow hgt
        exact Finset.disjoint_left.mp hdisj hβLow hβt
    let H := kempeGraph G' c α β
    have hiLow : iLow < F.length := lt_trans hiOrder hiHigh
    have hne_low_x : F[iLow]'hiLow ≠ x := fun h => (hF.adj _ (List.getElem_mem hiLow)).ne h.symm
    have hne_high_x : F[iHigh]'hiHigh ≠ x :=
      fun h => (hF.adj _ (List.getElem_mem hiHigh)).ne h.symm
    have hne_low_high : F[iLow]'hiLow ≠ F[iHigh]'hiHigh := by
      intro h
      have := (hF.nodup.getElem_inj_iff (hi := hiLow) (hj := hiHigh)).mp h
      omega
    have swap_contradiction :
        ∀ (idx : ℕ) (hidx : idx < F.length),
          idx ≤ iHigh →
          β ∈ missingColors G' c (F[idx]'hidx) →
          ¬ H.Reachable (F[idx]'hidx) x →
          (∀ (t : ℕ) (ht : t < idx),
            missingColors G' (kempeSwap G' c α β (F[idx]'hidx)) (F[t]'(lt_trans ht hidx)) =
              missingColors G' c (F[t]'(lt_trans ht hidx))) →
          False := by
      intro idx hidx _ hβ_idx hnr_x hinv_prev
      let r := F[idx]'hidx
      let cSwap := kempeSwap G' c α β r
      let fCut := F.take (idx + 1)
      have hidxSuccLe : idx + 1 ≤ F.length := by omega
      have hCutLen : fCut.length = idx + 1 := by simp [fCut, Nat.min_eq_left hidxSuccLe]
      have hF_pref : IsVizingFan G x y c fCut := hF.take (by omega) hidxSuccLe
      have hfCutSwap : IsVizingFan G x y cSwap fCut := {
        nodup := hF_pref.nodup
        nonempty := hF_pref.nonempty
        head_eq := hF_pref.head_eq
        adj := hF_pref.adj
        fan_step := fun s hs hsPos => by
          obtain ⟨q, hqs, hmiss_q⟩ := hF_pref.fan_step s hs hsPos
          refine ⟨q, hqs, ?_⟩
          have hcol : cSwap.color x (fCut[s]'hs) = c.color x (fCut[s]'hs) :=
            kempeSwap_color_of_not_reachable G' c α β r hnr_x _
          have hq_lt_idx : q < idx := by omega
          have hq_elem : fCut[q]'(lt_trans hqs hs) = F[q]'(lt_trans hq_lt_idx hidx) :=
            List.getElem_take
          change cSwap.color x (fCut[s]'hs) ∈ missingColors G' cSwap (fCut[q]'(lt_trans hqs hs))
          rw [hcol, hq_elem, hinv_prev q hq_lt_idx]
          simpa [hq_elem] using hmiss_q
      }
      have hαx' : α ∈ missingColors G' cSwap x := by
        rw [kempeSwap_missingColors_of_not_reachable G' c α β r hnr_x]
        exact hαx
      have hidx_lt : idx < fCut.length := by omega
      have hα_idx' : α ∈ missingColors G' cSwap (fCut[idx]'hidx_lt) := by
        have helem : fCut[idx]'hidx_lt = r := List.getElem_take
        rw [helem]
        have hswap : swapTwoColors α β β = α := by
          unfold swapTwoColors
          simp [hαβ.symm]
        rw [← hswap, mem_kempeSwap_missingColors_of_reachable G' c α β r (Reachable.refl r) β]
        exact hβ_idx
      exact hnc (vizingFan_shift_recolor G hxy idx cSwap fCut hfCutSwap hidx_lt hαx' hα_idx')
    by_cases hrHigh : H.Reachable x (F[iHigh]'hiHigh)
    · have hnrLow : ¬ H.Reachable x (F[iLow]'hiLow) := fun hrLow =>
        not_kempeReachable_both_of_missing G' c hαx hβLow hβHigh
          hne_low_x hne_high_x hne_low_high ⟨hrLow, hrHigh⟩
      have hnrLow_symm : ¬ H.Reachable (F[iLow]'hiLow) x := fun h => hnrLow h.symm
      exact swap_contradiction iLow hiLow (le_of_lt hiOrder) hβLow hnrLow_symm (fun t ht =>
        kempeSwap_missingColors_of_not_missing_both G' c α β (F[iLow]'hiLow)
          (hnot_α t (lt_trans ht hiLow))
          (hnot_β_before t (lt_trans ht hiOrder) (Nat.ne_of_lt ht)))
    · have hnrHigh_symm : ¬ H.Reachable (F[iHigh]'hiHigh) x := fun h => hrHigh h.symm
      by_cases hrHighLow : H.Reachable (F[iHigh]'hiHigh) (F[iLow]'hiLow)
      · have hnrLow_symm : ¬ H.Reachable (F[iLow]'hiLow) x :=
          fun h => hnrHigh_symm (hrHighLow.trans h)
        exact swap_contradiction iLow hiLow (le_of_lt hiOrder) hβLow hnrLow_symm (fun t ht =>
          kempeSwap_missingColors_of_not_missing_both G' c α β (F[iLow]'hiLow)
            (hnot_α t (lt_trans ht hiLow))
            (hnot_β_before t (lt_trans ht hiOrder) (Nat.ne_of_lt ht)))
      · exact swap_contradiction iHigh hiHigh le_rfl hβHigh hnrHigh_symm (fun t ht => by
          by_cases htiLow : t = iLow
          · subst htiLow
            exact kempeSwap_missingColors_of_not_reachable G' c α β (F[iHigh]'hiHigh) hrHighLow
          · exact kempeSwap_missingColors_of_not_missing_both G' c α β (F[iHigh]'hiHigh)
              (hnot_α t (lt_trans ht hiHigh))
              (hnot_β_before t ht htiLow))

/-- Extending any Vizing fan to a maximal Vizing fan by bounded induction on
`Fintype.card V - F.length`. -/
private lemma exists_maximal_vizingFan (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {x y : V}
    (hxy : G.Adj x y) (c : ProperEdgeColoring (G.deleteEdges {s(x, y)}) k) :
    ∃ F : List V, IsVizingFan G x y c F ∧
      ∀ z : V, z ∉ F → ¬ IsVizingFan G x y c (F ++ [z]) := by
  classical
  have step : ∀ (rem : ℕ) (F : List V),
      IsVizingFan G x y c F →
      Fintype.card V - F.length = rem →
      ∃ F' : List V, IsVizingFan G x y c F' ∧
        ∀ z : V, z ∉ F' → ¬ IsVizingFan G x y c (F' ++ [z]) := by
    intro rem
    induction rem with
    | zero =>
      intro F hF hrem
      refine ⟨F, hF, fun z hz hFz => ?_⟩
      have hlen : (F ++ [z]).length ≤ Fintype.card V := hFz.nodup.length_le_card
      have hlenF : F.length ≤ Fintype.card V := hF.nodup.length_le_card
      simp at hlen
      omega
    | succ r ih =>
      intro F hF hrem
      by_cases hex : ∃ z : V, z ∉ F ∧ IsVizingFan G x y c (F ++ [z])
      · obtain ⟨z, _, hFz⟩ := hex
        have hlen_le : (F ++ [z]).length ≤ Fintype.card V := hFz.nodup.length_le_card
        simp at hlen_le
        exact ih (F ++ [z]) hFz (by simp; omega)
      · push Not at hex
        exact ⟨F, hF, hex⟩
  exact step (Fintype.card V - ([y] : List V).length) [y] (isVizingFan_singleton G hxy c) rfl

/-- **General Vizing Fan Adjacency Bound**: if `∀ u, G.degree u ≤ k`, `¬ IsEdgeColorable G k`,
`G.Adj x y`, and `G - {x, y}` is `k`-edge-colorable, then `x` has at least `k + 1 - G.degree y`
neighbors of degree `k` in `N_G(x) \ {y}`. -/
theorem not_isEdgeColorable_maxDegree_neighbors_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hdeg : ∀ u : V, G.degree u ≤ k) (hnc : ¬ IsEdgeColorable G k)
    {x y : V} (hxy : G.Adj x y) (hdel : IsEdgeColorable (G.deleteEdges {s(x, y)}) k) :
    k + 1 - G.degree y ≤
      (((G.neighborFinset x).erase y).filter (fun z => G.degree z = k)).card := by
  classical
  obtain ⟨c⟩ := hdel
  let G' := G.deleteEdges {s(x, y)}
  obtain ⟨F, hF, hmax⟩ := exists_maximal_vizingFan G hxy c
  have hPos : 0 < F.length := List.length_pos_iff.mpr hF.nonempty
  have hy_mem_F : y ∈ F.toFinset := by
    rw [List.mem_toFinset, ← hF.getElem_zero_eq hPos]
    exact List.getElem_mem hPos
  let M : Finset (Fin k) := F.toFinset.biUnion (missingColors G' c)
  have hM_sub : M ⊆ ((F.toFinset.erase y).image (c.color x)) := by
    intro β hβ
    rcases Finset.mem_biUnion.mp hβ with ⟨w, hwF, hβw⟩
    rw [List.mem_toFinset] at hwF
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwF
    have hβ_not_x : β ∉ missingColors G' c x := fun hβx =>
      hnc (vizingFan_shift_recolor G hxy j c F hF hj hβx hβw)
    rw [mem_missingColors_iff] at hβ_not_x
    push Not at hβ_not_x
    obtain ⟨z, hxz', hcolz⟩ := hβ_not_x
    have hxz'_unfold : (G.deleteEdges {s(x, y)}).Adj x z := hxz'
    rw [deleteEdges_adj] at hxz'_unfold
    have hxz : G.Adj x z := hxz'_unfold.1
    have hzy : z ≠ y := by
      intro heq
      subst heq
      exact hxz'_unfold.2 (Set.mem_singleton _)
    have hzF : z ∈ F := by
      by_contra hz_not
      refine hmax z hz_not ?_
      refine {
        nodup := List.nodup_append.mpr ⟨hF.nodup, List.nodup_singleton z, fun a ha b hb hab => by
          have hbz : b = z := List.mem_singleton.mp hb
          rw [← hbz, ← hab] at hz_not
          exact hz_not ha⟩
        nonempty := by simp
        head_eq := fun hne => by
          cases F with
          | nil => exact False.elim (hF.nonempty rfl)
          | cons hd tl => exact hF.head_eq (List.cons_ne_nil hd tl)
        adj := fun u hu => by
          rcases List.mem_append.mp hu with huF | huz
          · exact hF.adj u huF
          · simp only [List.mem_singleton] at huz
            subst huz
            exact hxz
        fan_step := fun i hi hiPos => by
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hilt : i < F.length
          · obtain ⟨q, hqi, hmq⟩ := hF.fan_step i hilt hiPos
            refine ⟨q, hqi, ?_⟩
            rw [List.getElem_append_left hilt, List.getElem_append_left (lt_trans hqi hilt)]
            exact hmq
          · have hieq : i = F.length := by omega
            subst hieq
            refine ⟨j, hj, ?_⟩
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
              List.getElem_append_left hj, hcolz]
            exact hβw
      }
    exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzy, List.mem_toFinset.mpr hzF⟩, hcolz⟩
  have hM_card_le : M.card ≤ (F.toFinset.erase y).card :=
    le_trans (Finset.card_le_card hM_sub) Finset.card_image_le
  have hdisj_set :
      (F.toFinset : Set V).PairwiseDisjoint (missingColors G' c) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, List.mem_toFinset] at hu hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hij_ne : i ≠ j := fun h => huv (by subst h; rfl)
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact vizingFan_pairwiseDisjoint_missingColors G hxy (hdeg x) hnc j c F hF hj i hlt
    · exact (vizingFan_pairwiseDisjoint_missingColors G hxy (hdeg x) hnc i c F hF hi j hgt).symm
  have hM_card_eq : M.card = ∑ w ∈ F.toFinset, (missingColors G' c w).card :=
    Finset.card_biUnion hdisj_set
  have hsum_split : ∑ w ∈ F.toFinset, (missingColors G' c w).card =
      (missingColors G' c y).card + ∑ z ∈ F.toFinset.erase y, (missingColors G' c z).card :=
    (Finset.add_sum_erase F.toFinset (fun w => (missingColors G' c w).card) hy_mem_F).symm
  have hy_deg' : G'.degree y = G.degree y - 1 := by
    have heq_nbhd : G'.neighborFinset y = (G.neighborFinset y).erase x := by
      ext z
      rw [G'.mem_neighborFinset, Finset.mem_erase, G.mem_neighborFinset]
      dsimp only [G']
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨hyz, hnot⟩
        refine ⟨?_, hyz⟩
        intro hzx
        subst hzx
        exact hnot (Or.inr ⟨rfl, rfl⟩)
      · rintro ⟨hzx, hyz⟩
        refine ⟨hyz, ?_⟩
        rintro (⟨hyx, _⟩ | ⟨_, hzx'⟩)
        · exact hxy.ne hyx.symm
        · exact hzx hzx'
    rw [← card_neighborFinset_eq_degree, heq_nbhd,
      Finset.card_erase_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm),
      card_neighborFinset_eq_degree]
  have hy_pos : 1 ≤ G.degree y := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset y x).mpr hxy.symm⟩
  have hy_degy_le : G.degree y ≤ k := hdeg y
  have hy_miss : (missingColors G' c y).card = k + 1 - G.degree y := by
    rw [card_missingColors, hy_deg']
    omega
  have hz_deg' : ∀ z ∈ F.toFinset.erase y, G'.degree z = G.degree z := by
    intro z hz
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzF : z ∈ F := List.mem_toFinset.mp (Finset.mem_erase.mp hz).2
    have hzx : z ≠ x := fun h => (hF.adj z hzF).ne h.symm
    have heq_nbhd : G'.neighborFinset z = G.neighborFinset z := by
      ext w
      rw [G'.mem_neighborFinset, G.mem_neighborFinset]
      dsimp only [G']
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨fun h => h.1, fun hzw => ⟨hzw, ?_⟩⟩
      rintro (⟨hzx', _⟩ | ⟨hzy', _⟩)
      · exact hzx hzx'
      · exact hzy hzy'
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, heq_nbhd]
  set R := F.toFinset.erase y
  let R_max := R.filter (fun z => G.degree z = k)
  let R_lt := R \ R_max
  have hR_card : R_lt.card + R_max.card = R.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ R)
  have hR_lt_sum : R_lt.card ≤ ∑ z ∈ R, (missingColors G' c z).card := by
    have hsub_lt : R_lt ⊆ R := Finset.sdiff_subset
    calc R_lt.card = ∑ _z ∈ R_lt, 1 := by simp
      _ ≤ ∑ z ∈ R_lt, (missingColors G' c z).card := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hzR : z ∈ R := (Finset.mem_sdiff.mp hz).1
        have hzne : G.degree z ≠ k := fun hk =>
          (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzR, hk⟩)
        have hzle : G.degree z ≤ k := hdeg z
        rw [card_missingColors, hz_deg' z hzR]
        omega
      _ ≤ ∑ z ∈ R, (missingColors G' c z).card :=
        Finset.sum_le_sum_of_subset hsub_lt
  have hR_max_sub : R_max ⊆ ((G.neighborFinset x).erase y).filter (fun z => G.degree z = k) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzR, hzk⟩
    rcases Finset.mem_erase.mp hzR with ⟨hzy, hzF⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr
        ⟨hzy, (G.mem_neighborFinset x z).mpr (hF.adj z (List.mem_toFinset.mp hzF))⟩, hzk⟩
  have hR_max_le : R_max.card ≤
      (((G.neighborFinset x).erase y).filter (fun z => G.degree z = k)).card :=
    Finset.card_le_card hR_max_sub
  omega

/-- **Vizing's Adjacency Lemma (1965)**: in any edge-`Δ`-critical simple graph `G`, for every edge
`{x, y}` of `G`, vertex `x` has at least `Δ + 1 - G.degree y` neighbors of degree `Δ` other than
`y`. -/
theorem vizing_adjacency_lemma {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hcrit : IsEdgeCritical G Δ) {x y : V} (hxy : G.Adj x y) :
    Δ + 1 - G.degree y ≤
      (((G.neighborFinset x).erase y).filter (fun z => G.degree z = Δ)).card :=
  not_isEdgeColorable_maxDegree_neighbors_ge G hcrit.degree_le hcrit.not_colorable hxy
    (hcrit.delete_edge_colorable hxy)

/-- Every adjacent pair `{x, y}` in an edge-`Δ`-critical graph satisfies
`Δ + 2 ≤ G.degree x + G.degree y`. -/
theorem IsEdgeCritical.degree_add_degree_ge {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hcrit : IsEdgeCritical G Δ) {x y : V} (hxy : G.Adj x y) :
    Δ + 2 ≤ G.degree x + G.degree y := by
  have hval := vizing_adjacency_lemma hcrit hxy
  have hle : (((G.neighborFinset x).erase y).filter (fun z => G.degree z = Δ)).card ≤
      ((G.neighborFinset x).erase y).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
    card_neighborFinset_eq_degree] at hle
  have hy : G.degree y ≤ Δ := hcrit.degree_le y
  have hx : 1 ≤ G.degree x := hcrit.no_isolated x
  omega

/-- Every vertex in an edge-`Δ`-critical graph has degree at least `2` (`δ(G) ≥ 2`). -/
theorem IsEdgeCritical.two_le_degree {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hcrit : IsEdgeCritical G Δ) (x : V) :
    2 ≤ G.degree x := by
  have hpos : 0 < (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]
    exact hcrit.no_isolated x
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hsum := hcrit.degree_add_degree_ge ((G.mem_neighborFinset x y).mp hy)
  have hle : G.degree y ≤ Δ := hcrit.degree_le y
  omega

/-- Every vertex in an edge-`Δ`-critical graph is adjacent to at least two vertices of maximum
degree `Δ`. -/
theorem IsEdgeCritical.two_le_maxDegree_neighbors {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hcrit : IsEdgeCritical G Δ) (x : V) :
    2 ≤ ((G.neighborFinset x).filter (fun z => G.degree z = Δ)).card := by
  have hdegTwo : 2 ≤ (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]
    exact hcrit.two_le_degree x
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x).card)
  have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
  by_cases hy_max : G.degree y = Δ
  · have hval := vizing_adjacency_lemma hcrit hxy
    rw [hy_max] at hval
    have hOne : 1 ≤ (((G.neighborFinset x).erase y).filter (fun z => G.degree z = Δ)).card := by
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hOne
    rcases Finset.mem_filter.mp hz with ⟨hz_er, hzk⟩
    rcases Finset.mem_erase.mp hz_er with ⟨hzy, hzn⟩
    have hpair : ({y, z} : Finset V) ⊆ (G.neighborFinset x).filter (fun w => G.degree w = Δ) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_filter.mpr ⟨hy, hy_max⟩
      · rw [Finset.mem_singleton.mp hw']
        exact Finset.mem_filter.mpr ⟨hzn, hzk⟩
    calc 2 = ({y, z} : Finset V).card := (Finset.card_pair hzy.symm).symm
      _ ≤ ((G.neighborFinset x).filter (fun w => G.degree w = Δ)).card :=
        Finset.card_le_card hpair
  · have hy_lt : G.degree y < Δ := lt_of_le_of_ne (hcrit.degree_le y) hy_max
    have hval := vizing_adjacency_lemma hcrit hxy
    have hsub : ((G.neighborFinset x).erase y).filter (fun z => G.degree z = Δ) ⊆
        (G.neighborFinset x).filter (fun z => G.degree z = Δ) :=
      Finset.filter_subset_filter _ (Finset.erase_subset y _)
    have hle := Finset.card_le_card hsub
    omega

/-- **Vizing's Edge-Coloring Theorem (1964)**: every finite simple graph `G` of maximum degree at
most `Δ` admits a proper `(Δ + 1)`-edge-coloring (`χ'(G) ≤ Δ(G) + 1`). -/
theorem vizing_edge_coloring_theorem (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (hdeg : ∀ u : V, G.degree u ≤ Δ) :
    IsEdgeColorable G (Δ + 1) := by
  classical
  have step : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m →
      (∀ u : V, H.degree u ≤ Δ) →
      IsEdgeColorable H (Δ + 1) := by
    intro m
    induction m with
    | zero =>
      intro H _ hempty _
      refine ⟨{
        color := fun _ _ => ⟨0, Nat.succ_pos Δ⟩
        symm := fun _ _ => rfl
        proper := fun u v _ huv _ _ => by
          have hmem : s(u, v) ∈ H.edgeFinset := mem_edgeFinset.mpr (H.mem_edgeSet.mpr huv)
          have hpos : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
          omega
      }⟩
    | succ m ih =>
      intro H _ hcard hdegH
      have hpos : 0 < H.edgeFinset.card := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : H.Adj x y := H.mem_edgeSet.mp (mem_edgeFinset.mp he)
        let H' := H.deleteEdges ({s(x, y)} : Finset (Sym2 V))
        have hcard' : H'.edgeFinset.card = m := by
          change (H.deleteEdges (({s(x, y)} : Finset (Sym2 V)) : Set (Sym2 V))).edgeFinset.card = m
          rw [edgeFinset_deleteEdges,
            Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he),
            Finset.card_singleton]
          omega
        have hdegH' : ∀ u : V, H'.degree u ≤ Δ := by
          intro u
          calc H'.degree u ≤ H.degree u := by
                rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
                refine Finset.card_le_card fun z hz => ?_
                have hadj : H'.Adj u z := (H'.mem_neighborFinset u z).mp hz
                dsimp only [H'] at hadj
                exact (H.mem_neighborFinset u z).mpr (deleteEdges_adj.mp hadj).1
            _ ≤ Δ := hdegH u
        have hdel : IsEdgeColorable (H.deleteEdges {s(x, y)}) (Δ + 1) := by
          simpa [H'] using ih H' hcard' hdegH'
        by_contra hnc
        have hdegH_succ : ∀ u : V, H.degree u ≤ Δ + 1 :=
          fun u => le_trans (hdegH u) (Nat.le_succ Δ)
        have hval :=
          not_isEdgeColorable_maxDegree_neighbors_ge H hdegH_succ hnc hxy hdel
        have hempty_max :
            (((H.neighborFinset x).erase y).filter (fun z => H.degree z = Δ + 1)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _
          have := hdegH z
          omega
        have hy_le : H.degree y ≤ Δ := hdegH y
        rw [hempty_max] at hval
        omega
  exact step G.edgeFinset.card G rfl hdeg

end VizingFansAndAdjacencyLemma

end TruthMines.VizingEdgeCriticalGraphs
