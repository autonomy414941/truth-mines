import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Hypergraphs, De Bruijn–Erdős Duality, and Critically Order-Reduced Cores

Pure-kernel foundations and non-weakening reductions for the **Erdős–Faber–Lovász Conjecture**
(1972, Erdős Problem #19):

1. **Clique-Union vs. Linear-Hypergraph Duality**: Exact equivalence at every fixed order `n ≥ 1`
   between the 1972 clique-union vertex-coloring formulation (`CliqueUnionColorableAt n`) and
   `n`-edge-colorability of all linear hypergraphs on `n` vertices (`LinearHypergraph n`).
2. **De Bruijn–Erdős Linear-Space Theorem & Dual Clique Ceiling**: Positive-definite Gram-matrix
   rank proof over `ℚ` establishing both the dual line-graph clique bound `ω(L(H)) ≤ n` for every
   linear hypergraph on `Fin n` and the primal De Bruijn–Erdős inequality `n ≤ |E(H)|` for every
   non-collinear linear space on `Fin n`.
3. **Strengthened Critically `n`-Reduced Linear-Space Core**: Any minimal non-`n`-colorable edge
   core `C` on `Fin n` has minimum line-graph degree at least `n`, forcing:
   - `2 ≤ |e| ≤ n - 2` for every core edge `e ∈ C` (`n ≥ 4`), excluding `(n - 1)`- and `n`-edges;
   - `n + 3 ≤ |C|` for every `n ≥ 3` via De Bruijn–Erdős plus two-pair complement matching;
   - exact equivalence of `CliqueUnionColorableAt n` with `n`-edge-colorability of critically
     `n`-reduced linear spaces (`IsCriticallyOrderReduced`), formalizing the critical-subgraph
     reduction of Kirchweger, Peitl, and Szeider (*SAT 2023*, §3.4 & Corollary 10) augmented with
     `|C| ≥ n + 3` and `|e| ≤ n - 2` (further sharpened to `|e| ≤ n - 4` and `n ≥ 7` in
     `CodimensionThreeColoringAndCoreRemainder.lean`), and yielding a pure combinatorial proof for
     `1 ≤ n ≤ 5`.
-/

namespace TruthMines.ErdosFaberLovasz

open scoped BigOperators

/-! ## Finite Injection Utility -/

/-- Any finite set `S` whose cardinality is at most that of `T` admits an injective map into `T`. -/
theorem exists_injOn_finset_of_card_le {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (S : Finset α) (T : Finset β) (hle : S.card ≤ T.card) :
    ∃ f : α → β, (∀ x ∈ S, f x ∈ T) ∧ Set.InjOn f (S : Set α) := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hle
    have hTpos : 0 < T.card := Nat.lt_of_lt_of_le (Nat.zero_lt_succ s.card) hle
    rcases Finset.card_pos.mp hTpos with ⟨b, hb⟩
    have hsle : s.card ≤ (T.erase b).card := by
      rw [Finset.card_erase_of_mem hb]
      omega
    rcases ih (T.erase b) hsle with ⟨g, hgT, hgInj⟩
    refine ⟨fun x => if x = a then b else g x, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · simp [hb]
      · have hxa : x ≠ a := fun hEq => ha (hEq ▸ hxs)
        simp only [hxa, ↓reduceIte]
        exact Finset.mem_of_mem_erase (hgT x hxs)
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxa_eq | hxs <;>
        rcases Finset.mem_insert.mp hy with hya_eq | hys
      · rw [hxa_eq, hya_eq]
      · have hya : y ≠ a := fun hEq => ha (hEq ▸ hys)
        simp only [hxa_eq, ↓reduceIte, hya] at hxy
        exact False.elim ((Finset.ne_of_mem_erase (hgT y hys)) hxy.symm)
      · have hxa : x ≠ a := fun hEq => ha (hEq ▸ hxs)
        simp only [hxa, hya_eq, ↓reduceIte] at hxy
        exact False.elim ((Finset.ne_of_mem_erase (hgT x hxs)) hxy)
      · have hxa : x ≠ a := fun hEq => ha (hEq ▸ hxs)
        have hya : y ≠ a := fun hEq => ha (hEq ▸ hys)
        simp only [hxa, hya, ↓reduceIte] at hxy
        exact hgInj hxs hys hxy

/-! ## Linear Hypergraphs, Linear Spaces, and Edge Colorings -/

/-- A finite simple **linear hypergraph** on vertex set `Fin n`: every hyperedge has cardinality at
least `2`, and any two distinct hyperedges share at most one vertex. -/
structure LinearHypergraph (n : ℕ) where
  edges : Finset (Finset (Fin n))
  card_ge_two : ∀ e ∈ edges, 2 ≤ e.card
  inter_card_le_one : ∀ e ∈ edges, ∀ f ∈ edges, e ≠ f → (e ∩ f).card ≤ 1

/-- Proper `k`-edge-coloring on a finite family `E` of subsets of `Fin n`: any two distinct
intersecting subsets receive distinct colors in `Fin k`. -/
def IsProperEdgeColoringOn {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ)
    (c : Finset (Fin n) → Fin k) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).Nonempty → c e ≠ c f

/-- Existence of a proper `k`-edge-coloring on an edge family `E`. -/
def IsEdgeColorableOn {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ c : Finset (Fin n) → Fin k, IsProperEdgeColoringOn E k c

/-- Intersecting neighbors of `e` inside an edge family `E`. -/
def edgeNeighborsIn {n : ℕ} (E : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  E.filter (fun f => f ≠ e ∧ (e ∩ f).Nonempty)

namespace LinearHypergraph

/-- Proper `k`-edge-coloring of a linear hypergraph `H`. -/
def IsProperEdgeColoring {n : ℕ} (H : LinearHypergraph n) (k : ℕ)
    (c : Finset (Fin n) → Fin k) : Prop :=
  IsProperEdgeColoringOn H.edges k c

/-- `k`-edge-colorability (`χ'(H) ≤ k`) of a linear hypergraph `H`. -/
def IsEdgeColorable {n : ℕ} (H : LinearHypergraph n) (k : ℕ) : Prop :=
  IsEdgeColorableOn H.edges k

/-- A linear hypergraph on `Fin n` is a **linear space** if every pair of distinct vertices lies in
an edge (which is then unique by linearity). -/
def IsLinearSpace {n : ℕ} (H : LinearHypergraph n) : Prop :=
  ∀ x y : Fin n, x ≠ y → ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e

/-- Line-graph neighborhood of an edge `e` in `H`. -/
def lineNeighbors {n : ℕ} (H : LinearHypergraph n) (e : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  edgeNeighborsIn H.edges e

/-- Line-graph degree `deg_{L(H)}(e)` of `e` in `H`. -/
def lineDegree {n : ℕ} (H : LinearHypergraph n) (e : Finset (Fin n)) : ℕ :=
  (H.lineNeighbors e).card

/-- Vertex degree `deg_H(x)`: the number of edges of `H` containing `x`. -/
def vertexDegree {n : ℕ} (H : LinearHypergraph n) (x : Fin n) : ℕ :=
  (H.edges.filter (fun e => x ∈ e)).card

/--Closed neighborhood span of a vertex `x` in `H`: `{x} ∪ ⋃_{e ∋ x} e`. -/
def closedVertexSpan {n : ℕ} (H : LinearHypergraph n) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => y = x ∨ ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e)

/-- The **Berge–Füredi span parameter** `ζ(H) = max_{x ∈ V} |{x} ∪ ⋃_{e ∋ x} e|` (returning `0`
only when `n = 0`). -/
def maxNeighborhoodSpan {n : ℕ} (H : LinearHypergraph n) : ℕ :=
  (Finset.univ.image (fun x : Fin n => (H.closedVertexSpan x).card)).sup id

/-- A linear hypergraph on `Fin n` is **critically order-reduced** if it is a linear space
containing a nonempty core `C ⊆ H.edges` in which every core edge meets at least `n` other core
edges and all edges outside `C` have cardinality `2`. -/
def IsCriticallyOrderReduced {n : ℕ} (H : LinearHypergraph n) : Prop :=
  H.IsLinearSpace ∧
    ∃ C : Finset (Finset (Fin n)),
      C ⊆ H.edges ∧
      C.Nonempty ∧
      (∀ e ∈ C, n ≤ (edgeNeighborsIn C e).card) ∧
      (∀ e ∈ H.edges, e ∉ C → e.card = 2)

theorem isEdgeColorable_mono {n k m : ℕ} {H : LinearHypergraph n}
    (hc : H.IsEdgeColorable k) (hkm : k ≤ m) : H.IsEdgeColorable m := by
  rcases hc with ⟨c, hc⟩
  let liftCol : Finset (Fin n) → Fin m :=
    fun e => ⟨(c e).val, Nat.lt_of_lt_of_le (c e).isLt hkm⟩
  refine ⟨liftCol, ?_⟩
  intro e he f hf hef hinter hEq
  have hv : (liftCol e).val = (liftCol f).val := congrArg Fin.val hEq
  exact hc e he f hf hef hinter (Fin.ext hv)

theorem maxNeighborhoodSpan_pos {n : ℕ} (hn : 1 ≤ n) (H : LinearHypergraph n) :
    1 ≤ H.maxNeighborhoodSpan := by
  let xBase : Fin n := ⟨0, hn⟩
  have hxBase : xBase ∈ H.closedVertexSpan xBase := by simp [closedVertexSpan]
  have hcard : 1 ≤ (H.closedVertexSpan xBase).card := Finset.card_pos.mpr ⟨xBase, hxBase⟩
  have hmem : (H.closedVertexSpan xBase).card ∈
      Finset.univ.image (fun x : Fin n => (H.closedVertexSpan x).card) :=
    Finset.mem_image.mpr ⟨xBase, Finset.mem_univ xBase, rfl⟩
  exact le_trans hcard (Finset.le_sup (f := id) hmem)

theorem maxNeighborhoodSpan_le_order {n : ℕ} (H : LinearHypergraph n) :
    H.maxNeighborhoodSpan ≤ n := by
  unfold maxNeighborhoodSpan
  apply Finset.sup_le
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩
  calc
    (H.closedVertexSpan x).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = n := Fintype.card_fin n

/-! ## Pair-Packing Identities and Vertex/Line-Graph Degree Ceilings -/

/-- Any two distinct edges of a linear hypergraph cover disjoint families of `2`-element vertex
subsets. -/
theorem disjoint_powersetCard_two {n : ℕ} (H : LinearHypergraph n)
    {e f : Finset (Fin n)} (he : e ∈ H.edges) (hf : f ∈ H.edges) (hef : e ≠ f) :
    Disjoint (e.powersetCard 2) (f.powersetCard 2) := by
  rw [Finset.disjoint_left]
  intro p hpe hpf
  rw [Finset.mem_powersetCard] at hpe hpf
  have hsub : p ⊆ e ∩ f := Finset.subset_inter hpe.1 hpf.1
  have hle : p.card ≤ (e ∩ f).card := Finset.card_le_card hsub
  have hinter : (e ∩ f).card ≤ 1 := H.inter_card_le_one e he f hf hef
  omega

/-- Pair-packing inequality: `∑_{e ∈ E(H)} C(|e|, 2) ≤ C(n, 2)` for every linear hypergraph on
`Fin n`. -/
theorem sum_choose_two_le {n : ℕ} (H : LinearHypergraph n) :
    (∑ e ∈ H.edges, e.card.choose 2) ≤ n.choose 2 := by
  have hdisj : (H.edges : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.powersetCard 2) := by
    intro e he f hf hef
    exact H.disjoint_powersetCard_two he hf hef
  have hsub : H.edges.biUnion (fun e => e.powersetCard 2) ⊆
      (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨e, _, hpe⟩
    rw [Finset.mem_powersetCard] at hpe ⊢
    exact ⟨Finset.subset_univ p, hpe.2⟩
  calc
    (∑ e ∈ H.edges, e.card.choose 2)
      = ∑ e ∈ H.edges, (e.powersetCard 2).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_powersetCard]
    _ = (H.edges.biUnion (fun e => e.powersetCard 2)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := Finset.card_le_card hsub
    _ = n.choose 2 := by simp [Finset.card_powersetCard]

/-- Exact pair-partition identity for linear spaces: `∑_{e ∈ E(H)} C(|e|, 2) = C(n, 2)`. -/
theorem sum_choose_two_eq_of_isLinearSpace {n : ℕ} (H : LinearHypergraph n)
    (hls : H.IsLinearSpace) :
    (∑ e ∈ H.edges, e.card.choose 2) = n.choose 2 := by
  have hdisj : (H.edges : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.powersetCard 2) := by
    intro e he f hf hef
    exact H.disjoint_powersetCard_two he hf hef
  have heq : H.edges.biUnion (fun e => e.powersetCard 2) =
      (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨e, _, _, hcard⟩
      exact hcard
    · intro hcard
      rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
      rcases hls x y hxy with ⟨e, he, hxe, hye⟩
      refine ⟨e, he, ?_, Finset.card_pair hxy⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hxe
      · rw [Finset.mem_singleton.mp hz']
        exact hye
  calc
    (∑ e ∈ H.edges, e.card.choose 2)
      = ∑ e ∈ H.edges, (e.powersetCard 2).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_powersetCard]
    _ = (H.edges.biUnion (fun e => e.powersetCard 2)).card :=
          (Finset.card_biUnion hdisj).symm
    _ = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by rw [heq]
    _ = n.choose 2 := by simp [Finset.card_powersetCard]

/-- Subset pair-packing bound for any subcollection `S ⊆ H.edges`. -/
theorem sum_choose_two_subset_le {n : ℕ} (H : LinearHypergraph n)
    {S : Finset (Finset (Fin n))} (hS : S ⊆ H.edges) :
    (∑ e ∈ S, e.card.choose 2) ≤ n.choose 2 := by
  calc
    (∑ e ∈ S, e.card.choose 2) ≤ ∑ e ∈ H.edges, e.card.choose 2 :=
      Finset.sum_le_sum_of_subset hS
    _ ≤ n.choose 2 := H.sum_choose_two_le

/-- Every linear hypergraph on `Fin n` has at most `C(n, 2)` edges. -/
theorem edges_card_le_choose_two {n : ℕ} (H : LinearHypergraph n) :
    H.edges.card ≤ n.choose 2 := by
  calc
    H.edges.card = ∑ _e ∈ H.edges, 1 := by simp
    _ ≤ ∑ e ∈ H.edges, e.card.choose 2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have hge : 2 ≤ e.card := H.card_ge_two e he
      exact Nat.choose_pos hge
    _ ≤ n.choose 2 := H.sum_choose_two_le

/-- At any fixed vertex `x`, the exteriors `e \ {x}` of incident edges `e ∋ x` are pairwise
disjoint subsets of `Fin n \ {x}`, forcing `∑_{e ∋ x} (|e| - 1) ≤ n - 1`. -/
theorem vertex_exterior_sum_le {n : ℕ} (H : LinearHypergraph n) (x : Fin n) :
    (∑ e ∈ H.edges.filter (fun e => x ∈ e), (e.card - 1)) ≤ n - 1 := by
  let inc := H.edges.filter (fun e => x ∈ e)
  have hdisj : (inc : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.erase x) := by
    intro e he f hf hef
    rw [Finset.mem_coe, Finset.mem_filter] at he hf
    change Disjoint (e.erase x) (f.erase x)
    rw [Finset.disjoint_left]
    intro y hye hyf
    have hyne : y ≠ x := Finset.ne_of_mem_erase hye
    have hsub : ({x, y} : Finset (Fin n)) ⊆ e ∩ f := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨he.2, hf.2⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hye, Finset.mem_of_mem_erase hyf⟩
    have htwo : 2 ≤ (e ∩ f).card := by
      rw [← Finset.card_pair hyne.symm]
      exact Finset.card_le_card hsub
    have hone : (e ∩ f).card ≤ 1 := H.inter_card_le_one e he.1 f hf.1 hef
    omega
  have hsub : inc.biUnion (fun e => e.erase x) ⊆ (Finset.univ : Finset (Fin n)).erase x := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨e, _, hye⟩
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hye, Finset.mem_univ y⟩
  calc
    (∑ e ∈ inc, (e.card - 1)) = ∑ e ∈ inc, (e.erase x).card := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2]
    _ = (inc.biUnion (fun e => e.erase x)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).erase x).card := Finset.card_le_card hsub
    _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ x)]

/-- Every vertex in a linear hypergraph on `Fin n` lies in at most `n - 1` edges. -/
theorem vertexDegree_le_pred {n : ℕ} (H : LinearHypergraph n) (x : Fin n) :
    H.vertexDegree x ≤ n - 1 := by
  calc
    H.vertexDegree x = ∑ _e ∈ H.edges.filter (fun e => x ∈ e), 1 := by simp [vertexDegree]
    _ ≤ ∑ e ∈ H.edges.filter (fun e => x ∈ e), (e.card - 1) := by
      refine Finset.sum_le_sum fun e he => ?_
      have hge : 2 ≤ e.card := H.card_ge_two e (Finset.mem_filter.mp he).1
      omega
    _ ≤ n - 1 := H.vertex_exterior_sum_le x

/-- At each vertex `x ∈ e`, the exteriors `f \ e` of all edges `f ≠ e` containing `x` are
nonempty and pairwise disjoint inside `Fin n \ e`. -/
theorem exterior_sum_at_vertex_of_edge_le {n : ℕ} (H : LinearHypergraph n)
    {e : Finset (Fin n)} (he : e ∈ H.edges) {x : Fin n} (hxe : x ∈ e) :
    (∑ f ∈ H.edges.filter (fun f => f ≠ e ∧ x ∈ f), (f.card - 1)) ≤ n - e.card := by
  let S := H.edges.filter (fun f => f ≠ e ∧ x ∈ f)
  have hcard_sdiff : ∀ f ∈ S, (f \ e).card = f.card - 1 := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hsub : e ∩ f = {x} := by
      have hxmem : x ∈ e ∩ f := Finset.mem_inter.mpr ⟨hxe, hf.2.2⟩
      have hle : (e ∩ f).card ≤ 1 := H.inter_card_le_one e he f hf.1 hf.2.1.symm
      have hpos : 0 < (e ∩ f).card := Finset.card_pos.mpr ⟨x, hxmem⟩
      have heq1 : (e ∩ f).card = 1 := by omega
      rcases Finset.card_eq_one.mp heq1 with ⟨z, hz⟩
      rw [hz] at hxmem ⊢
      rw [Finset.mem_singleton.mp hxmem]
    have hfe : e ∩ f = {x} := hsub
    calc
      (f \ e).card = f.card - (e ∩ f).card := Finset.card_sdiff
      _ = f.card - 1 := by rw [hfe, Finset.card_singleton]
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun f => f \ e) := by
    intro f hf g hg hfg
    rw [Finset.mem_coe, Finset.mem_filter] at hf hg
    change Disjoint (f \ e) (g \ e)
    rw [Finset.disjoint_left]
    intro y hyf hyg
    rw [Finset.mem_sdiff] at hyf hyg
    have hyx : y ≠ x := fun hEq => hyf.2 (hEq ▸ hxe)
    have hsub : ({x, y} : Finset (Fin n)) ⊆ f ∩ g := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨hf.2.2, hg.2.2⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_inter.mpr ⟨hyf.1, hyg.1⟩
    have htwo : 2 ≤ (f ∩ g).card := by
      rw [← Finset.card_pair hyx.symm]
      exact Finset.card_le_card hsub
    have hone : (f ∩ g).card ≤ 1 := H.inter_card_le_one f hf.1 g hg.1 hfg
    omega
  have hsub : S.biUnion (fun f => f \ e) ⊆ Finset.univ \ e := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨f, _, hyf⟩
    rw [Finset.mem_sdiff] at hyf ⊢
    exact ⟨Finset.mem_univ y, hyf.2⟩
  calc
    (∑ f ∈ S, (f.card - 1)) = ∑ f ∈ S, (f \ e).card :=
      Finset.sum_congr rfl fun f hf => (hcard_sdiff f hf).symm
    _ = (S.biUnion (fun f => f \ e)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ \ e).card := Finset.card_le_card hsub
    _ = n - e.card := by simp [Finset.card_sdiff]

/-- Exact line-graph degree ceiling: every edge `e ∈ E(H)` meets at most `|e| * (n - |e|)` other
edges of `H`. -/
theorem lineDegree_le_card_mul_compl {n : ℕ} (H : LinearHypergraph n)
    {e : Finset (Fin n)} (he : e ∈ H.edges) :
    H.lineDegree e ≤ e.card * (n - e.card) := by
  have hcov : H.lineNeighbors e ⊆
      e.biUnion (fun x => H.edges.filter (fun f => f ≠ e ∧ x ∈ f)) := by
    intro f hf
    simp only [lineNeighbors, edgeNeighborsIn, Finset.mem_filter] at hf
    rcases hf.2.2 with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact Finset.mem_biUnion.mpr ⟨x, hx.1, Finset.mem_filter.mpr ⟨hf.1, hf.2.1, hx.2⟩⟩
  calc
    H.lineDegree e ≤ (e.biUnion (fun x => H.edges.filter (fun f => f ≠ e ∧ x ∈ f))).card :=
      Finset.card_le_card hcov
    _ ≤ ∑ x ∈ e, (H.edges.filter (fun f => f ≠ e ∧ x ∈ f)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ e, (n - e.card) := by
      refine Finset.sum_le_sum fun x hxe => ?_
      calc
        (H.edges.filter (fun f => f ≠ e ∧ x ∈ f)).card
          = ∑ _f ∈ H.edges.filter (fun f => f ≠ e ∧ x ∈ f), 1 := by simp
        _ ≤ ∑ f ∈ H.edges.filter (fun f => f ≠ e ∧ x ∈ f), (f.card - 1) := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hge : 2 ≤ f.card := H.card_ge_two f (Finset.mem_filter.mp hf).1
          omega
        _ ≤ n - e.card := H.exterior_sum_at_vertex_of_edge_le he hxe
    _ = e.card * (n - e.card) := by simp

end LinearHypergraph

/-! ## The De Bruijn–Erdős Linear-Space Theorem and Dual Clique Ceiling -/

/-- **General Dual De Bruijn–Erdős Theorem**: over any finite ground type `α`, a family `F` of
subsets of cardinality at least `2` whose distinct members pairwise intersect in a single element
satisfies `|F| ≤ |α|`. Proven via a positive-definite incidence Gram-form rank injection over `ℚ`. -/
theorem pairwise_inter_eq_one_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α))
    (hge : ∀ e ∈ F, 2 ≤ e.card)
    (hinter : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card = 1) :
    F.card ≤ Fintype.card α := by
  let L : ({e // e ∈ F} → ℚ) →ₗ[ℚ] (α → ℚ) :=
    { toFun := fun w x => ∑ e : {e // e ∈ F}, if x ∈ e.1 then w e else 0
      map_add' := fun u v => by
        funext x
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      map_smul' := fun r u => by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring }
  have hinj : Function.Injective L := by
    intro u v huv
    have hw : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
    suffices hzero : u - v = 0 by exact sub_eq_zero.mp hzero
    set w := u - v
    have hsum_sq_zero : (∑ x : α, L w x * L w x) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : L w x = 0 := congrFun hw x
      simp [hx]
    have hgram :
        (∑ x : α, L w x * L w x) =
          (∑ e : {e // e ∈ F}, w e) * (∑ f : {e // e ∈ F}, w f) +
            ∑ e : {e // e ∈ F}, ((e.1.card : ℚ) - 1) * (w e * w e) := by
      have hstep :
          (∑ x : α, L w x * L w x) =
            ∑ e : {e // e ∈ F}, ∑ f : {e // e ∈ F},
              w e * w f * ((e.1 ∩ f.1).card : ℚ) := by
        calc
          (∑ x : α, L w x * L w x)
            = ∑ x : α, ∑ e : {e // e ∈ F}, ∑ f : {e // e ∈ F},
                (if x ∈ e.1 then w e else 0) * (if x ∈ f.1 then w f else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.mul_sum]
          _ = ∑ e : {e // e ∈ F}, ∑ x : α, ∑ f : {e // e ∈ F},
                (if x ∈ e.1 then w e else 0) * (if x ∈ f.1 then w f else 0) :=
              Finset.sum_comm
          _ = ∑ e : {e // e ∈ F}, ∑ f : {e // e ∈ F}, ∑ x : α,
                (if x ∈ e.1 then w e else 0) * (if x ∈ f.1 then w f else 0) := by
              refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
          _ = ∑ e : {e // e ∈ F}, ∑ f : {e // e ∈ F},
                w e * w f * ((e.1 ∩ f.1).card : ℚ) := by
              refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
              have hfilter :
                  (∑ x : α, (if x ∈ e.1 then w e else 0) * (if x ∈ f.1 then w f else 0)) =
                    ∑ x ∈ e.1 ∩ f.1, w e * w f := by
                have hite :
                    (∑ x : α, (if x ∈ e.1 then w e else 0) * (if x ∈ f.1 then w f else 0)) =
                      ∑ x : α, (if x ∈ e.1 ∩ f.1 then w e * w f else 0) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hxe : x ∈ e.1 <;> by_cases hxf : x ∈ f.1 <;> simp [hxe, hxf]
                rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
              rw [hfilter, Finset.sum_const, nsmul_eq_mul]
              ring
      have hcard_split :
          ∀ (e f : {e // e ∈ F}),
            ((e.1 ∩ f.1).card : ℚ) =
              1 + if e = f then ((e.1.card : ℚ) - 1) else 0 := by
        intro e f
        by_cases hef : e = f
        · subst hef
          simp
        · have hne : e.1 ≠ f.1 := fun hval => hef (Subtype.ext hval)
          have h1 : (e.1 ∩ f.1).card = 1 := hinter e.1 e.2 f.1 f.2 hne
          simp [hef, h1]
      rw [hstep]
      have hsplit :
          (∑ e : {e // e ∈ F}, ∑ f : {e // e ∈ F}, w e * w f * ((e.1 ∩ f.1).card : ℚ)) =
            (∑ e : {e // e ∈ F}, ∑ f : {e // e ∈ F}, w e * w f) +
              ∑ e : {e // e ∈ F}, ∑ f : {e // e ∈ F},
                (if e = f then ((e.1.card : ℚ) - 1) * (w e * w f) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [hcard_split e f]
        split_ifs <;> ring
      rw [hsplit]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
      · refine Finset.sum_congr rfl fun e _ => ?_
        simp
    rw [hgram] at hsum_sq_zero
    have hsq_nonneg : 0 ≤ (∑ e : {e // e ∈ F}, w e) * (∑ f : {e // e ∈ F}, w f) :=
      mul_self_nonneg _
    have hterm_nonneg :
        ∀ e ∈ (Finset.univ : Finset {e // e ∈ F}),
          0 ≤ ((e.1.card : ℚ) - 1) * (w e * w e) := by
      intro e _
      have hge2 : (2 : ℚ) ≤ (e.1.card : ℚ) := by exact_mod_cast hge e.1 e.2
      exact mul_nonneg (by linarith) (mul_self_nonneg _)
    have hdiag_nonneg :
        0 ≤ ∑ e : {e // e ∈ F}, ((e.1.card : ℚ) - 1) * (w e * w e) :=
      Finset.sum_nonneg hterm_nonneg
    have hdiag_zero :
        (∑ e : {e // e ∈ F}, ((e.1.card : ℚ) - 1) * (w e * w e)) = 0 := by
      linarith
    have hall_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiag_zero
    funext e
    have hez := hall_zero e (Finset.mem_univ e)
    have hge2 : (2 : ℚ) ≤ (e.1.card : ℚ) := by exact_mod_cast hge e.1 e.2
    have hpos : (e.1.card : ℚ) - 1 ≠ 0 := by linarith
    have hwsq : w e * w e = 0 := (mul_eq_zero.mp hez).resolve_left hpos
    exact mul_self_eq_zero.mp hwsq
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at hrank
  exact hrank

namespace LinearHypergraph

/-- **Dual De Bruijn–Erdős Clique Ceiling (`ω(L(H)) ≤ n`)**: every pairwise-intersecting subcollection
of edges in a linear hypergraph on `Fin n` has cardinality at most `n`. -/
theorem lineClique_card_le {n : ℕ} (H : LinearHypergraph n)
    {K : Finset (Finset (Fin n))} (hK : K ⊆ H.edges)
    (hclique : ∀ e ∈ K, ∀ f ∈ K, e ≠ f → (e ∩ f).Nonempty) :
    K.card ≤ n := by
  have hge : ∀ e ∈ K, 2 ≤ e.card := fun e he => H.card_ge_two e (hK he)
  have hinter : ∀ e ∈ K, ∀ f ∈ K, e ≠ f → (e ∩ f).card = 1 := by
    intro e he f hf hef
    have hle : (e ∩ f).card ≤ 1 := H.inter_card_le_one e (hK he) f (hK hf) hef
    have hpos : 0 < (e ∩ f).card := Finset.card_pos.mpr (hclique e he f hf hef)
    omega
  simpa [Fintype.card_fin] using pairwise_inter_eq_one_card_le K hge hinter

/-- **Primal De Bruijn–Erdős Linear-Space Theorem (1948)**: every linear space on `Fin n` (`2 ≤ n`)
in which no single edge contains all `n` vertices has at least `n` edges (`n ≤ |E(H)|`). -/
theorem card_le_edges_card_of_isLinearSpace {n : ℕ} (H : LinearHypergraph n)
    (hn : 2 ≤ n) (hls : H.IsLinearSpace) (hproper : ∀ e ∈ H.edges, e.card < n) :
    n ≤ H.edges.card := by
  let inc : Fin n → Finset {e // e ∈ H.edges} :=
    fun x => Finset.univ.filter (fun e => x ∈ e.1)
  have hinc_inter : ∀ x y : Fin n, x ≠ y → (inc x ∩ inc y).card = 1 := by
    intro x y hxy
    rcases hls x y hxy with ⟨e, he, hxe, hye⟩
    have heq : inc x ∩ inc y = {⟨e, he⟩} := by
      ext f
      simp only [inc, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hxf, hyf⟩
        by_contra hne
        have hne' : f.1 ≠ e := fun hval => hne (Subtype.ext hval)
        have hsub : ({x, y} : Finset (Fin n)) ⊆ f.1 ∩ e := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_inter.mpr ⟨hxf, hxe⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_inter.mpr ⟨hyf, hye⟩
        have htwo : 2 ≤ (f.1 ∩ e).card := by
          rw [← Finset.card_pair hxy]
          exact Finset.card_le_card hsub
        have hone : (f.1 ∩ e).card ≤ 1 := H.inter_card_le_one f.1 f.2 e he hne'
        omega
      · rintro rfl
        exact ⟨hxe, hye⟩
    rw [heq, Finset.card_singleton]
  have hinc_ge_two : ∀ x : Fin n, 2 ≤ (inc x).card := by
    intro x
    let y : Fin n := if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hxy : x ≠ y := by
      intro hEq
      have hv : x.val = y.val := congrArg Fin.val hEq
      by_cases hx0 : x.val = 0 <;> simp [y, hx0] at hv
    rcases hls x y hxy with ⟨e, he, hxe, _⟩
    have hlt : e.card < (Finset.univ : Finset (Fin n)).card := by
      simpa [Fintype.card_fin] using hproper e he
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨z, _, hze⟩
    have hxz : x ≠ z := fun hEq => hze (hEq ▸ hxe)
    rcases hls x z hxz with ⟨f, hf, hxf, hzf⟩
    have hef : (⟨e, he⟩ : {e // e ∈ H.edges}) ≠ ⟨f, hf⟩ := by
      intro hEq
      have hv : e = f := congrArg Subtype.val hEq
      exact hze (hv ▸ hzf)
    have hsub : ({⟨e, he⟩, ⟨f, hf⟩} : Finset {e // e ∈ H.edges}) ⊆ inc x := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · simp [inc, hxe]
      · rw [Finset.mem_singleton.mp hg']
        simp [inc, hxf]
    rw [← Finset.card_pair hef]
    exact Finset.card_le_card hsub
  have hinj : Function.Injective inc := by
    intro x y hEq
    by_contra hne
    have h1 := hinc_inter x y hne
    have h2 := hinc_ge_two x
    rw [← hEq, Finset.inter_self] at h1
    omega
  let F := (Finset.univ : Finset (Fin n)).image inc
  have hFge : ∀ s ∈ F, 2 ≤ s.card := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact hinc_ge_two x
  have hFinter : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → (s ∩ t).card = 1 := by
    intro s hs t ht hst
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨y, _, rfl⟩
    have hxy : x ≠ y := fun hEq => hst (hEq ▸ rfl)
    exact hinc_inter x y hxy
  have hle := pairwise_inter_eq_one_card_le F hFge hFinter
  simpa [F, Finset.card_image_of_injective _ hinj] using hle

end LinearHypergraph

/-! ## Linear-Space Completion and Critically Order-Reduced Cores -/

/-- Uncovered `2`-element vertex pairs of `Fin n` with respect to an edge family `E`. -/
def uncoveredPairs {n : ℕ} (E : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 2).filter (fun p => ¬ ∃ e ∈ E, p ⊆ e)

/-- Canonical linear-space completion of a linear edge family `E` on `Fin n`: adds `{x, y}` for
every pair of distinct vertices not already contained in an edge of `E`. -/
def linearSpaceCompletionOfEdges {n : ℕ} (E : Finset (Finset (Fin n)))
    (hge : ∀ e ∈ E, 2 ≤ e.card)
    (hinter : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) :
    LinearHypergraph n where
  edges := E ∪ uncoveredPairs E
  card_ge_two := by
    intro e he
    rcases Finset.mem_union.mp he with heE | heU
    · exact hge e heE
    · simp only [uncoveredPairs, Finset.mem_filter, Finset.mem_powersetCard] at heU
      omega
  inter_card_le_one := by
    intro e he f hf hef
    rcases Finset.mem_union.mp he with heE | heU <;>
      rcases Finset.mem_union.mp hf with hfE | hfU
    · exact hinter e heE f hfE hef
    · simp only [uncoveredPairs, Finset.mem_filter, Finset.mem_powersetCard] at hfU
      by_contra hgt
      have hge2 : 2 ≤ (e ∩ f).card := by omega
      have hsub : f ⊆ e := by
        have hEq : e ∩ f = f :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hfU.1.2]; exact hge2)
        intro z hzf
        rw [← hEq] at hzf
        exact (Finset.mem_inter.mp hzf).1
      exact hfU.2 ⟨e, heE, hsub⟩
    · simp only [uncoveredPairs, Finset.mem_filter, Finset.mem_powersetCard] at heU
      by_contra hgt
      have hge2 : 2 ≤ (e ∩ f).card := by omega
      have hEq : e ∩ f = e :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heU.1.2]; exact hge2)
      have hsub : e ⊆ f := by
        intro z hze
        rw [← hEq] at hze
        exact (Finset.mem_inter.mp hze).2
      exact heU.2 ⟨f, hfE, hsub⟩
    · simp only [uncoveredPairs, Finset.mem_filter, Finset.mem_powersetCard] at heU hfU
      by_contra hgt
      have hge2 : 2 ≤ (e ∩ f).card := by omega
      have hEqL : e ∩ f = e :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heU.1.2]; exact hge2)
      have hEqR : e ∩ f = f :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hfU.1.2]; exact hge2)
      exact hef (hEqL.symm.trans hEqR)

theorem subset_linearSpaceCompletionOfEdges {n : ℕ} (E : Finset (Finset (Fin n)))
    (hge : ∀ e ∈ E, 2 ≤ e.card)
    (hinter : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) :
    E ⊆ (linearSpaceCompletionOfEdges E hge hinter).edges :=
  Finset.subset_union_left

theorem isLinearSpace_linearSpaceCompletionOfEdges {n : ℕ} (E : Finset (Finset (Fin n)))
    (hge : ∀ e ∈ E, 2 ≤ e.card)
    (hinter : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) :
    (linearSpaceCompletionOfEdges E hge hinter).IsLinearSpace := by
  intro x y hxy
  by_cases hcov : ∃ e ∈ E, ({x, y} : Finset (Fin n)) ⊆ e
  · rcases hcov with ⟨e, heE, hsub⟩
    exact ⟨e, Finset.mem_union_left _ heE,
      hsub (Finset.mem_insert_self x {y}),
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
  · refine ⟨{x, y}, Finset.mem_union_right _ ?_, Finset.mem_insert_self x {y},
      Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
    simp only [uncoveredPairs, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, Finset.card_pair hxy⟩, hcov⟩

theorem card_eq_two_of_notMem_linearSpaceCompletionOfEdges {n : ℕ}
    (E : Finset (Finset (Fin n)))
    (hge : ∀ e ∈ E, 2 ≤ e.card)
    (hinter : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {e : Finset (Fin n)} (he : e ∈ (linearSpaceCompletionOfEdges E hge hinter).edges)
    (hnot : e ∉ E) : e.card = 2 := by
  rcases Finset.mem_union.mp he with heE | heU
  · exact False.elim (hnot heE)
  · simp only [uncoveredPairs, Finset.mem_filter, Finset.mem_powersetCard] at heU
    exact heU.1.2

theorem isEdgeColorableOn_mono_subset {n k : ℕ}
    {C E : Finset (Finset (Fin n))} (hsub : C ⊆ E)
    (hc : IsEdgeColorableOn E k) : IsEdgeColorableOn C k := by
  rcases hc with ⟨c, hc⟩
  exact ⟨c, fun e he f hf hef hinter => hc e (hsub he) f (hsub hf) hef hinter⟩

/-- Every non-`k`-colorable finite edge family `E` (`1 ≤ k`) contains a minimal non-`k`-colorable
core `C ⊆ E` in which every edge `e ∈ C` meets at least `k` other edges of `C`. -/
theorem exists_minimal_nonColorable_core {n k : ℕ} (hk : 1 ≤ k)
    (E : Finset (Finset (Fin n))) (hnot : ¬ IsEdgeColorableOn E k) :
    ∃ C : Finset (Finset (Fin n)),
      C ⊆ E ∧
      C.Nonempty ∧
      ¬ IsEdgeColorableOn C k ∧
      ∀ e ∈ C, k ≤ (edgeNeighborsIn C e).card := by
  have hex : ∀ m : ℕ, ∀ S : Finset (Finset (Fin n)), S.card ≤ m → ¬ IsEdgeColorableOn S k →
      ∃ C : Finset (Finset (Fin n)),
        C ⊆ S ∧ C.Nonempty ∧ ¬ IsEdgeColorableOn C k ∧
        ∀ e ∈ C, k ≤ (edgeNeighborsIn C e).card := by
    intro m
    induction m with
    | zero =>
      intro S hcard hnotS
      have hEmpty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hEmpty
      exfalso
      apply hnotS
      exact ⟨fun _ => ⟨0, hk⟩, by simp [IsProperEdgeColoringOn]⟩
    | succ m ih =>
      intro S hcard hnotS
      by_cases hmin : ∀ e ∈ S, k ≤ (edgeNeighborsIn S e).card
      · have hne : S.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          subst hemp
          exact hnotS ⟨fun _ => ⟨0, hk⟩, by simp [IsProperEdgeColoringOn]⟩
        exact ⟨S, Finset.Subset.rfl, hne, hnotS, hmin⟩
      · push Not at hmin
        rcases hmin with ⟨e, heS, hdeg_lt⟩
        have hnot_erase : ¬ IsEdgeColorableOn (S.erase e) k := by
          rintro ⟨c, hc⟩
          apply hnotS
          let usedColors : Finset (Fin k) := (edgeNeighborsIn S e).image c
          have hused_lt : usedColors.card < (Finset.univ : Finset (Fin k)).card := by
            calc
              usedColors.card ≤ (edgeNeighborsIn S e).card := Finset.card_image_le
              _ < k := hdeg_lt
              _ = (Finset.univ : Finset (Fin k)).card := by simp
          rcases Finset.exists_mem_notMem_of_card_lt_card hused_lt with ⟨colE, _, hnotUsed⟩
          refine ⟨fun f => if f = e then colE else c f, ?_⟩
          intro u hu v hv huv hinter
          by_cases hue : u = e
          · subst hue
            have hve : v ≠ u := huv.symm
            have hvNbr : v ∈ edgeNeighborsIn S u :=
              Finset.mem_filter.mpr ⟨hv, hve, hinter⟩
            simp only [↓reduceIte, hve]
            intro hEq
            exact hnotUsed (hEq ▸ Finset.mem_image_of_mem c hvNbr)
          · by_cases hve : v = e
            · subst hve
              have huNbr : u ∈ edgeNeighborsIn S v :=
                Finset.mem_filter.mpr ⟨hu, hue, by rwa [Finset.inter_comm]⟩
              simp only [hue, ↓reduceIte]
              intro hEq
              exact hnotUsed (hEq.symm ▸ Finset.mem_image_of_mem c huNbr)
            · simp only [hue, hve, ↓reduceIte]
              exact hc u (Finset.mem_erase.mpr ⟨hue, hu⟩) v (Finset.mem_erase.mpr ⟨hve, hv⟩)
                huv hinter
        have herase_card : (S.erase e).card ≤ m := by
          rw [Finset.card_erase_of_mem heS]
          omega
        rcases ih (S.erase e) herase_card hnot_erase with ⟨C, hCS, hCne, hCnot, hCdeg⟩
        exact ⟨C, Finset.Subset.trans hCS (Finset.erase_subset e S), hCne, hCnot, hCdeg⟩
  exact hex E.card E le_rfl hnot

/-- **Critical-Core Edge-Cardinality Ceiling**: in any subcollection `C ⊆ E(H)` (`4 ≤ n`) where
every edge `e ∈ C` meets at least `n` other edges of `C`, every edge satisfies `2 ≤ |e| ≤ n - 2`
(in particular, `C` contains neither `(n - 1)`-edges nor `n`-edges). -/
theorem critical_core_edge_card_bounds {n : ℕ} (hn : 4 ≤ n) (H : LinearHypergraph n)
    {C : Finset (Finset (Fin n))} (hC : C ⊆ H.edges)
    (hdeg : ∀ e ∈ C, n ≤ (edgeNeighborsIn C e).card)
    {e : Finset (Fin n)} (heC : e ∈ C) :
    2 ≤ e.card ∧ e.card ≤ n - 2 := by
  have heH : e ∈ H.edges := hC heC
  have hge2 : 2 ≤ e.card := H.card_ge_two e heH
  have hsub : edgeNeighborsIn C e ⊆ H.lineNeighbors e := by
    intro f hf
    simp only [edgeNeighborsIn, LinearHypergraph.lineNeighbors, Finset.mem_filter] at hf ⊢
    exact ⟨hC hf.1, hf.2⟩
  have hprod : n ≤ e.card * (n - e.card) := by
    calc
      n ≤ (edgeNeighborsIn C e).card := hdeg e heC
      _ ≤ H.lineDegree e := Finset.card_le_card hsub
      _ ≤ e.card * (n - e.card) := H.lineDegree_le_card_mul_compl heH
  refine ⟨hge2, ?_⟩
  by_contra hgt
  have hcases : e.card = n - 1 ∨ n ≤ e.card := by omega
  rcases hcases with hEq | hGe
  · rw [hEq] at hprod
    have hsub1 : n - (n - 1) = 1 := by omega
    rw [hsub1, Nat.mul_one] at hprod
    omega
  · have hsub0 : n - e.card = 0 := Nat.sub_eq_zero_of_le hGe
    rw [hsub0, Nat.mul_zero] at hprod
    omega

/-- **Critical-Core Cardinality Lower Bound (`|C| ≥ n + 3`)**: for `3 ≤ n`, every non-`n`-colorable
subcollection `C ⊆ E(H)` of minimum internal line-degree at least `n` has at least `n + 3` edges.
Combines the Dual De Bruijn–Erdős clique bound `ω(L(H)) ≤ n` with a two-pair complement-matching
`n`-coloring on `(n + 2)`-edge families. -/
theorem critical_core_card_ge_add_three {n : ℕ} (hn : 3 ≤ n) (H : LinearHypergraph n)
    {C : Finset (Finset (Fin n))} (hC : C ⊆ H.edges)
    (hnot : ¬ IsEdgeColorableOn C n)
    (hdeg : ∀ e ∈ C, n ≤ (edgeNeighborsIn C e).card) :
    n + 3 ≤ C.card := by
  have hne : C.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hnot ⟨fun _ => ⟨0, by omega⟩, by simp [IsProperEdgeColoringOn]⟩
  rcases hne with ⟨eBase, heBase⟩
  have hsub_erase : ∀ e ∈ C, edgeNeighborsIn C e ⊆ C.erase e := by
    intro e _ f hf
    rw [edgeNeighborsIn, Finset.mem_filter] at hf
    exact Finset.mem_erase.mpr ⟨hf.2.1, hf.1⟩
  have hge_succ : n + 1 ≤ C.card := by
    have h1 : n ≤ (C.erase eBase).card :=
      le_trans (hdeg eBase heBase) (Finset.card_le_card (hsub_erase eBase heBase))
    rw [Finset.card_erase_of_mem heBase] at h1
    omega
  have hne_succ : C.card ≠ n + 1 := by
    intro hcard1
    have hclique : ∀ e ∈ C, ∀ f ∈ C, e ≠ f → (e ∩ f).Nonempty := by
      intro e he f hf hef
      have heq_nbr : edgeNeighborsIn C e = C.erase e := by
        apply Finset.eq_of_subset_of_card_le (hsub_erase e he)
        rw [Finset.card_erase_of_mem he, hcard1]
        simpa using hdeg e he
      have hfmem : f ∈ edgeNeighborsIn C e := by
        rw [heq_nbr]
        exact Finset.mem_erase.mpr ⟨hef.symm, hf⟩
      rw [edgeNeighborsIn, Finset.mem_filter] at hfmem
      exact Finset.inter_comm e f ▸ hfmem.2.2
    have hle_n : C.card ≤ n := H.lineClique_card_le hC hclique
    omega
  have hne_add_two : C.card ≠ n + 2 := by
    intro hcard2
    let nonNbr : Finset (Fin n) → Finset (Finset (Fin n)) :=
      fun e => (C.erase e).filter (fun f => ¬ (e ∩ f).Nonempty)
    have hnonNbr_le_one : ∀ e ∈ C, (nonNbr e).card ≤ 1 := by
      intro e he
      have hpart : (edgeNeighborsIn C e).card + (nonNbr e).card = (C.erase e).card := by
        have heq_nbr : edgeNeighborsIn C e = (C.erase e).filter (fun f => (e ∩ f).Nonempty) := by
          ext f
          simp only [edgeNeighborsIn, Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [heq_nbr]
        exact Finset.card_filter_add_card_filter_not (s := C.erase e)
          (fun f => (e ∩ f).Nonempty)
      rw [Finset.card_erase_of_mem he, hcard2] at hpart
      have hd := hdeg e he
      omega
    have hex_disj_one : ∃ ea ∈ C, ∃ fa ∈ C, ea ≠ fa ∧ ¬ (ea ∩ fa).Nonempty := by
      by_contra hall
      push Not at hall
      have hle_n : C.card ≤ n := H.lineClique_card_le hC hall
      omega
    rcases hex_disj_one with ⟨ea, hea, fa, hfa, heafa, hdisjA⟩
    let Cprime := C.erase fa
    have hex_disj_two : ∃ eb ∈ Cprime, ∃ fb ∈ Cprime, eb ≠ fb ∧ ¬ (eb ∩ fb).Nonempty := by
      by_contra hall
      push Not at hall
      have hle_n : Cprime.card ≤ n :=
        H.lineClique_card_le (Finset.Subset.trans (Finset.erase_subset fa C) hC) hall
      have hcp : Cprime.card = n + 1 := by
        rw [Finset.card_erase_of_mem hfa, hcard2]
        omega
      omega
    rcases hex_disj_two with ⟨eb, hebP, fb, hfbP, hebfb, hdisjB⟩
    have hebC : eb ∈ C := Finset.mem_of_mem_erase hebP
    have hfbC : fb ∈ C := Finset.mem_of_mem_erase hfbP
    have heb_ne_fa : eb ≠ fa := Finset.ne_of_mem_erase hebP
    have hfb_ne_fa : fb ≠ fa := Finset.ne_of_mem_erase hfbP
    have hfa_nonNbr : fa ∈ nonNbr ea :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heafa.symm, hfa⟩, hdisjA⟩
    have heb_ne_ea : eb ≠ ea := by
      intro hEq
      subst hEq
      have hfb_nonNbr : fb ∈ nonNbr eb :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hebfb.symm, hfbC⟩, hdisjB⟩
      have hle1 := Finset.card_le_one.mp (hnonNbr_le_one eb hea)
      exact hfb_ne_fa (hle1 fb hfb_nonNbr fa hfa_nonNbr)
    have hfb_ne_ea : fb ≠ ea := by
      intro hEq
      subst hEq
      have heb_nonNbr : eb ∈ nonNbr fb :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hebfb, hebC⟩,
          by rwa [Finset.inter_comm]⟩
      have hle1 := Finset.card_le_one.mp (hnonNbr_le_one fb hea)
      exact heb_ne_fa (hle1 eb heb_nonNbr fa hfa_nonNbr)
    let R := (((C.erase ea).erase fa).erase eb).erase fb
    have hfa_mem1 : fa ∈ C.erase ea := Finset.mem_erase.mpr ⟨heafa.symm, hfa⟩
    have heb_mem2 : eb ∈ (C.erase ea).erase fa :=
      Finset.mem_erase.mpr ⟨heb_ne_fa, Finset.mem_erase.mpr ⟨heb_ne_ea, hebC⟩⟩
    have hfb_mem3 : fb ∈ ((C.erase ea).erase fa).erase eb :=
      Finset.mem_erase.mpr ⟨hebfb.symm,
        Finset.mem_erase.mpr ⟨hfb_ne_fa, Finset.mem_erase.mpr ⟨hfb_ne_ea, hfbC⟩⟩⟩
    have hRcard : R.card = n - 2 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem hfb_mem3, Finset.card_erase_of_mem heb_mem2,
        Finset.card_erase_of_mem hfa_mem1, Finset.card_erase_of_mem hea, hcard2]
      omega
    let colZero : Fin n := ⟨0, by omega⟩
    let colOne : Fin n := ⟨1, by omega⟩
    have hcolNe : colOne ≠ colZero := by
      intro hEq
      have hv := congrArg Fin.val hEq
      simp [colZero, colOne] at hv
    let palette := ((Finset.univ : Finset (Fin n)).erase colZero).erase colOne
    have hpalCard : palette.card = n - 2 := by
      dsimp [palette]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcolNe, Finset.mem_univ colOne⟩),
        Finset.card_erase_of_mem (Finset.mem_univ colZero)]
      simp
      omega
    have : Nonempty (Fin n) := ⟨colZero⟩
    rcases exists_injOn_finset_of_card_le R palette (by omega) with ⟨g, hgPal, hgInj⟩
    have hgNeZero : ∀ x ∈ R, g x ≠ colZero := by
      intro x hx
      have hmem := hgPal x hx
      exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem)
    have hgNeOne : ∀ x ∈ R, g x ≠ colOne := by
      intro x hx
      exact Finset.ne_of_mem_erase (hgPal x hx)
    apply hnot
    refine ⟨fun e => if e = ea ∨ e = fa then colZero
                     else if e = eb ∨ e = fb then colOne
                     else g e, ?_⟩
    intro u hu v hv huv hinter
    have hmemR : ∀ x ∈ C, ¬ (x = ea ∨ x = fa) → ¬ (x = eb ∨ x = fb) → x ∈ R := by
      intro x hx hnotA hnotB
      push Not at hnotA hnotB
      exact Finset.mem_erase.mpr ⟨hnotB.2, Finset.mem_erase.mpr ⟨hnotB.1,
        Finset.mem_erase.mpr ⟨hnotA.2, Finset.mem_erase.mpr ⟨hnotA.1, hx⟩⟩⟩⟩
    by_cases huA : u = ea ∨ u = fa <;> by_cases hvA : v = ea ∨ v = fa
    · exfalso
      rcases huA with rfl | rfl <;> rcases hvA with rfl | rfl
      · exact huv rfl
      · exact hdisjA hinter
      · exact hdisjA (Finset.inter_comm u v ▸ hinter)
      · exact huv rfl
    · simp only [huA, hvA, ↓reduceIte]
      by_cases hvB : v = eb ∨ v = fb
      · simp [hvB, hcolNe.symm]
      · simp [hvB, (hgNeZero v (hmemR v hv hvA hvB)).symm]
    · simp only [huA, hvA, ↓reduceIte]
      by_cases huB : u = eb ∨ u = fb
      · simp [huB, hcolNe]
      · simp [huB, hgNeZero u (hmemR u hu huA huB)]
    · simp only [huA, hvA, ↓reduceIte]
      by_cases huB : u = eb ∨ u = fb <;> by_cases hvB : v = eb ∨ v = fb
      · exfalso
        rcases huB with rfl | rfl <;> rcases hvB with rfl | rfl
        · exact huv rfl
        · exact hdisjB hinter
        · exact hdisjB (Finset.inter_comm u v ▸ hinter)
        · exact huv rfl
      · simp [huB, hvB, (hgNeOne v (hmemR v hv hvA hvB)).symm]
      · simp [huB, hvB, hgNeOne u (hmemR u hu huA huB)]
      · simp only [huB, hvB, ↓reduceIte]
        intro hEq
        exact huv (hgInj (hmemR u hu huA huB) (hmemR v hv hvA hvB) hEq)
  omega

/-! ## Four-Way Equivalence and Unconditional Verification for Small Orders -/

/-- **Original 1972 Clique-Union Formulation** at fixed order `n`: given `n` cliques on a finite
vertex set `Fin m`, each of size at most `n` and any two distinct cliques sharing at most one
vertex, their union admits a proper `n`-vertex-coloring. -/
def CliqueUnionColorableAt (n : ℕ) : Prop :=
  ∀ (m : ℕ) (cliques : Fin n → Finset (Fin m)),
    (∀ i : Fin n, (cliques i).card ≤ n) →
    (∀ i j : Fin n, i ≠ j → (cliques i ∩ cliques j).card ≤ 1) →
    ∃ col : Fin m → Fin n,
      ∀ i : Fin n, ∀ u ∈ cliques i, ∀ v ∈ cliques i, u ≠ v → col u ≠ col v

/-- Exact equivalence (`1 ≤ n`) between the 1972 clique-union vertex-coloring formulation and
`n`-edge-colorability of all linear hypergraphs on `Fin n`. -/
theorem cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable {n : ℕ} (hn : 1 ≤ n) :
    CliqueUnionColorableAt n ↔ ∀ H : LinearHypergraph n, H.IsEdgeColorable n := by
  constructor
  · intro hClique H
    by_cases hne : H.edges.Nonempty
    · have hpos : 0 < H.edges.card := Finset.card_pos.mpr hne
      have : Nonempty (Fin H.edges.card) := ⟨⟨0, hpos⟩⟩
      have hcard_le : H.edges.card ≤ (Finset.univ : Finset (Fin H.edges.card)).card := by simp
      rcases exists_injOn_finset_of_card_le H.edges Finset.univ hcard_le with ⟨idx, _, hidxInj⟩
      let cliques : Fin n → Finset (Fin H.edges.card) :=
        fun x => (H.edges.filter (fun e => x ∈ e)).image idx
      have hcl_card : ∀ x : Fin n, (cliques x).card ≤ n := by
        intro x
        calc
          (cliques x).card ≤ (H.edges.filter (fun e => x ∈ e)).card := Finset.card_image_le
          _ = H.vertexDegree x := rfl
          _ ≤ n - 1 := H.vertexDegree_le_pred x
          _ ≤ n := Nat.sub_le n 1
      have hcl_inter : ∀ x y : Fin n, x ≠ y → (cliques x ∩ cliques y).card ≤ 1 := by
        intro x y hxy
        apply Finset.card_le_one.mpr
        intro a ha b hb
        rw [Finset.mem_inter] at ha hb
        rcases Finset.mem_image.mp ha.1 with ⟨ea, hea1, rfl⟩
        rcases Finset.mem_image.mp ha.2 with ⟨ea', hea2, heaEq⟩
        rw [Finset.mem_filter] at hea1 hea2
        have hea_same : ea' = ea := hidxInj hea2.1 hea1.1 heaEq
        rw [hea_same] at hea2
        rcases Finset.mem_image.mp hb.1 with ⟨eb, heb1, rfl⟩
        rcases Finset.mem_image.mp hb.2 with ⟨eb', heb2, hebEq⟩
        rw [Finset.mem_filter] at heb1 heb2
        have heb_same : eb' = eb := hidxInj heb2.1 heb1.1 hebEq
        rw [heb_same] at heb2
        by_contra hneIdx
        have hneEdge : ea ≠ eb := fun hEq => hneIdx (hEq ▸ rfl)
        have hsub : ({x, y} : Finset (Fin n)) ⊆ ea ∩ eb := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_inter.mpr ⟨hea1.2, heb1.2⟩
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_inter.mpr ⟨hea2.2, heb2.2⟩
        have htwo : 2 ≤ (ea ∩ eb).card := by
          rw [← Finset.card_pair hxy]
          exact Finset.card_le_card hsub
        have hone : (ea ∩ eb).card ≤ 1 := H.inter_card_le_one ea hea1.1 eb heb1.1 hneEdge
        omega
      rcases hClique H.edges.card cliques hcl_card hcl_inter with ⟨col, hcol⟩
      refine ⟨fun e => col (idx e), ?_⟩
      intro e he f hf hef hinter
      rcases hinter with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      have heCl : idx e ∈ cliques x :=
        Finset.mem_image_of_mem idx (Finset.mem_filter.mpr ⟨he, hx.1⟩)
      have hfCl : idx f ∈ cliques x :=
        Finset.mem_image_of_mem idx (Finset.mem_filter.mpr ⟨hf, hx.2⟩)
      have hidxNe : idx e ≠ idx f := fun hEq => hef (hidxInj he hf hEq)
      exact hcol x (idx e) heCl (idx f) hfCl hidxNe
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨fun _ => ⟨0, hn⟩, by simp [IsProperEdgeColoringOn, hne]⟩
  · intro hHyp m cliques hcl_card hcl_inter
    let inc : Fin m → Finset (Fin n) :=
      fun u => Finset.univ.filter (fun i => u ∈ cliques i)
    let sharedVerts : Finset (Fin m) :=
      Finset.univ.filter (fun u => 2 ≤ (inc u).card)
    have hinc_inter : ∀ u v : Fin m, u ≠ v → (inc u ∩ inc v).card ≤ 1 := by
      intro u v huv
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hij
      simp only [inc, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hsub : ({u, v} : Finset (Fin m)) ⊆ cliques i ∩ cliques j := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_inter.mpr ⟨hi.1, hj.1⟩
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_inter.mpr ⟨hi.2, hj.2⟩
      have htwo : 2 ≤ (cliques i ∩ cliques j).card := by
        rw [← Finset.card_pair huv]
        exact Finset.card_le_card hsub
      have hone : (cliques i ∩ cliques j).card ≤ 1 := hcl_inter i j hij
      omega
    have hinc_inj : Set.InjOn inc (sharedVerts : Set (Fin m)) := by
      intro u hu v hv hEq
      by_contra huv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      have hle1 := hinc_inter u v huv
      rw [hEq, Finset.inter_self] at hle1
      have hge2 := hv.2
      omega
    let H : LinearHypergraph n :=
      { edges := sharedVerts.image inc
        card_ge_two := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp hu).2
        inter_card_le_one := by
          intro e he f hf hef
          rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩
          rcases Finset.mem_image.mp hf with ⟨v, _, rfl⟩
          have huv : u ≠ v := fun hEq => hef (hEq ▸ rfl)
          exact hinc_inter u v huv }
    rcases hHyp H with ⟨c, hc⟩
    let sharedIn : Fin n → Finset (Fin m) :=
      fun i => (cliques i).filter (fun u => 2 ≤ (inc u).card)
    let privIn : Fin n → Finset (Fin m) :=
      fun i => (cliques i).filter (fun u => ¬ 2 ≤ (inc u).card)
    let usedColors : Fin n → Finset (Fin n) :=
      fun i => (sharedIn i).image (fun u => c (inc u))
    have hc_inj_shared : ∀ i : Fin n,
        Set.InjOn (fun u => c (inc u)) (sharedIn i : Set (Fin m)) := by
      intro i u hu v hv hEq
      by_contra huv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      have huS : u ∈ sharedVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.2⟩
      have hvS : v ∈ sharedVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.2⟩
      have hneInc : inc u ≠ inc v := fun hInc => huv (hinc_inj huS hvS hInc)
      have hiInter : (inc u ∩ inc v).Nonempty :=
        ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv.1⟩⟩⟩
      exact hc (inc u) (Finset.mem_image_of_mem inc huS)
        (inc v) (Finset.mem_image_of_mem inc hvS) hneInc hiInter hEq
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hex_priv : ∀ i : Fin n,
        ∃ gi : Fin m → Fin n,
          (∀ u ∈ privIn i, gi u ∈ (Finset.univ : Finset (Fin n)) \ usedColors i) ∧
          Set.InjOn gi (privIn i : Set (Fin m)) := by
      intro i
      have hpart : (sharedIn i).card + (privIn i).card = (cliques i).card :=
        Finset.card_filter_add_card_filter_not (s := cliques i)
          (fun u => 2 ≤ (inc u).card)
      have hused_card : (usedColors i).card = (sharedIn i).card :=
        Finset.card_image_of_injOn (hc_inj_shared i)
      have hsdiff_card : ((Finset.univ : Finset (Fin n)) \ usedColors i).card =
          n - (usedColors i).card := by
        simp [Finset.card_sdiff]
      have hci := hcl_card i
      exact exists_injOn_finset_of_card_le (privIn i) (Finset.univ \ usedColors i) (by omega)
    choose g hg_mem hg_inj using hex_priv
    have hpriv_inc : ∀ i : Fin n, ∀ u ∈ privIn i, inc u = {i} := by
      intro i u hu
      rw [Finset.mem_filter] at hu
      have himem : i ∈ inc u := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu.1⟩
      have hpos : 0 < (inc u).card := Finset.card_pos.mpr ⟨i, himem⟩
      have h1 : (inc u).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨j, hj⟩
      rw [hj] at himem ⊢
      rw [Finset.mem_singleton.mp himem]
    let col : Fin m → Fin n := fun u =>
      if 2 ≤ (inc u).card then c (inc u)
      else if hne : (inc u).Nonempty then g ((inc u).min' hne) u
      else ⟨0, hn⟩
    refine ⟨col, ?_⟩
    intro i u hu v hv huv
    have hpriv_eval : ∀ w ∈ cliques i, ¬ 2 ≤ (inc w).card → col w = g i w := by
      intro w hw hnot2
      have hwP : w ∈ privIn i := Finset.mem_filter.mpr ⟨hw, hnot2⟩
      have hincEq : inc w = {i} := hpriv_inc i w hwP
      have hneW : (inc w).Nonempty := by rw [hincEq]; exact Finset.singleton_nonempty i
      have hminEq : (inc w).min' hneW = i := by simp [hincEq]
      simp [col, hnot2, hneW, hminEq]
    by_cases hu2 : 2 ≤ (inc u).card <;> by_cases hv2 : 2 ≤ (inc v).card
    · simp only [col, hu2, hv2, ↓reduceIte]
      intro hEq
      exact huv (hc_inj_shared i (Finset.mem_filter.mpr ⟨hu, hu2⟩)
        (Finset.mem_filter.mpr ⟨hv, hv2⟩) hEq)
    · rw [hpriv_eval v hv hv2]
      have hcolu : col u = c (inc u) := by simp [col, hu2]
      rw [hcolu]
      have huUsed : c (inc u) ∈ usedColors i :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hu2⟩)
      have hvNotUsed : g i v ∉ usedColors i :=
        (Finset.mem_sdiff.mp (hg_mem i v (Finset.mem_filter.mpr ⟨hv, hv2⟩))).2
      intro hEq
      exact hvNotUsed (hEq ▸ huUsed)
    · rw [hpriv_eval u hu hu2]
      have hcolv : col v = c (inc v) := by simp [col, hv2]
      rw [hcolv]
      have hvUsed : c (inc v) ∈ usedColors i :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv, hv2⟩)
      have huNotUsed : g i u ∉ usedColors i :=
        (Finset.mem_sdiff.mp (hg_mem i u (Finset.mem_filter.mpr ⟨hu, hu2⟩))).2
      intro hEq
      exact huNotUsed (hEq.symm ▸ hvUsed)
    · rw [hpriv_eval u hu hu2, hpriv_eval v hv hv2]
      intro hEq
      exact huv (hg_inj i (Finset.mem_filter.mpr ⟨hu, hu2⟩)
        (Finset.mem_filter.mpr ⟨hv, hv2⟩) hEq)

/-- **Critically `n`-Reduced Linear-Space Equivalence**: at every fixed order `1 ≤ n`,
`n`-edge-colorability of all linear hypergraphs on `Fin n` is equivalent to `n`-edge-colorability
of critically `n`-reduced linear spaces (`IsCriticallyOrderReduced`), formalizing the
critical-subgraph argument of Kirchweger, Peitl, and Szeider (*SAT 2023*, §3.4 & Corollary 10)
with explicit `|C| ≥ n + 3` and `2 ≤ |e| ≤ n - 2` core invariants. -/
theorem linearHypergraphEdgeColorable_iff_criticallyOrderReduced {n : ℕ} (hn : 1 ≤ n) :
    (∀ H : LinearHypergraph n, H.IsEdgeColorable n) ↔
      (∀ H : LinearHypergraph n, H.IsCriticallyOrderReduced → H.IsEdgeColorable n) := by
  constructor
  · intro hall H _
    exact hall H
  · intro hcrit H
    by_contra hnot
    rcases exists_minimal_nonColorable_core hn H.edges hnot with ⟨C, hCH, hCne, hCnot, hCdeg⟩
    have hCge : ∀ e ∈ C, 2 ≤ e.card := fun e he => H.card_ge_two e (hCH he)
    have hCinter : ∀ e ∈ C, ∀ f ∈ C, e ≠ f → (e ∩ f).card ≤ 1 :=
      fun e he f hf hef => H.inter_card_le_one e (hCH he) f (hCH hf) hef
    let Hcore := linearSpaceCompletionOfEdges C hCge hCinter
    have hcritCore : Hcore.IsCriticallyOrderReduced := by
      refine ⟨isLinearSpace_linearSpaceCompletionOfEdges C hCge hCinter, C,
        subset_linearSpaceCompletionOfEdges C hCge hCinter, hCne, hCdeg, ?_⟩
      intro e he hnotC
      exact card_eq_two_of_notMem_linearSpaceCompletionOfEdges C hCge hCinter he hnotC
    have hcolCore : Hcore.IsEdgeColorable n := hcrit Hcore hcritCore
    exact hCnot (isEdgeColorableOn_mono_subset
      (subset_linearSpaceCompletionOfEdges C hCge hCinter) hcolCore)

/-! ## Pure-Kernel Unconditional Verification for Orders `1 ≤ n ≤ 5` -/

/-- Unconditional verification of `n`-edge-colorability for every linear hypergraph on `Fin n`
for all orders `1 ≤ n ≤ 5`, derived directly from the critical-core lower bound `|C| ≥ n + 3` and
edge-size ceiling `|e| ≤ n - 2` without search-tree case enumeration. -/
theorem erdosFaberLovasz_holds_up_to_five {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
    (H : LinearHypergraph n) : H.IsEdgeColorable n := by
  by_contra hnot
  rcases exists_minimal_nonColorable_core hn1 H.edges hnot with ⟨C, hCH, hCne, hCnot, hCdeg⟩
  by_cases hn2 : n ≤ 2
  · rcases hCne with ⟨eBase, heBase⟩
    have hsub : edgeNeighborsIn C eBase ⊆ C.erase eBase := by
      intro f hf
      rw [edgeNeighborsIn, Finset.mem_filter] at hf
      exact Finset.mem_erase.mpr ⟨hf.2.1, hf.1⟩
    have hdeg1 : n ≤ (C.erase eBase).card :=
      le_trans (hCdeg eBase heBase) (Finset.card_le_card hsub)
    have hCcard : n + 1 ≤ C.card := by
      rw [Finset.card_erase_of_mem heBase] at hdeg1
      omega
    have hHcard : C.card ≤ n.choose 2 :=
      le_trans (Finset.card_le_card hCH) H.edges_card_le_choose_two
    have hch : n.choose 2 ≤ 1 := by
      rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> decide
    omega
  · have hn3 : 3 ≤ n := by omega
    have hCcard : n + 3 ≤ C.card := critical_core_card_ge_add_three hn3 H hCH hCnot hCdeg
    have hHcard : C.card ≤ n.choose 2 :=
      le_trans (Finset.card_le_card hCH) H.edges_card_le_choose_two
    by_cases hn4 : n ≤ 4
    · rcases (by omega : n = 3 ∨ n = 4) with rfl | rfl
      · have hch3 : (3 : ℕ).choose 2 = 3 := by decide
        omega
      · have hch4 : (4 : ℕ).choose 2 = 6 := by decide
        omega
    · have hnEq : n = 5 := by omega
      subst hnEq
      have hcard23 : ∀ e ∈ C, e.card = 2 ∨ e.card = 3 := by
        intro e he
        have hb := critical_core_edge_card_bounds (by decide) H hCH hCdeg he
        omega
      let Cthree := C.filter (fun e => e.card = 3)
      let Ctwo := C.filter (fun e => e.card = 2)
      have hCunion : C = Cthree ∪ Ctwo := by
        ext e
        simp only [Cthree, Ctwo, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro he
          rcases hcard23 e he with h2 | h3
          · exact Or.inr ⟨he, h2⟩
          · exact Or.inl ⟨he, h3⟩
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      have hdisj32 : Disjoint Cthree Ctwo := by
        rw [Finset.disjoint_left]
        intro e he3 he2
        simp only [Cthree, Ctwo, Finset.mem_filter] at he3 he2
        omega
      have hsumCard : C.card = Cthree.card + Ctwo.card := by
        conv_lhs => rw [hCunion]
        exact Finset.card_union_of_disjoint hdisj32
      have hpairSum : 3 * Cthree.card + Ctwo.card ≤ 10 := by
        have h10 : (5 : ℕ).choose 2 = 10 := by decide
        have hpack := H.sum_choose_two_subset_le hCH
        rw [h10] at hpack
        have hsplit : (∑ e ∈ C, e.card.choose 2) =
            (∑ e ∈ Cthree, e.card.choose 2) + (∑ e ∈ Ctwo, e.card.choose 2) := by
          conv_lhs => rw [hCunion]
          exact Finset.sum_union hdisj32
        have hsum3 : (∑ e ∈ Cthree, e.card.choose 2) = 3 * Cthree.card := by
          calc
            (∑ e ∈ Cthree, e.card.choose 2) = ∑ _e ∈ Cthree, 3 := by
              refine Finset.sum_congr rfl fun e he => ?_
              rw [(Finset.mem_filter.mp he).2]
              decide
            _ = 3 * Cthree.card := by simp [Nat.mul_comm]
        have hsum2 : (∑ e ∈ Ctwo, e.card.choose 2) = Ctwo.card := by
          calc
            (∑ e ∈ Ctwo, e.card.choose 2) = ∑ _e ∈ Ctwo, 1 := by
              refine Finset.sum_congr rfl fun e he => ?_
              rw [(Finset.mem_filter.mp he).2]
              decide
            _ = Ctwo.card := by simp
        omega
      have ht_le_one : Cthree.card ≤ 1 := by omega
      by_cases ht0 : Cthree.card = 0
      · apply hCnot
        refine ⟨fun e => ⟨(∑ x ∈ e, x.val) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        intro e he f hf hef hinter
        have he2 : e.card = 2 := by
          rcases hcard23 e he with h2 | h3
          · exact h2
          · exfalso
            have hmem : e ∈ Cthree := Finset.mem_filter.mpr ⟨he, h3⟩
            have hpos : 0 < Cthree.card := Finset.card_pos.mpr ⟨e, hmem⟩
            omega
        have hf2 : f.card = 2 := by
          rcases hcard23 f hf with h2 | h3
          · exact h2
          · exfalso
            have hmem : f ∈ Cthree := Finset.mem_filter.mpr ⟨hf, h3⟩
            have hpos : 0 < Cthree.card := Finset.card_pos.mpr ⟨f, hmem⟩
            omega
        rcases hinter with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        have herase_e : (e.erase x).card = 1 := by
          rw [Finset.card_erase_of_mem hx.1, he2]
        have herase_f : (f.erase x).card = 1 := by
          rw [Finset.card_erase_of_mem hx.2, hf2]
        rcases Finset.card_eq_one.mp herase_e with ⟨y, hy⟩
        rcases Finset.card_eq_one.mp herase_f with ⟨z, hz⟩
        have hy_ne_x : y ≠ x := Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
        have hz_ne_x : z ≠ x := Finset.ne_of_mem_erase (hz ▸ Finset.mem_singleton_self z)
        have he_eq : e = {x, y} := by
          rw [← Finset.insert_erase hx.1, hy]
        have hf_eq : f = {x, z} := by
          rw [← Finset.insert_erase hx.2, hz]
        have hy_ne_z : y ≠ z := by
          intro hEq
          apply hef
          rw [he_eq, hf_eq, hEq]
        have hsum_e : (∑ v ∈ e, v.val) = x.val + y.val := by
          rw [he_eq, Finset.sum_pair hy_ne_x.symm]
        have hsum_f : (∑ v ∈ f, v.val) = x.val + z.val := by
          rw [hf_eq, Finset.sum_pair hz_ne_x.symm]
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp at hv
        rw [hsum_e, hsum_f] at hv
        have hyv : y.val ≠ z.val := fun h => hy_ne_z (Fin.ext h)
        have hylt : y.val < 5 := y.isLt
        have hzlt : z.val < 5 := z.isLt
        omega
      · have ht1 : Cthree.card = 1 := by omega
        rcases Finset.card_eq_one.mp ht1 with ⟨T, hCthreeEq⟩
        have hTmem : T ∈ Cthree := hCthreeEq ▸ Finset.mem_singleton_self T
        have hTC : T ∈ C := (Finset.mem_filter.mp hTmem).1
        have hTcard : T.card = 3 := (Finset.mem_filter.mp hTmem).2
        let B : Finset (Fin 5) := Finset.univ \ T
        have hBcard : B.card = 2 := by
          dsimp [B]
          rw [Finset.card_sdiff, Finset.inter_univ, hTcard]
          decide
        rcases Finset.card_eq_three.mp hTcard with ⟨a0, a1, a2, ha01, ha02, ha12, hTeq⟩
        rcases Finset.card_eq_two.mp hBcard with ⟨b0, b1, hb01, hBeq⟩
        have hb0_notT : b0 ∉ T := by
          have hb0B : b0 ∈ B := hBeq ▸ Finset.mem_insert_self b0 {b1}
          exact (Finset.mem_sdiff.mp hb0B).2
        have hb1_notT : b1 ∉ T := by
          have hb1B : b1 ∈ B :=
            hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)
          exact (Finset.mem_sdiff.mp hb1B).2
        let col : Finset (Fin 5) → Fin 5 := fun e =>
          if e = T ∨ e = {b0, b1} then 0
          else if e = {a0, b0} ∨ e = {a1, b1} then 1
          else if e = {a1, b0} ∨ e = {a2, b1} then 2
          else 3
        have hclass_Mem : ∀ e ∈ C,
            (e = T ∨ e = {b0, b1}) ∨
            (e = {a0, b0} ∨ e = {a1, b1}) ∨
            (e = {a1, b0} ∨ e = {a2, b1}) ∨
            (e = {a2, b0} ∨ e = {a0, b1}) := by
          intro e he
          rcases hcard23 e he with he2 | he3
          · have he_ne_T : e ≠ T := fun hEq => by rw [hEq, hTcard] at he2; omega
            have hinterT : (e ∩ T).card ≤ 1 :=
              H.inter_card_le_one e (hCH he) T (hCH hTC) he_ne_T
            rcases Finset.card_eq_two.mp he2 with ⟨u, v, huv, rfl⟩
            have huTB : u ∈ T ∨ u ∈ B := by
              by_cases huT : u ∈ T
              · exact Or.inl huT
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huT⟩)
            have hvTB : v ∈ T ∨ v ∈ B := by
              by_cases hvT : v ∈ T
              · exact Or.inl hvT
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvT⟩)
            rcases huTB with huT | huB <;> rcases hvTB with hvT | hvB
            · exfalso
              have hsub : ({u, v} : Finset (Fin 5)) ⊆ {u, v} ∩ T := by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_inter.mpr ⟨hz, huT⟩
                · rw [Finset.mem_singleton.mp hz'] at hz ⊢
                  exact Finset.mem_inter.mpr ⟨hz, hvT⟩
              have h2le : 2 ≤ ({u, v} ∩ T).card := by
                rw [← Finset.card_pair huv]
                exact Finset.card_le_card hsub
              omega
            · rw [hTeq] at huT
              rw [hBeq] at hvB
              simp only [Finset.mem_insert, Finset.mem_singleton] at huT hvB
              rcases huT with rfl | rfl | rfl <;> rcases hvB with rfl | rfl
              · exact Or.inr (Or.inl (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
              · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
              · exact Or.inr (Or.inl (Or.inr rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
            · rw [Finset.pair_comm]
              rw [hBeq] at huB
              rw [hTeq] at hvT
              simp only [Finset.mem_insert, Finset.mem_singleton] at huB hvT
              rcases hvT with rfl | rfl | rfl <;> rcases huB with rfl | rfl
              · exact Or.inr (Or.inl (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
              · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
              · exact Or.inr (Or.inl (Or.inr rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
            · rw [hBeq] at huB hvB
              simp only [Finset.mem_insert, Finset.mem_singleton] at huB hvB
              rcases huB with rfl | rfl <;> rcases hvB with rfl | rfl
              · exact False.elim (huv rfl)
              · exact Or.inl (Or.inr rfl)
              · rw [Finset.pair_comm]; exact Or.inl (Or.inr rfl)
              · exact False.elim (huv rfl)
          · have he3Mem : e ∈ Cthree := Finset.mem_filter.mpr ⟨he, he3⟩
            rw [hCthreeEq, Finset.mem_singleton] at he3Mem
            exact Or.inl (Or.inl he3Mem)
        have hdisj_pair : ∀ {x y z w : Fin 5},
            x ≠ z → x ≠ w → y ≠ z → y ≠ w → ¬ (({x, y} ∩ {z, w} : Finset (Fin 5))).Nonempty := by
          intro x y z w hxz hxw hyz hyw ⟨p, hp⟩
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp.1 with rfl | rfl <;> rcases hp.2 with rfl | rfl <;> contradiction
        have ha0_ne_b0 : a0 ≠ b0 := fun h => hb0_notT (h ▸ hTeq ▸ by simp)
        have ha0_ne_b1 : a0 ≠ b1 := fun h => hb1_notT (h ▸ hTeq ▸ by simp)
        have ha1_ne_b0 : a1 ≠ b0 := fun h => hb0_notT (h ▸ hTeq ▸ by simp)
        have ha1_ne_b1 : a1 ≠ b1 := fun h => hb1_notT (h ▸ hTeq ▸ by simp)
        have ha2_ne_b0 : a2 ≠ b0 := fun h => hb0_notT (h ▸ hTeq ▸ by simp)
        have ha2_ne_b1 : a2 ≠ b1 := fun h => hb1_notT (h ▸ hTeq ▸ by simp)
        have hdisj_TB : ¬ (T ∩ {b0, b1}).Nonempty := by
          rintro ⟨p, hp⟩
          rw [Finset.mem_inter] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp.2 with rfl | rfl
          · exact hb0_notT hp.1
          · exact hb1_notT hp.1
        apply hCnot
        refine ⟨col, ?_⟩
        intro e he f hf hef hinter hcolEq
        have heCl := hclass_Mem e he
        have hfCl := hclass_Mem f hf
        by_cases he0 : e = T ∨ e = {b0, b1}
        · have hce : col e = 0 := by simp [col, he0]
          by_cases hf0 : f = T ∨ f = {b0, b1}
          · rcases he0 with rfl | rfl <;> rcases hf0 with rfl | rfl
            · exact hef rfl
            · exact hdisj_TB hinter
            · exact hdisj_TB (Finset.inter_comm {b0, b1} f ▸ hinter)
            · exact hef rfl
          · have hcf_ne : col f ≠ 0 := by
              by_cases hf1 : f = {a0, b0} ∨ f = {a1, b1}
              · simp [col, hf0, hf1]
              · by_cases hf2 : f = {a1, b0} ∨ f = {a2, b1}
                · simp [col, hf0, hf1, hf2]
                · simp [col, hf0, hf1, hf2]
            exact hcf_ne (hcolEq.symm.trans hce)
        · by_cases hf0 : f = T ∨ f = {b0, b1}
          · have hcf : col f = 0 := by simp [col, hf0]
            have hce_ne : col e ≠ 0 := by
              by_cases he1 : e = {a0, b0} ∨ e = {a1, b1}
              · simp [col, he0, he1]
              · by_cases he2 : e = {a1, b0} ∨ e = {a2, b1}
                · simp [col, he0, he1, he2]
                · simp [col, he0, he1, he2]
            exact hce_ne (hcolEq.trans hcf)
          · by_cases he1 : e = {a0, b0} ∨ e = {a1, b1}
            · have hce : col e = 1 := by simp [col, he0, he1]
              by_cases hf1 : f = {a0, b0} ∨ f = {a1, b1}
              · rcases he1 with rfl | rfl <;> rcases hf1 with rfl | rfl
                · exact hef rfl
                · exact hdisj_pair ha01 ha0_ne_b1 ha1_ne_b0.symm hb01 hinter
                · exact hdisj_pair ha01.symm ha1_ne_b0 ha0_ne_b1.symm hb01.symm hinter
                · exact hef rfl
              · have hcf_ne : col f ≠ 1 := by
                  by_cases hf2 : f = {a1, b0} ∨ f = {a2, b1}
                  · simp [col, hf0, hf1, hf2]
                  · simp [col, hf0, hf1, hf2]
                exact hcf_ne (hcolEq.symm.trans hce)
            · by_cases hf1 : f = {a0, b0} ∨ f = {a1, b1}
              · have hcf : col f = 1 := by simp [col, hf0, hf1]
                have hce_ne : col e ≠ 1 := by
                  by_cases he2 : e = {a1, b0} ∨ e = {a2, b1}
                  · simp [col, he0, he1, he2]
                  · simp [col, he0, he1, he2]
                exact hce_ne (hcolEq.trans hcf)
              · by_cases he2 : e = {a1, b0} ∨ e = {a2, b1}
                · have hce : col e = 2 := by simp [col, he0, he1, he2]
                  by_cases hf2 : f = {a1, b0} ∨ f = {a2, b1}
                  · rcases he2 with rfl | rfl <;> rcases hf2 with rfl | rfl
                    · exact hef rfl
                    · exact hdisj_pair ha12 ha1_ne_b1 ha2_ne_b0.symm hb01 hinter
                    · exact hdisj_pair ha12.symm ha2_ne_b0 ha1_ne_b1.symm hb01.symm hinter
                    · exact hef rfl
                  · have hcf : col f = 3 := by simp [col, hf0, hf1, hf2]
                    rw [hce, hcf] at hcolEq
                    exact absurd hcolEq (by decide)
                · by_cases hf2 : f = {a1, b0} ∨ f = {a2, b1}
                  · have hce : col e = 3 := by simp [col, he0, he1, he2]
                    have hcf : col f = 2 := by simp [col, hf0, hf1, hf2]
                    rw [hce, hcf] at hcolEq
                    exact absurd hcolEq (by decide)
                  · have he3 : e = {a2, b0} ∨ e = {a0, b1} :=
                      ((heCl.resolve_left he0).resolve_left he1).resolve_left he2
                    have hf3 : f = {a2, b0} ∨ f = {a0, b1} :=
                      ((hfCl.resolve_left hf0).resolve_left hf1).resolve_left hf2
                    rcases he3 with rfl | rfl <;> rcases hf3 with rfl | rfl
                    · exact hef rfl
                    · exact hdisj_pair ha02.symm ha2_ne_b1 ha0_ne_b0.symm hb01 hinter
                    · exact hdisj_pair ha02 ha0_ne_b0 ha2_ne_b1.symm hb01.symm hinter
                    · exact hef rfl

/-- Unconditional verification of the 1972 clique-union formulation (`CliqueUnionColorableAt n`)
for all orders `1 ≤ n ≤ 5`. -/
theorem cliqueUnionColorableAt_up_to_five {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    CliqueUnionColorableAt n :=
  (cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable hn1).mpr
    (erdosFaberLovasz_holds_up_to_five hn1 hn5)

end TruthMines.ErdosFaberLovasz
