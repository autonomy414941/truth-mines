module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Statements for Conway's 99-Graph Structure, Cubic-Surface Obstruction, and `27` Partial-Pair Bound

Core definitions of `IsConway99Graph`, `onesMatrix`, `secondNeighborhood`, `nonBladePairs`, the
`27`-line cubic-surface graph `cubicSurfaceLinesGraph`, `pureGramMatrix`, and `TrianglePartition`
(with `partialPairGraph`, `partialPairCount`, `pureTriangles`, and `activeTriangles`), together
with the three proved headline claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.Conway99Graph

open scoped BigOperators Matrix

/-- A graph `G` on a finite vertex type `V` satisfies Conway's 99-graph hypotheses if `|V| = 99`,
adjacent vertices share a unique common neighbor, and distinct non-adjacent vertices share exactly
two common neighbors. Regularity is not assumed and is proved automatically below. -/
structure IsConway99Graph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  card_verts : Fintype.card V = 99
  common_adj : ∀ ⦃u v : V⦄, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = 1
  common_nonadj : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
    (G.neighborFinset u ∩ G.neighborFinset v).card = 2

/-- The all-ones matrix on `V` over `ℝ`. -/
def onesMatrix (V : Type*) : Matrix V V ℝ :=
  Matrix.of fun _ _ => (1 : ℝ)

section NeighborhoodDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The second neighborhood `N₂(v₀) = V \ ({v₀} ∪ N₁(v₀))` of a base vertex `v₀`. -/
def secondNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) : Finset V :=
  Finset.univ.filter fun w => w ≠ v₀ ∧ ¬ G.Adj v₀ w

/-- The `84` non-adjacent unordered pairs inside `N₁(v₀)`. -/
def nonBladePairs (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) : Finset (Finset V) :=
  ((G.neighborFinset v₀).powersetCard 2).filter fun p => ∀ ⦃x y : V⦄, x ∈ p → y ∈ p → ¬ G.Adj x y

end NeighborhoodDefs

/-- Structural list indexing with a default value, unfolded directly by the Lean kernel. -/
def listGet {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGet xs n d

/-- Adjacency bitmasks of the `27`-line intersection graph `srg(27, 10, 1, 5)` on `0..26`. -/
def cubicAdjMasks : List Nat := [
  130944, 1974080, 14823104, 52710848, 88640448, 110168000, 127038, 1970237, 14819387, 52707383, 88637487, 110166047, 132120771, 119275845, 81396297, 45483089, 23988321, 117555590, 79798922, 44131474, 23128226, 68784908, 34952468, 17619236, 9647640, 4897320, 2522160
]

/-- Boolean adjacency on `0..26` for the `27`-line graph `srg(27, 10, 1, 5)`. -/
def cubicAdjNat (u v : Nat) : Bool :=
  ((listGet cubicAdjMasks u 0) >>> v) &&& 1 == 1

/-- Boolean adjacency on `Fin 27` for the `27`-line graph `srg(27, 10, 1, 5)`. -/
def cubicAdjBool (u v : Fin 27) : Bool :=
  cubicAdjNat u.1 v.1

/-- The `27`-vertex intersection graph of the `27` lines on a smooth cubic surface
(`srg(27, 10, 1, 5)`, complement of the Schläfli graph). -/
def cubicSurfaceLinesGraph : SimpleGraph (Fin 27) where
  Adj u v := cubicAdjBool u v = true
  symm := ⟨by
    have hsym : ∀ u v : Fin 27, cubicAdjBool u v = cubicAdjBool v u := by decide
    intro u v h
    rwa [hsym u v] at h⟩
  loopless := ⟨by
    have hirr : ∀ u : Fin 27, cubicAdjBool u u = false := by decide
    intro u h
    rw [hirr u] at h
    cases h⟩

instance : DecidableRel cubicSurfaceLinesGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (cubicAdjBool u v = true))

/-- Integer `{4; 1, -2}` Gram entry of a simple graph `H₀`. -/
def pureGramInt {I₀ : Type*} [DecidableEq I₀] (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj]
    (i j : I₀) : Int :=
  if i = j then 4 else if H₀.Adj i j then -2 else 1

/-- Real `{4; 1, -2}` Gram matrix `3 • 1 + J - 3 • A₀` of a simple graph `H₀`. -/
def pureGramMatrix {I₀ : Type*} [DecidableEq I₀] (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj] :
    Matrix I₀ I₀ ℝ :=
  Matrix.of fun i j => (pureGramInt H₀ i j : ℝ)

/-- A family of `33` pairwise vertex-disjoint triangles (`3`-cliques) in `G`. On a `99`-vertex
graph, these `33` triangles automatically partition the entire vertex set `V`. -/
structure TrianglePartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) where
  /-- The `33` triangle vertex sets. -/
  part : Fin 33 → Finset V
  /-- Every `part i` is a `3`-clique in `G`. -/
  isThreeClique : ∀ i : Fin 33, G.IsNClique 3 (part i)
  /-- Distinct triangles in the family are vertex-disjoint. -/
  pairwiseDisjoint : ∀ ⦃i j : Fin 33⦄, i ≠ j → Disjoint (part i) (part j)

namespace TrianglePartition

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Number of edges of `G` with first endpoint in `T.part i` and second endpoint in `T.part j`.
For `i ≠ j` (where `T.part i` and `T.part j` are disjoint), this equals the number of edges between
the two triangles; for `i = j`, it equals `6`. -/
def interEdgeCount (T : TrianglePartition G) (i j : Fin 33) : Nat :=
  ((T.part i ×ˢ T.part j).filter fun p : V × V => G.Adj p.1 p.2).card

theorem interEdgeCount_comm (T : TrianglePartition G) (i j : Fin 33) :
    T.interEdgeCount i j = T.interEdgeCount j i := by
  unfold interEdgeCount
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, G.adj_symm hadj⟩
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, G.adj_symm hadj⟩,
      Prod.swap_swap p⟩

/-- The `33`-vertex **partial-pair graph** of `T`: two distinct triangles are adjacent iff they are
joined by `1` or `2` edges in `G`. -/
def partialPairGraph (T : TrianglePartition G) : SimpleGraph (Fin 33) where
  Adj i j := i ≠ j ∧ (T.interEdgeCount i j = 1 ∨ T.interEdgeCount i j = 2)
  symm := ⟨fun i j ⟨hne, h⟩ => by
    rw [T.interEdgeCount_comm i j] at h
    exact ⟨hne.symm, h⟩⟩
  loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩

instance (T : TrianglePartition G) : DecidableRel T.partialPairGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ _))

/-- Number of unordered pairs of triangles in `T` joined by `1` or `2` edges in `G`. -/
def partialPairCount (T : TrianglePartition G) : Nat :=
  T.partialPairGraph.edgeFinset.card

/-- Isolated vertices of `T.partialPairGraph`: triangles meeting every other triangle in `0` or `3`
edges ("pure triangles"). -/
def pureTriangles (T : TrianglePartition G) : Finset (Fin 33) :=
  Finset.univ.filter fun i : Fin 33 => T.partialPairGraph.degree i = 0

/-- Non-isolated vertices of `T.partialPairGraph` ("active triangles"). -/
def activeTriangles (T : TrianglePartition G) : Finset (Fin 33) :=
  Finset.univ.filter fun i : Fin 33 => 0 < T.partialPairGraph.degree i

end Definitions

end TrianglePartition

/-- **27 Partial-Pair Lower Bound and 21 Pure-Triangle Upper Bound**:
for every putative Conway 99-graph `G` and every `33`-triangle partition `T`, at most `21`
triangles are pure, at least `12` are active, and at least `27` unordered pairs of triangles are
joined by `1` or `2` edges. -/
def Claim.conway99TrianglePartitionPartialPairs_proved : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsConway99Graph G →
    ∀ (T : TrianglePartition G),
      T.pureTriangles.card ≤ 21 ∧
      12 ≤ T.activeTriangles.card ∧
      27 ≤ T.partialPairCount

/-- **Cubic-Surface (`srg(27, 10, 1, 5)`) Embedding and Minimum Non-Binary Weight Obstruction**. -/
def Claim.conway99PureTriangleCubicSurfaceObstruction_proved : Prop :=
  ∀ (I₀ S : Type) [Fintype I₀] [DecidableEq I₀] [Fintype S] [DecidableEq S]
    (H₀ : SimpleGraph I₀) [DecidableRel H₀.Adj] (m : Nat)
    (W₀ : Matrix I₀ (Fin m) ℝ) (U : Submodule ℝ (Fin m → ℝ)),
    (∀ i : I₀, W₀ i ∈ U) →
    Module.finrank ℝ U ≤ 6 →
    W₀ * W₀ᵀ = (21 : ℝ) • pureGramMatrix H₀ →
    (Module.finrank ℝ U ≤ 5 → Fintype.card I₀ ≤ 15) ∧
    (∃ f : I₀ ↪ Fin 27, ∀ i j : I₀, H₀.Adj i j ↔ cubicSurfaceLinesGraph.Adj (f i) (f j)) ∧
    (∀ C₀ : Matrix I₀ S ℝ, (∀ (i : I₀) (u : S), C₀ i u = 0 ∨ C₀ i u = 1) →
      H₀.adjMatrix ℝ * H₀.adjMatrix ℝ + C₀ * C₀ᵀ =
        (6 : ℝ) • (1 : Matrix I₀ I₀ ℝ) + (6 : ℝ) • onesMatrix I₀ -
          (5 : ℝ) • H₀.adjMatrix ℝ →
      Fintype.card I₀ ≤ 21)

/-- **Automatic Regularity and Forced Second-Neighborhood Structure of a Conway 99-Graph**. -/
def Claim.conway99LocalAndSecondNeighborhoodStructure_proved : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsConway99Graph G →
    G.IsRegularOfDegree 14 ∧
    G.edgeFinset.card = 693 ∧
    (G.cliqueFinset 3).card = 231 ∧
    ∀ v₀ : V,
      (secondNeighborhood G v₀).card = 84 ∧
      (nonBladePairs G v₀).card = 84 ∧
      Finset.image (fun w => G.neighborFinset w ∩ G.neighborFinset v₀)
        (secondNeighborhood G v₀) = nonBladePairs G v₀ ∧
      ∀ w ∈ secondNeighborhood G v₀,
        (G.neighborFinset w ∩ G.neighborFinset v₀).card = 2 ∧
        (G.neighborFinset w ∩ secondNeighborhood G v₀).card = 12

end TruthMines.Results.Conway99Graph
