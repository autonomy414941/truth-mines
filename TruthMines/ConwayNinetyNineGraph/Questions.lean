import TruthMines.Frontier
import TruthMines.ConwayNinetyNineGraph.TrianglePartition

/-!
# Frontier Registrations for Conway's 99-Graph Problem

Registers the proved partial-pair, pure-triangle, Schläfli/cubic-surface embedding, and local
second-neighborhood structure theorems alongside Conway's open `99`-graph existence and
`33`-triangle partition questions.
-/

set_option autoImplicit false

namespace TruthMines.ConwayNinetyNineGraph

open scoped Matrix

/-- **Twenty-Seven Partial-Pair Lower Bound and Twenty-One Pure-Triangle Upper Bound**:
for every putative Conway 99-graph `G` (`IsConwayNinetyNineGraph G`) and every partition `T` of `G`
into `33` vertex-disjoint triangles (`TrianglePartition G`), at most `21` triangles are pure
(isolated in `T.partialPairGraph`), at least `12` triangles are active (each of degree `≥ 2` in
`T.partialPairGraph`), and at least **`27` unordered pairs of triangles** are joined by `1` or `2`
edges (`27 ≤ T.partialPairCount`), improving Yi Yu's December 2026 bound `26 ≤ T.partialPairCount`
(`doi:10.5281/zenodo.24803909`). -/
@[open_question, search_keys "Conway's 99-graph problem" "srg(99, 14, 1, 2)"
  "10.5281/zenodo.24803909" "partial pairs" "triangle partition"]
def ConwayNinetyNineTrianglePartitionPartialPairs : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsConwayNinetyNineGraph G →
    ∀ (T : TrianglePartition G),
      T.pureTriangles.card ≤ 21 ∧
      12 ≤ T.activeTriangles.card ∧
      27 ≤ T.partialPairCount

theorem conwayNinetyNineTrianglePartitionPartialPairs_proved :
    ConwayNinetyNineTrianglePartitionPartialPairs :=
  fun _ _ _ _ _ hG T =>
    ⟨T.card_pureTriangles_le_twenty_one hG,
     T.twelve_le_card_activeTriangles hG,
     T.twenty_seven_le_partialPairCount hG⟩

/-- **Cubic-Surface (`srg(27, 10, 1, 5)`) Embedding and Minimum Non-Binary Weight Obstruction**:
every finite simple graph `H₀` whose `{4; 1, -2}` Gram matrix `3 • 1 + J - 3 • A₀` admits a real
factorization `W₀ * W₀ᵀ = 21 • pureGramMatrix H₀` in a subspace of dimension `≤ 6` embeds as an
induced subgraph into the `27`-line cubic-surface graph `cubicSurfaceLinesGraph` (with
`|V(H₀)| ≤ 15` whenever the dimension is `≤ 5`), and if `H₀` additionally admits a `{0, 1}` matrix
`C₀` satisfying `A₀ * A₀ + C₀ * C₀ᵀ = 6 • 1 + 6 • J - 5 • A₀` then `|V(H₀)| ≤ 21`. -/
@[open_question, search_keys "Conway's 99-graph problem" "Schlaefli graph"
  "27 lines on a cubic surface" "srg(27, 10, 1, 5)" "pure triangles"]
def ConwayNinetyNinePureTriangleCubicSurfaceObstruction : Prop :=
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

theorem conwayNinetyNinePureTriangleCubicSurfaceObstruction_proved :
    ConwayNinetyNinePureTriangleCubicSurfaceObstruction := by
  intro I₀ S _ _ _ _ H₀ _ m W₀ U hrows hdim6 hWW
  refine ⟨fun hdim5 => pure_gram_card_le_fifteen_of_rank_le_five H₀ W₀ U hrows hdim5 hWW,
    pure_gram_embeds_in_cubicSurface H₀ W₀ U hrows hdim6 hWW, ?_⟩
  intro C₀ hC_bin hAC
  obtain ⟨f, hf⟩ := pure_gram_embeds_in_cubicSurface H₀ W₀ U hrows hdim6 hWW
  exact pure_binary_factorization_card_le_twenty_one H₀ f hf C₀ hC_bin hAC

/-- **Automatic Regularity and Forced Second-Neighborhood Structure of a Conway 99-Graph**:
from the two local common-neighbor axioms `(λ, μ) = (1, 2)` on `99` vertices alone (without
assuming regularity), `G` is automatically `14`-regular with `693` edges and `231` triangles, and
for every base vertex `v₀`, its second neighborhood has `84` vertices, induces a `12`-regular
subgraph, and bijects canonically with the `84` non-adjacent unordered pairs in `N₁(v₀)`. -/
@[open_question, search_keys "Conway's 99-graph problem" "2608.11211" "2610.16266"
  "second neighborhood" "srg(99, 14, 1, 2)"]
def ConwayNinetyNineLocalAndSecondNeighborhoodStructure : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsConwayNinetyNineGraph G →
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

theorem conwayNinetyNineLocalAndSecondNeighborhoodStructure_proved :
    ConwayNinetyNineLocalAndSecondNeighborhoodStructure :=
  fun _ _ _ _ _ hG =>
    ⟨isRegularOfDegree_fourteen hG,
     card_edgeFinset_eq_six_hundred_ninety_three hG,
     card_triangles_eq_two_hundred_thirty_one hG,
     fun v₀ =>
       ⟨card_secondNeighborhood hG v₀,
        (secondNeighborhood_bij_nonBladePairs hG v₀).1,
        (secondNeighborhood_bij_nonBladePairs hG v₀).2,
        fun w hw => secondNeighborhood_internal_degree hG v₀ w hw⟩⟩

/-- **Conway's 99-Graph Existence Problem** (J. H. Conway, *Five $1,000 problems*, OEIS A248380):
does there exist a simple graph on `99` vertices in which every adjacent pair has `1` common
neighbor and every distinct non-adjacent pair has `2` common neighbors? -/
@[open_question, search_keys "Conway's 99-graph problem" "OEIS A248380" "srg(99, 14, 1, 2)"
  "Five $1,000 problems"]
def ConwayNinetyNineGraphExistence : Prop :=
  ∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), @IsConwayNinetyNineGraph (Fin 99) _ _ G _

/-- **Conway 99-Graph Thirty-Three Disjoint-Triangle Partition Question**:
does every putative Conway 99-graph admit a partition of its `99` vertices into `33` pairwise
vertex-disjoint triangles? -/
@[open_question, search_keys "Conway's 99-graph problem" "33 disjoint triangles"
  "triangle partition" "10.5281/zenodo.24803909"]
def ConwayNinetyNineTrianglePartitionExistence : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsConwayNinetyNineGraph G → Nonempty (TrianglePartition G)

end TruthMines.ConwayNinetyNineGraph
