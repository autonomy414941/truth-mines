import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.ConwayNinetyNineGraph.Basic
import TruthMines.ConwayNinetyNineGraph.CubicSurfaceCert
import TruthMines.ConwayNinetyNineGraph.PureTriangleObstruction
import TruthMines.ConwayNinetyNineGraph.SchlafliEmbedding

/-!
# Thirty-Three Triangle Partitions and the `27` Partial-Pair Lower Bound

Suppose a putative Conway 99-graph `G` (`IsConwayNinetyNineGraph G`) admits a partition `T` of its
`99` vertices into `33` pairwise vertex-disjoint triangles (`TrianglePartition G`). Between any two
distinct triangles `T.part i` and `T.part j`, the local triangle-uniqueness condition (`λ = 1`)
forces the inter-triangle edge count `T.interEdgeCount i j` to lie in `{0, 1, 2, 3}`. Following
Yi Yu (December 3, 2026, Zenodo 24803909), an unordered pair `{i, j}` of distinct triangles is
called a **partial pair** if `T.interEdgeCount i j ∈ {1, 2}` (neither empty nor a `3`-edge parallel
matching), forming the `33`-vertex `partialPairGraph` whose edge count is `T.partialPairCount`.

Yu proved (unformalized) that `26 ≤ T.partialPairCount`. Combining:

1. the exact positive-semidefinite inter-triangle deviation identity
   `108 • 1 + 54 • J - 3 • B₀ - B₀ * B₀ = 3 • (Wᵀ * W)` of trace `4 * T.partialPairCount`;
2. compression of the `-4`-eigenspace projector `negFourProjector G` (trace `44`) onto the
   `33` triangles, bounding `finrank ℝ ker(12 • 1 + B₀) ≤ 6`;
3. the isometric induced-subgraph embedding into `cubicSurfaceLinesGraph` (`SchlafliEmbedding.lean`)
   and the Minimum Non-Binary Weight Obstruction (`PureTriangleObstruction.lean`), proving that at
   most **`21` triangles are pure** (`card_pureTriangles_le_twenty_one`) and at least **`12`
   triangles are active** (`twelve_le_card_activeTriangles`); and
4. a Perron–Frobenius-free, disconnected-safe spectral and excess-degree bound forcing
   `T.activeTriangles.card + 15 ≤ T.partialPairCount` whenever `T.partialPairCount ≤ 26`,

this module establishes the world-record theorem **`twenty_seven_le_partialPairCount`**:
`27 ≤ T.partialPairCount`.
-/

set_option autoImplicit false

namespace TruthMines.ConwayNinetyNineGraph

open scoped BigOperators Matrix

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

theorem pureTriangles_union_activeTriangles (T : TrianglePartition G) :
    T.pureTriangles ∪ T.activeTriangles = Finset.univ := by
  ext i
  simp only [pureTriangles, activeTriangles, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact iff_true_intro (Nat.eq_zero_or_pos (T.partialPairGraph.degree i))

theorem disjoint_pureTriangles_activeTriangles (T : TrianglePartition G) :
    Disjoint T.pureTriangles T.activeTriangles := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [pureTriangles, activeTriangles, Finset.mem_filter] at hi1 hi2
  omega

theorem card_pureTriangles_add_card_activeTriangles (T : TrianglePartition G) :
    T.pureTriangles.card + T.activeTriangles.card = 33 := by
  rw [← Finset.card_union_of_disjoint T.disjoint_pureTriangles_activeTriangles,
    T.pureTriangles_union_activeTriangles, Finset.card_univ, Fintype.card_fin]

/-- The `99 × 33` `{0, 1}` vertex-triangle indicator matrix `U`. -/
def indicatorMatrix (T : TrianglePartition G) : Matrix V (Fin 33) ℝ :=
  Matrix.of fun v i => if v ∈ T.part i then 1 else 0

/-- The `33 × 33` real inter-triangle edge-count matrix `B₀ = Uᵀ * A * U`. -/
def interCountMatrix (T : TrianglePartition G) : Matrix (Fin 33) (Fin 33) ℝ :=
  T.indicatorMatrixᵀ * G.adjMatrix ℝ * T.indicatorMatrix

/-- The `99 × 33` triangle-centered adjacency deviation matrix `W = A * U - (1/3) • (U * B₀)`. -/
noncomputable def deviationMatrix (T : TrianglePartition G) : Matrix V (Fin 33) ℝ :=
  G.adjMatrix ℝ * T.indicatorMatrix - (1 / 3 : ℝ) • (T.indicatorMatrix * T.interCountMatrix)

/-- The `33 × 33` positive-semidefinite quadratic matrix
`M_ours = 108 • 1 + 54 • J - 3 • B₀ - B₀ * B₀`. -/
def deviationGramMatrix (T : TrianglePartition G) : Matrix (Fin 33) (Fin 33) ℝ :=
  (108 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + (54 : ℝ) • onesMatrix (Fin 33) -
    (3 : ℝ) • T.interCountMatrix - T.interCountMatrix * T.interCountMatrix

end Definitions

/-! ## Spectral helper lemmas for real symmetric (`IsHermitian`) matrices -/

section SpectralHelpers

theorem exists_eigenvalue_sq_gt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) (y : n → ℝ) (c : ℝ)
    (hy_norm : (∑ i : n, (y i) ^ 2) = 1)
    (hy_Ay : c < ∑ i : n, ((A *ᵥ y) i) ^ 2) :
    ∃ k : n, c < (hA.eigenvalues k) ^ 2 := by
  let e : (n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ n := (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm
  let b := hA.eigenvectorBasis
  let yE : EuclideanSpace ℝ n := e y
  let AyE : EuclideanSpace ℝ n := e (A *ᵥ y)
  have hnorm_yE : (∑ k : n, ((b.repr yE).ofLp k) ^ 2) = 1 := by
    have h1 := b.repr.norm_map yE
    have h2 : ‖b.repr yE‖ ^ 2 = ‖yE‖ ^ 2 := by rw [h1]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
    simpa [yE, e, Real.norm_eq_abs, sq_abs, hy_norm] using h2
  have hnorm_AyE : (∑ k : n, ((b.repr AyE).ofLp k) ^ 2) = ∑ i : n, ((A *ᵥ y) i) ^ 2 := by
    have h1 := b.repr.norm_map AyE
    have h2 : ‖b.repr AyE‖ ^ 2 = ‖AyE‖ ^ 2 := by rw [h1]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
    simpa [AyE, e, Real.norm_eq_abs, sq_abs] using h2
  have hcoord : ∀ k : n, (b.repr AyE).ofLp k = hA.eigenvalues k * (b.repr yE).ofLp k := by
    intro k
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [AyE, yE, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    have hsym : (∑ i : n, (b k).ofLp i * (A *ᵥ y) i) = ∑ j : n, (A *ᵥ (b k).ofLp) j * y j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hAij : A i j = A j i := by
        have ht := congr_fun (congr_fun hA j) i
        simpa [Matrix.conjTranspose_apply] using ht
      rw [hAij]; ring
    change (∑ i : n, (A *ᵥ y) i * (b k).ofLp i) = hA.eigenvalues k * ∑ j : n, y j * (b k).ofLp j
    have hl : (∑ i : n, (A *ᵥ y) i * (b k).ofLp i) = ∑ i : n, (b k).ofLp i * (A *ᵥ y) i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hl, hsym, hA.mulVec_eigenvectorBasis k]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  by_contra hall
  push Not at hall
  have hle : (∑ k : n, ((b.repr AyE).ofLp k) ^ 2) ≤ c * ∑ k : n, ((b.repr yE).ofLp k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hcoord k, mul_pow]
    exact mul_le_mul_of_nonneg_right (hall k) (sq_nonneg _)
  rw [hnorm_AyE, hnorm_yE, mul_one] at hle
  linarith

theorem eigenvector_norm_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : n) :
    (∑ i : n, ((hA.eigenvectorBasis k).ofLp i) ^ 2) = 1 := by
  have h1 : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
  have h2 : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

theorem eigenvector_dot_eq_zero_of_ne {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {k l : n} (hne : k ≠ l) :
    (∑ i : n, (hA.eigenvectorBasis k).ofLp i * (hA.eigenvectorBasis l).ofLp i) = 0 := by
  have h0 : inner ℝ (hA.eigenvectorBasis k) (hA.eigenvectorBasis l) = 0 :=
    hA.eigenvectorBasis.orthonormal.2 hne
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial] at h0
  convert h0 using 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem trace_eq_sum_orthonormalBasis_quad {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) :
    Matrix.trace M = ∑ k : n, ∑ i : n, (b k).ofLp i * (M *ᵥ (b k).ofLp) i := by
  let e : (n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ n := (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm
  have hdelta : ∀ i j : n,
      (∑ k : n, (b k).ofLp i * (b k).ofLp j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    let ei : EuclideanSpace ℝ n := e (Pi.single i 1)
    let ej : EuclideanSpace ℝ n := e (Pi.single j 1)
    have coord_eq : ∀ (x : n) (k : n),
        (b.repr (e (Pi.single x 1))).ofLp k = (b k).ofLp x := by
      intro x k
      rw [b.repr_apply_apply]
      simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hinner := b.repr.inner_map_map ei ej
    simp only [ei, ej, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial] at hinner
    have hlhs : (∑ k : n, (b.repr (e (Pi.single j 1))).ofLp k *
        (b.repr (e (Pi.single i 1))).ofLp k) =
        ∑ k : n, (b k).ofLp i * (b k).ofLp j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coord_eq i k, coord_eq j k, mul_comm]
    have hrhs : (∑ x : n, (Pi.single j (1 : ℝ)) x * (Pi.single i (1 : ℝ)) x) =
        if i = j then (1 : ℝ) else 0 := by
      by_cases hij : i = j
      · subst hij; simp [Pi.single_apply]
      · simp [Pi.single_apply, hij]
    change (∑ k : n, (b.repr (e (Pi.single j 1))).ofLp k *
        (b.repr (e (Pi.single i 1))).ofLp k) =
      ∑ x : n, (Pi.single j (1 : ℝ)) x * (Pi.single i (1 : ℝ)) x at hinner
    rw [hlhs, hrhs] at hinner
    exact hinner
  have hexp : (∑ k : n, ∑ i : n, (b k).ofLp i * (M *ᵥ (b k).ofLp) i) =
      ∑ i : n, ∑ j : n, M i j * ∑ k : n, (b k).ofLp i * (b k).ofLp j := by
    have h1 : ∀ k : n,
        (∑ i : n, (b k).ofLp i * (M *ᵥ (b k).ofLp) i) =
          ∑ i : n, ∑ j : n, M i j * ((b k).ofLp i * (b k).ofLp j) := by
      intro k
      refine Finset.sum_congr rfl fun i _ => ?_
      change (b k).ofLp i * (∑ j : n, M i j * (b k).ofLp j) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [hexp]
  simp_rw [hdelta]
  simp [Matrix.trace, Matrix.diag]

end SpectralHelpers

/-! ## Combinatorial and algebraic structure of a `33`-triangle partition -/

section ConwayPartitionProperties

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem biUnion_part_eq_univ (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G) :
    Finset.univ.biUnion T.part = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  have hpw : ((Finset.univ : Finset (Fin 33)) : Set (Fin 33)).PairwiseDisjoint T.part :=
    fun i _ j _ hij => T.pairwiseDisjoint hij
  rw [Finset.card_biUnion hpw]
  have h3 : ∀ i : Fin 33, (T.part i).card = 3 := fun i => (T.isThreeClique i).2
  simp [h3, hG.card_verts]

theorem exists_unique_part_mem (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G)
    (v : V) : ∃ i : Fin 33, v ∈ T.part i ∧ ∀ j : Fin 33, v ∈ T.part j → j = i := by
  have hmem : v ∈ Finset.univ.biUnion T.part := by
    rw [T.biUnion_part_eq_univ hG]; exact Finset.mem_univ v
  rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hvi⟩
  refine ⟨i, hvi, fun j hvj => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (T.pairwiseDisjoint hne) hvj hvi

/-- For `i ≠ j` and any vertex `u ∈ T.part i`, `u` has at most `1` neighbor in `T.part j`. -/
theorem card_part_inter_neighborFinset_le_one (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) {i j : Fin 33} (hij : i ≠ j) {u : V} (hu : u ∈ T.part i) :
    (T.part j ∩ G.neighborFinset u).card ≤ 1 := by
  by_contra hgt
  have hge2 : 1 < (T.part j ∩ G.neighborFinset u).card := by omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := Finset.one_lt_card.mp hge2
  obtain ⟨hv₁j, hv₁u⟩ := Finset.mem_inter.mp hv₁
  obtain ⟨hv₂j, hv₂u⟩ := Finset.mem_inter.mp hv₂
  have hadj12 : G.Adj v₁ v₂ := (T.isThreeClique j).1 hv₁j hv₂j hne12
  have hsub12 : ({v₁, v₂} : Finset V) ⊆ T.part j := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hv₁j
    · rw [Finset.mem_singleton.mp hx2]; exact hv₂j
  have hsdiff_card : (T.part j \ {v₁, v₂}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub12, (T.isThreeClique j).2,
      Finset.card_pair hne12]
  obtain ⟨v₃, hv₃_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hv₃_mem : v₃ ∈ T.part j \ {v₁, v₂} := by
    rw [hv₃_eq]; exact Finset.mem_singleton_self v₃
  obtain ⟨hv₃j, hv₃_not12⟩ := Finset.mem_sdiff.mp hv₃_mem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₃_not12
  have hadj13 : G.Adj v₁ v₃ := (T.isThreeClique j).1 hv₁j hv₃j (Ne.symm hv₃_not12.1)
  have hadj23 : G.Adj v₂ v₃ := (T.isThreeClique j).1 hv₂j hv₃j (Ne.symm hv₃_not12.2)
  have hu_ne_v₃ : u ≠ v₃ := fun heq =>
    Finset.disjoint_left.mp (T.pairwiseDisjoint hij) hu (heq ▸ hv₃j)
  have hu_comm : u ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
    Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hv₁u).symm,
       (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hv₂u).symm⟩
  have hv₃_comm : v₃ ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
    Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hadj13, (G.mem_neighborFinset _ _).mpr hadj23⟩
  have hpair_sub : ({u, v₃} : Finset V) ⊆ G.neighborFinset v₁ ∩ G.neighborFinset v₂ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hu_comm
    · rw [Finset.mem_singleton.mp hx2]; exact hv₃_comm
  have hle := Finset.card_le_card hpair_sub
  rw [Finset.card_pair hu_ne_v₃, hG.common_adj hadj12] at hle
  omega

/-- Inside its own triangle `T.part i`, every vertex `u ∈ T.part i` has `2` neighbors. -/
theorem card_part_inter_neighborFinset_self (T : TrianglePartition G) {i : Fin 33} {u : V}
    (hu : u ∈ T.part i) :
    (T.part i ∩ G.neighborFinset u).card = 2 := by
  have heq : T.part i ∩ G.neighborFinset u = (T.part i).erase u := by
    ext v
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    constructor
    · rintro ⟨hvi, hadj⟩
      exact ⟨hadj.ne.symm, hvi⟩
    · rintro ⟨hne, hvi⟩
      exact ⟨hvi, (T.isThreeClique i).1 hu hvi hne.symm⟩
  rw [heq, Finset.card_erase_of_mem hu, (T.isThreeClique i).2]

/-- `T.interEdgeCount i j` equals the sum over `u ∈ T.part i` of `(T.part j ∩ N(u)).card`. -/
theorem interEdgeCount_eq_sum_part (T : TrianglePartition G) (i j : Fin 33) :
    T.interEdgeCount i j = ∑ u ∈ T.part i, (T.part j ∩ G.neighborFinset u).card := by
  unfold interEdgeCount
  have hcard : ∀ u : V, (T.part j ∩ G.neighborFinset u).card =
      ((T.part j).filter fun v => G.Adj u v).card := by
    intro u
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hcard, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_product]

theorem interEdgeCount_self (T : TrianglePartition G) (i : Fin 33) :
    T.interEdgeCount i i = 6 := by
  rw [T.interEdgeCount_eq_sum_part i i]
  have h2 : ∀ u ∈ T.part i, (T.part i ∩ G.neighborFinset u).card = 2 :=
    fun u hu => T.card_part_inter_neighborFinset_self hu
  rw [Finset.sum_congr rfl h2, Finset.sum_const, (T.isThreeClique i).2]
  rfl

theorem interEdgeCount_le_three_of_ne (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G)
    {i j : Fin 33} (hij : i ≠ j) :
    T.interEdgeCount i j ≤ 3 := by
  rw [T.interEdgeCount_eq_sum_part i j]
  have hle : (∑ u ∈ T.part i, (T.part j ∩ G.neighborFinset u).card) ≤
      ∑ _u ∈ T.part i, 1 :=
    Finset.sum_le_sum fun u hu => T.card_part_inter_neighborFinset_le_one hG hij hu
  simpa [(T.isThreeClique i).2] using hle

/-- If `i ≠ j` are not adjacent in `T.partialPairGraph`, then `T.interEdgeCount i j` is `0` or `3`. -/
theorem interEdgeCount_eq_zero_or_three_of_not_adj (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) {i j : Fin 33} (hij : i ≠ j)
    (hnon : ¬ T.partialPairGraph.Adj i j) :
    T.interEdgeCount i j = 0 ∨ T.interEdgeCount i j = 3 := by
  have hle3 := T.interEdgeCount_le_three_of_ne hG hij
  have hnot12 : ¬ (T.interEdgeCount i j = 1 ∨ T.interEdgeCount i j = 2) :=
    fun h => hnon ⟨hij, h⟩
  omega

/-- Basic matrix entries and products of `U`, `B₀`, `W`, and `M_ours`. -/
theorem adjMatrix_mul_indicatorMatrix_apply (T : TrianglePartition G) (u : V) (j : Fin 33) :
    (G.adjMatrix ℝ * T.indicatorMatrix) u j = ((T.part j ∩ G.neighborFinset u).card : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ v : V, G.adjMatrix ℝ u v * T.indicatorMatrix v j =
      if v ∈ T.part j ∩ G.neighborFinset u then (1 : ℝ) else 0 := by
    intro v
    by_cases hvj : v ∈ T.part j <;> by_cases huv : G.Adj u v <;>
      simp [indicatorMatrix, SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset, hvj, huv]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 2
  ext v
  simp

omit [DecidableRel G.Adj] in
theorem indicatorMatrix_transpose_mul_self (T : TrianglePartition G) :
    T.indicatorMatrixᵀ * T.indicatorMatrix = (3 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ v : V, T.indicatorMatrixᵀ i v * T.indicatorMatrix v i =
        if v ∈ T.part i then (1 : ℝ) else 0 := by
      intro v
      by_cases hv : v ∈ T.part i <;> simp [indicatorMatrix, hv]
    simp_rw [h1]
    have hs : (∑ v : V, if v ∈ T.part i then (1 : ℝ) else 0) = ((T.part i).card : ℝ) := by
      simp
    rw [hs, (T.isThreeClique i).2]
    simp
  · have h0 : ∀ v : V, T.indicatorMatrixᵀ i v * T.indicatorMatrix v j = 0 := by
      intro v
      by_cases hvi : v ∈ T.part i
      · have hvj : v ∉ T.part j :=
          Finset.disjoint_left.mp (T.pairwiseDisjoint hij) hvi
        simp [indicatorMatrix, hvi, hvj]
      · simp [indicatorMatrix, hvi]
    simp_rw [h0]
    simp [Matrix.one_apply_ne hij]

omit [DecidableRel G.Adj] in
theorem onesMatrix_mul_indicatorMatrix (T : TrianglePartition G) :
    onesMatrix V * T.indicatorMatrix =
      Matrix.of fun (_ : V) (_ : Fin 33) => (3 : ℝ) := by
  ext u j
  rw [Matrix.mul_apply]
  have h1 : ∀ v : V, onesMatrix V u v * T.indicatorMatrix v j =
      if v ∈ T.part j then (1 : ℝ) else 0 := by
    intro v
    by_cases hv : v ∈ T.part j <;> simp [indicatorMatrix, hv]
  simp_rw [h1]
  have hs : (∑ v : V, if v ∈ T.part j then (1 : ℝ) else 0) = ((T.part j).card : ℝ) := by
    simp
  rw [hs, (T.isThreeClique j).2]
  norm_num

omit [DecidableRel G.Adj] in
theorem indicatorMatrix_transpose_mul_onesMatrix_mul_self (T : TrianglePartition G) :
    T.indicatorMatrixᵀ * onesMatrix V * T.indicatorMatrix =
      (9 : ℝ) • onesMatrix (Fin 33) := by
  rw [Matrix.mul_assoc, T.onesMatrix_mul_indicatorMatrix]
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul, mul_one]
  have h1 : ∀ v : V, T.indicatorMatrixᵀ i v * (3 : ℝ) =
      if v ∈ T.part i then (3 : ℝ) else 0 := by
    intro v
    by_cases hv : v ∈ T.part i <;> simp [indicatorMatrix, hv]
  change (∑ v : V, T.indicatorMatrixᵀ i v * (3 : ℝ)) = 9
  simp_rw [h1]
  rw [← Finset.sum_subset (Finset.subset_univ (T.part i))]
  · have hc : ∀ v ∈ T.part i, (if v ∈ T.part i then (3 : ℝ) else 0) = 3 :=
      fun v hv => by simp [hv]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, (T.isThreeClique i).2]
    norm_num
  · intro v _ hv; simp [hv]

theorem indicatorMatrix_mul_ones (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G) :
    T.indicatorMatrix * onesMatrix (Fin 33) =
      Matrix.of fun (_ : V) (_ : Fin 33) => (1 : ℝ) := by
  ext v j
  rw [Matrix.mul_apply]
  obtain ⟨i₀, hvi₀, huniq⟩ := T.exists_unique_part_mem hG v
  have h1 : ∀ i : Fin 33, T.indicatorMatrix v i * onesMatrix (Fin 33) i j =
      if i = i₀ then (1 : ℝ) else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [indicatorMatrix, hvi₀]
    · have hnot : v ∉ T.part i := fun h => hi (huniq i h)
      simp [indicatorMatrix, hnot, hi]
  simp_rw [h1]
  simp

theorem interCountMatrix_apply (T : TrianglePartition G) (i j : Fin 33) :
    T.interCountMatrix i j = (T.interEdgeCount i j : ℝ) := by
  unfold interCountMatrix
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h1 : ∀ u : V, T.indicatorMatrixᵀ i u * (G.adjMatrix ℝ * T.indicatorMatrix) u j =
      if u ∈ T.part i then ((T.part j ∩ G.neighborFinset u).card : ℝ) else 0 := by
    intro u
    rw [T.adjMatrix_mul_indicatorMatrix_apply u j]
    by_cases hu : u ∈ T.part i <;> simp [indicatorMatrix, hu]
  simp_rw [h1]
  rw [← Finset.sum_subset (Finset.subset_univ (T.part i))]
  · have hc : ∀ u ∈ T.part i,
        (if u ∈ T.part i then ((T.part j ∩ G.neighborFinset u).card : ℝ) else 0) =
          ((T.part j ∩ G.neighborFinset u).card : ℝ) := fun u hu => by simp [hu]
    rw [Finset.sum_congr rfl hc, T.interEdgeCount_eq_sum_part i j]
    push_cast
    rfl
  · intro u _ hu; simp [hu]

theorem interCountMatrix_transpose (T : TrianglePartition G) :
    T.interCountMatrixᵀ = T.interCountMatrix := by
  ext i j
  rw [Matrix.transpose_apply, T.interCountMatrix_apply, T.interCountMatrix_apply,
    T.interEdgeCount_comm j i]

theorem interCountMatrix_isHermitian (T : TrianglePartition G) :
    T.interCountMatrix.IsHermitian := by
  simpa [Matrix.IsHermitian] using T.interCountMatrix_transpose

theorem sum_interEdgeCount_row (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G)
    (i : Fin 33) :
    (∑ j : Fin 33, T.interEdgeCount i j) = 42 := by
  have hreal : (∑ j : Fin 33, (T.interEdgeCount i j : ℝ)) = 42 := by
    simp_rw [← T.interCountMatrix_apply]
    have hm : (T.interCountMatrix * onesMatrix (Fin 33)) i 0 =
        ∑ j : Fin 33, T.interCountMatrix i j := by
      simp [Matrix.mul_apply]
    rw [← hm]
    unfold interCountMatrix
    have hAU : G.adjMatrix ℝ * (T.indicatorMatrix * onesMatrix (Fin 33)) =
        Matrix.of fun (_ : V) (_ : Fin 33) => (14 : ℝ) := by
      rw [T.indicatorMatrix_mul_ones hG]
      have hJ : (Matrix.of fun (_ : V) (_ : Fin 33) => (1 : ℝ)) =
          onesMatrix V * Matrix.of fun (_ : V) (_ : Fin 33) => (1 / 99 : ℝ) := by
        ext u k
        rw [Matrix.mul_apply]
        simp [hG.card_verts]
      -- Direct degree calculation at each row `u : V`:
      ext u k
      rw [Matrix.mul_apply]
      have hd := degree_eq_fourteen hG u
      have hs : (∑ v : V, G.adjMatrix ℝ u v * (1 : ℝ)) = (G.degree u : ℝ) := by
        simp [SimpleGraph.adjMatrix_apply, SimpleGraph.degree, SimpleGraph.neighborFinset]
      change (∑ v : V, G.adjMatrix ℝ u v * (1 : ℝ)) = 14
      rw [hs, hd]
      norm_num
    have hassoc : T.indicatorMatrixᵀ * G.adjMatrix ℝ * T.indicatorMatrix * onesMatrix (Fin 33) =
        T.indicatorMatrixᵀ * (G.adjMatrix ℝ * (T.indicatorMatrix * onesMatrix (Fin 33))) := by
      simp [Matrix.mul_assoc]
    rw [hassoc, hAU, Matrix.mul_apply]
    have h1 : ∀ u : V, T.indicatorMatrixᵀ i u * (14 : ℝ) =
        if u ∈ T.part i then (14 : ℝ) else 0 := by
      intro u
      by_cases hu : u ∈ T.part i <;> simp [indicatorMatrix, hu]
    change (∑ u : V, T.indicatorMatrixᵀ i u * (14 : ℝ)) = 42
    simp_rw [h1]
    rw [← Finset.sum_subset (Finset.subset_univ (T.part i))]
    · have hc : ∀ u ∈ T.part i, (if u ∈ T.part i then (14 : ℝ) else 0) = 14 :=
        fun u hu => by simp [hu]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, (T.isThreeClique i).2]
      norm_num
    · intro u _ hu; simp [hu]
  exact_mod_cast hreal

theorem interCountMatrix_mul_ones (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G) :
    T.interCountMatrix * onesMatrix (Fin 33) = (42 : ℝ) • onesMatrix (Fin 33) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul, mul_one]
  simp_rw [onesMatrix_apply, mul_one, T.interCountMatrix_apply]
  exact_mod_cast T.sum_interEdgeCount_row hG i

theorem ones_mul_interCountMatrix (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G) :
    onesMatrix (Fin 33) * T.interCountMatrix = (42 : ℝ) • onesMatrix (Fin 33) := by
  have ht := congr_arg Matrix.transpose (T.interCountMatrix_mul_ones hG)
  rwa [Matrix.transpose_mul, onesMatrix_transpose, T.interCountMatrix_transpose,
    Matrix.transpose_smul, onesMatrix_transpose] at ht

/-- Every active triangle has degree at least `2` in `T.partialPairGraph` (by row-sum mod `3`). -/
theorem two_le_degree_of_mem_activeTriangles (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) {i : Fin 33} (hi : i ∈ T.activeTriangles) :
    2 ≤ T.partialPairGraph.degree i := by
  have hpos : 0 < T.partialPairGraph.degree i := (Finset.mem_filter.mp hi).2
  by_contra hlt2
  have hdeg1 : T.partialPairGraph.degree i = 1 := by omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hdeg1
  have hj₀_mem : j₀ ∈ T.partialPairGraph.neighborFinset i := by
    rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
  have hadj₀ : T.partialPairGraph.Adj i j₀ :=
    (T.partialPairGraph.mem_neighborFinset _ _).mp hj₀_mem
  have hne_ij₀ : i ≠ j₀ := hadj₀.1
  have hrow42 := T.sum_interEdgeCount_row hG i
  let rest : Finset (Fin 33) := (Finset.univ.erase i).erase j₀
  have hmem_ei : j₀ ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hne_ij₀.symm, Finset.mem_univ j₀⟩
  have hsplit : (∑ j : Fin 33, T.interEdgeCount i j) =
      T.interEdgeCount i i + T.interEdgeCount i j₀ + ∑ j ∈ rest, T.interEdgeCount i j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hmem_ei, add_assoc]
  have hmod_rest : (∑ j ∈ rest, T.interEdgeCount i j) % 3 = 0 := by
    have hall : ∀ j ∈ rest, T.interEdgeCount i j % 3 = 0 := by
      intro j hj
      obtain ⟨hnej₀, hjei⟩ := Finset.mem_erase.mp hj
      have hnei : i ≠ j := (Finset.mem_erase.mp hjei).1.symm
      have hnotN : j ∉ T.partialPairGraph.neighborFinset i := by
        rw [hj₀_eq]; simp [hnej₀]
      have hnon : ¬ T.partialPairGraph.Adj i j := fun h =>
        hnotN ((T.partialPairGraph.mem_neighborFinset _ _).mpr h)
      rcases T.interEdgeCount_eq_zero_or_three_of_not_adj hG hnei hnon with h0 | h3 <;> omega
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl hall, Finset.sum_const_zero]
    rfl
  rw [hsplit, T.interEdgeCount_self i] at hrow42
  rcases hadj₀.2 with h1 | h2 <;> omega

/-- Exact PSD identity `M_ours = 3 • (Wᵀ * W)`. -/
theorem deviationGramMatrix_eq_three_smul (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) :
    T.deviationGramMatrix = (3 : ℝ) • (T.deviationMatrixᵀ * T.deviationMatrix) := by
  have hUW : T.indicatorMatrixᵀ * T.deviationMatrix = 0 := by
    unfold deviationMatrix
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      T.indicatorMatrix_transpose_mul_self, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    norm_num
    exact sub_self T.interCountMatrix
  have hWW : T.deviationMatrixᵀ * T.deviationMatrix =
      T.indicatorMatrixᵀ * (G.adjMatrix ℝ * G.adjMatrix ℝ) * T.indicatorMatrix -
        (1 / 3 : ℝ) • (T.interCountMatrix * T.interCountMatrix) := by
    conv_lhs =>
      arg 1
      unfold deviationMatrix
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.transpose_smul,
      Matrix.transpose_mul, T.interCountMatrix_transpose]
    rw [Matrix.smul_mul, Matrix.mul_assoc T.interCountMatrix, hUW,
      Matrix.mul_zero, smul_zero, sub_zero]
    unfold deviationMatrix
    rw [Matrix.mul_sub, SimpleGraph.transpose_adjMatrix, Matrix.mul_smul]
    congr 1
    · simp [Matrix.mul_assoc]
    · congr 1
      simp only [← Matrix.mul_assoc]
      rfl
  rw [hWW, adjMatrix_mul_self_eq hG]
  have hexp : T.indicatorMatrixᵀ *
      ((12 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ + (2 : ℝ) • onesMatrix V) *
      T.indicatorMatrix =
      (36 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) - T.interCountMatrix +
        (18 : ℝ) • onesMatrix (Fin 33) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      T.indicatorMatrix_transpose_mul_self,
      T.indicatorMatrix_transpose_mul_onesMatrix_mul_self, smul_smul]
    norm_num
    rfl
  rw [hexp]
  unfold deviationGramMatrix
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Value of `W u j` on a vertex `u ∈ T.part i`. -/
theorem deviationMatrix_apply_of_mem (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G)
    {i : Fin 33} {u : V} (hu : u ∈ T.part i) (j : Fin 33) :
    T.deviationMatrix u j =
      ((T.part j ∩ G.neighborFinset u).card : ℝ) - (1 / 3 : ℝ) * (T.interEdgeCount i j : ℝ) := by
  unfold deviationMatrix
  rw [Matrix.sub_apply, Matrix.smul_apply, T.adjMatrix_mul_indicatorMatrix_apply,
    Matrix.mul_apply, smul_eq_mul]
  congr 2
  obtain ⟨i₀, hui₀, huniq⟩ := T.exists_unique_part_mem hG u
  have hi_eq : i = i₀ := huniq i hu
  subst hi_eq
  have h1 : ∀ k : Fin 33, T.indicatorMatrix u k * T.interCountMatrix k j =
      if k = i then (T.interEdgeCount i j : ℝ) else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [indicatorMatrix, hu, T.interCountMatrix_apply]
    · have hnot : u ∉ T.part k := fun h => hk (huniq k h)
      simp [indicatorMatrix, hnot, hk]
  simp_rw [h1]
  simp

/-- Fiberwise squared norm of `W · j` over `T.part i`: `2 / 3` when `H.Adj i j`, and `0` otherwise. -/
theorem sum_part_deviationMatrix_sq (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G)
    (i j : Fin 33) :
    (∑ u ∈ T.part i, (T.deviationMatrix u j) ^ 2) =
      if T.partialPairGraph.Adj i j then (2 / 3 : ℝ) else 0 := by
  have hval : ∀ u ∈ T.part i,
      (T.deviationMatrix u j) ^ 2 =
        (((T.part j ∩ G.neighborFinset u).card : ℝ) -
          (1 / 3 : ℝ) * (T.interEdgeCount i j : ℝ)) ^ 2 := by
    intro u hu
    rw [T.deviationMatrix_apply_of_mem hG hu j]
  rw [Finset.sum_congr rfl hval]
  by_cases hij : i = j
  · subst hij
    have hself : ∀ u ∈ T.part i,
        (((T.part i ∩ G.neighborFinset u).card : ℝ) -
          (1 / 3 : ℝ) * (T.interEdgeCount i i : ℝ)) ^ 2 = 0 := by
      intro u hu
      rw [T.card_part_inter_neighborFinset_self hu, T.interEdgeCount_self i]
      norm_num
    rw [Finset.sum_congr rfl hself, Finset.sum_const_zero]
    simp [SimpleGraph.irrefl]
  · -- For `i ≠ j`, each `c u := (T.part j ∩ N(u)).card ∈ {0, 1}`, so `(c u : ℝ)^2 = (c u : ℝ)`.

    have hc_sq : ∀ u ∈ T.part i,
        (((T.part j ∩ G.neighborFinset u).card : ℝ) -
          (1 / 3 : ℝ) * (T.interEdgeCount i j : ℝ)) ^ 2 =
        ((T.part j ∩ G.neighborFinset u).card : ℝ) -
          (2 / 3 : ℝ) * (T.interEdgeCount i j : ℝ) *
            ((T.part j ∩ G.neighborFinset u).card : ℝ) +
          (1 / 9 : ℝ) * (T.interEdgeCount i j : ℝ) ^ 2 := by
      intro u hu
      have hle1 := T.card_part_inter_neighborFinset_le_one hG hij hu
      have h01 : (T.part j ∩ G.neighborFinset u).card = 0 ∨
          (T.part j ∩ G.neighborFinset u).card = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0]; push_cast; ring
      · rw [h1]; push_cast; ring
    rw [Finset.sum_congr rfl hc_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, (T.isThreeClique i).2]
    have hsum_c : (∑ u ∈ T.part i, ((T.part j ∩ G.neighborFinset u).card : ℝ)) =
        (T.interEdgeCount i j : ℝ) := by
      rw [T.interEdgeCount_eq_sum_part i j]; push_cast; rfl
    rw [hsum_c]
    simp only [nsmul_eq_mul]
    by_cases hadj : T.partialPairGraph.Adj i j
    · simp only [hadj, ↓reduceIte]
      rcases hadj.2 with h1 | h2
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    · simp only [hadj, ↓reduceIte]
      rcases T.interEdgeCount_eq_zero_or_three_of_not_adj hG hij hadj with h0 | h3
      · rw [h0]; norm_num
      · rw [h3]; norm_num

/-- Also `W u j = 0` whenever `u ∈ T.part i` and `¬ T.partialPairGraph.Adj i j`. -/
theorem deviationMatrix_eq_zero_of_not_adj (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) {i j : Fin 33} (hnon : ¬ T.partialPairGraph.Adj i j)
    {u : V} (hu : u ∈ T.part i) :
    T.deviationMatrix u j = 0 := by
  have hsum := T.sum_part_deviationMatrix_sq hG i j
  simp only [hnon, ↓reduceIte] at hsum
  have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg _).mp hsum u hu
  exact sq_eq_zero_iff.mp hsq0

/-- Diagonal entries of `M_ours`: `M_ours j j = 2 * deg_H(j)`. -/
theorem deviationGramMatrix_diag (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G)
    (j : Fin 33) :
    T.deviationGramMatrix j j = (2 : ℝ) * (T.partialPairGraph.degree j : ℝ) := by
  rw [T.deviationGramMatrix_eq_three_smul hG, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  have hsq : ∀ u : V, T.deviationMatrixᵀ j u * T.deviationMatrix u j =
      (T.deviationMatrix u j) ^ 2 := fun u => by simp [Matrix.transpose_apply, sq]
  simp_rw [hsq]
  have hpw : ((Finset.univ : Finset (Fin 33)) : Set (Fin 33)).PairwiseDisjoint T.part :=
    fun a _ b _ hab => T.pairwiseDisjoint hab
  conv_lhs =>
    arg 2; arg 1
    rw [← T.biUnion_part_eq_univ hG]
  rw [Finset.sum_biUnion hpw]
  simp_rw [T.sum_part_deviationMatrix_sq hG _ j]
  have hsym : ∀ i : Fin 33,
      (if T.partialPairGraph.Adj i j then (2 / 3 : ℝ) else 0) =
        (2 / 3 : ℝ) * if i ∈ T.partialPairGraph.neighborFinset j then (1 : ℝ) else 0 := by
    intro i
    by_cases h : T.partialPairGraph.Adj i j
    · have hm : i ∈ T.partialPairGraph.neighborFinset j :=
        (T.partialPairGraph.mem_neighborFinset _ _).mpr h.symm
      simp [h, hm]
    · have hm : i ∉ T.partialPairGraph.neighborFinset j := fun hmem =>
        h ((T.partialPairGraph.mem_neighborFinset _ _).mp hmem).symm
      simp [h, hm]
  simp_rw [hsym, ← Finset.mul_sum]
  have hcard : (∑ i : Fin 33, if i ∈ T.partialPairGraph.neighborFinset j then (1 : ℝ) else 0) =
      (T.partialPairGraph.degree j : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_univ_mem, SimpleGraph.card_neighborFinset_eq_degree]
  rw [hcard]
  ring

/-- Trace of `M_ours`: `trace(M_ours) = 4 * T.partialPairCount`. -/
theorem trace_deviationGramMatrix (hG : IsConwayNinetyNineGraph G) (T : TrianglePartition G) :
    Matrix.trace T.deviationGramMatrix = (4 : ℝ) * (T.partialPairCount : ℝ) := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [T.deviationGramMatrix_diag hG]
  rw [← Finset.mul_sum]
  have hsum : (∑ j : Fin 33, (T.partialPairGraph.degree j : ℝ)) =
      (2 : ℝ) * (T.partialPairCount : ℝ) := by
    unfold partialPairCount
    exact_mod_cast T.partialPairGraph.sum_degrees_eq_twice_card_edges
  rw [hsum]
  ring

/-- Every pure triangle `j ∈ T.pureTriangles` annihilates `W` and `M_ours`. -/
theorem deviationMatrix_col_zero_of_mem_pureTriangles (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) {j : Fin 33} (hj : j ∈ T.pureTriangles) (u : V) :
    T.deviationMatrix u j = 0 := by
  obtain ⟨i, hui, _⟩ := T.exists_unique_part_mem hG u
  have hdeg0 : T.partialPairGraph.degree j = 0 := (Finset.mem_filter.mp hj).2
  have hnon : ¬ T.partialPairGraph.Adj i j := by
    intro hadj
    have hmem : i ∈ T.partialPairGraph.neighborFinset j :=
      (T.partialPairGraph.mem_neighborFinset _ _).mpr hadj.symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg0
    have hemp : T.partialPairGraph.neighborFinset j = ∅ := Finset.card_eq_zero.mp hdeg0
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  exact T.deviationMatrix_eq_zero_of_not_adj hG hnon hui

theorem deviationGramMatrix_zero_of_mem_pureTriangles (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) {i : Fin 33} (hi : i ∈ T.pureTriangles) (k : Fin 33) :
    T.deviationGramMatrix i k = 0 ∧ T.deviationGramMatrix k i = 0 := by
  rw [T.deviationGramMatrix_eq_three_smul hG]
  constructor
  · simp [Matrix.mul_apply, Matrix.transpose_apply,
      T.deviationMatrix_col_zero_of_mem_pureTriangles hG hi]
  · simp [Matrix.mul_apply, Matrix.transpose_apply,
      T.deviationMatrix_col_zero_of_mem_pureTriangles hG hi]

/-! ## Proof of `T.pureTriangles.card ≤ 21` and `12 ≤ T.activeTriangles.card` -/

/-- The `3`-edge graph on `T.pureTriangles`: two distinct pure triangles are adjacent iff `3`
edges join them in `G`. -/
def pureThreeEdgeGraph (T : TrianglePartition G) :
    SimpleGraph { i : Fin 33 // i ∈ T.pureTriangles } where
  Adj i j := i ≠ j ∧ T.interEdgeCount i.1 j.1 = 3
  symm := ⟨fun i j ⟨hne, h⟩ => ⟨hne.symm, by rwa [T.interEdgeCount_comm j.1 i.1]⟩⟩
  loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩

instance (T : TrianglePartition G) : DecidableRel T.pureThreeEdgeGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ _))

/-- The `-12`-eigenspace `ker(12 • 1 + B₀)` of `T.interCountMatrix` on `Fin 33 → ℝ`. -/
def negTwelveEigenspace (T : TrianglePartition G) : Submodule ℝ (Fin 33 → ℝ) :=
  LinearMap.ker ((12 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + T.interCountMatrix).mulVecLin

/-- `dim ker(12 • 1 + B₀) ≤ 6`, proved via the compressed `-4`-projector
`X_proj = (1 / 3) • (Uᵀ * negFourProjector G * U)` of trace `44 / 7 < 7`. -/
theorem finrank_negTwelveEigenspace_le_six (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) :
    Module.finrank ℝ T.negTwelveEigenspace ≤ 6 := by
  let X_proj : Matrix (Fin 33) (Fin 33) ℝ :=
    (1 / 21 : ℝ) • ((9 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) +
      onesMatrix (Fin 33) - T.interCountMatrix)
  have hX_eq : X_proj =
      (1 / 3 : ℝ) • (T.indicatorMatrixᵀ * negFourProjector G * T.indicatorMatrix) := by
    unfold negFourProjector
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.add_mul, Matrix.sub_mul, Matrix.mul_one,
      T.indicatorMatrix_transpose_mul_self,
      T.indicatorMatrix_transpose_mul_onesMatrix_mul_self, smul_smul]
    ext i j
    simp only [X_proj, interCountMatrix, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      smul_eq_mul]
    ring
  have hX_symm : X_proj.IsHermitian := by
    change X_projᵀ = X_proj
    simp only [X_proj, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_one, onesMatrix_transpose, T.interCountMatrix_transpose]
  have hX_psd : ∀ x : Fin 33 → ℝ, 0 ≤ ∑ i : Fin 33, ∑ j : Fin 33, x i * X_proj i j * x j := by
    intro x
    have hP_sq : negFourProjector G = (negFourProjector G)ᵀ * negFourProjector G := by
      rw [negFourProjector_transpose, negFourProjector_mul_self hG]
    let y : V → ℝ := (negFourProjector G * T.indicatorMatrix) *ᵥ x
    have hquad : (∑ i : Fin 33, ∑ j : Fin 33, x i * X_proj i j * x j) =
        (1 / 3 : ℝ) * ∑ u : V, (y u) ^ 2 := by
      have hX_y : X_proj = (1 / 3 : ℝ) •
          ((negFourProjector G * T.indicatorMatrix)ᵀ *
            (negFourProjector G * T.indicatorMatrix)) := by
        rw [hX_eq]
        congr 1
        nth_rw 1 [hP_sq]
        rw [Matrix.transpose_mul]
        simp [Matrix.mul_assoc]
      let M := negFourProjector G * T.indicatorMatrix
      change (∑ i : Fin 33, ∑ j : Fin 33, x i * X_proj i j * x j) =
        (1 / 3 : ℝ) * ∑ u : V, ((M *ᵥ x) u) ^ 2
      rw [hX_y]
      calc
        (∑ i : Fin 33, ∑ j : Fin 33, x i * ((1 / 3 : ℝ) • (Mᵀ * M)) i j * x j)
          = (1 / 3 : ℝ) * ∑ i : Fin 33, ∑ j : Fin 33, ∑ u : V,
              (M u i * x i) * (M u j * x j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
              rw [show (1 / 3 : ℝ) * ∑ u : V, (M u i * x i) * (M u j * x j) =
                ∑ u : V, (1 / 3 : ℝ) * ((M u i * x i) * (M u j * x j)) from
                  Finset.mul_sum _ _ _]
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by ring
        _ = (1 / 3 : ℝ) * ∑ u : V, ((M *ᵥ x) u) ^ 2 := by
              congr 1
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext j
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              change _ = (∑ i : Fin 33, M u i * x i) ^ 2
              rw [sq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
    rw [hquad]
    have hnn : 0 ≤ ∑ u : V, (y u) ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
    linarith
  have hX_trace : Matrix.trace X_proj = 44 / 7 := by
    simp only [X_proj, Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply_eq, onesMatrix_apply, T.interCountMatrix_apply,
      T.interEdgeCount_self, smul_eq_mul]
    norm_num
  -- Eigenvalues of `X_proj` are nonnegative, and at most `6` of them can equal `1`!
  let b := hX_symm.eigenvectorBasis
  have heig_nonneg : ∀ k : Fin 33, 0 ≤ hX_symm.eigenvalues k := by
    intro k
    have h0 := hX_psd (b k).ofLp
    have hquad_k : (∑ i : Fin 33, ∑ j : Fin 33, (b k).ofLp i * X_proj i j * (b k).ofLp j) =
        hX_symm.eigenvalues k := by
      have h1 : ∀ i : Fin 33,
          (∑ j : Fin 33, (b k).ofLp i * X_proj i j * (b k).ofLp j) =
            (b k).ofLp i * (X_proj *ᵥ (b k).ofLp) i := by
        intro i
        change _ = (b k).ofLp i * ∑ j : Fin 33, X_proj i j * (b k).ofLp j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hmv : X_proj *ᵥ (b k).ofLp = hX_symm.eigenvalues k • (b k).ofLp :=
        hX_symm.mulVec_eigenvectorBasis k
      have hn1 : (∑ i : Fin 33, ((b k).ofLp i) ^ 2) = 1 :=
        eigenvector_norm_sq_eq_one hX_symm k
      simp_rw [h1, hmv, Pi.smul_apply, smul_eq_mul]
      have h2 : ∀ i : Fin 33, (b k).ofLp i * (hX_symm.eigenvalues k * (b k).ofLp i) =
          hX_symm.eigenvalues k * ((b k).ofLp i) ^ 2 := fun i => by ring
      simp_rw [h2, ← Finset.mul_sum, hn1, mul_one]
    linarith
  let Pos1 : Finset (Fin 33) := by
    classical
    exact Finset.univ.filter fun k : Fin 33 => hX_symm.eigenvalues k = 1
  have hPos1_card : Pos1.card ≤ 6 := by
    classical
    have htr := hX_symm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    rw [hX_trace] at htr
    have hsub_sum : (∑ k ∈ Pos1, hX_symm.eigenvalues k) ≤ ∑ k : Fin 33, hX_symm.eigenvalues k :=
      Finset.sum_le_univ_sum_of_nonneg heig_nonneg
    have hPos1_sum : (∑ k ∈ Pos1, hX_symm.eigenvalues k) = (Pos1.card : ℝ) := by
      have h1 : ∀ k ∈ Pos1, hX_symm.eigenvalues k = 1 := fun k hk => (Finset.mem_filter.mp hk).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const]
      simp
    have hlt7 : (Pos1.card : ℝ) < 7 := by linarith
    have hlt_nat : Pos1.card < 7 := by exact_mod_cast hlt7
    omega
  -- Every `v ∈ T.negTwelveEigenspace` satisfies `X_proj *ᵥ v = v`.
  have hX_fix : ∀ v ∈ T.negTwelveEigenspace, X_proj *ᵥ v = v := by
    intro v hv
    change ((12 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + T.interCountMatrix) *ᵥ v = 0 at hv
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    have hBv : T.interCountMatrix *ᵥ v = (-12 : ℝ) • v := by
      ext i
      have hi := congr_fun hv i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linarith
    have hsum_v : (∑ j : Fin 33, v j) = 0 := by
      have h42 : (∑ i : Fin 33, (T.interCountMatrix *ᵥ v) i) = (42 : ℝ) * ∑ j : Fin 33, v j := by
        change (∑ i : Fin 33, ∑ j : Fin 33, T.interCountMatrix i j * v j) = _
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        have hcol := congr_fun (congr_fun (T.ones_mul_interCountMatrix hG) 0) j
        simpa [Matrix.mul_apply] using hcol
      rw [hBv] at h42
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h42
      linarith
    ext i
    change (∑ j : Fin 33, X_proj i j * v j) = v i
    have hentry : ∀ j : Fin 33,
        X_proj i j * v j =
          (1 / 21 : ℝ) * ((9 : ℝ) * (1 : Matrix (Fin 33) (Fin 33) ℝ) i j * v j +
            v j - T.interCountMatrix i j * v j) := by
      intro j
      simp only [X_proj, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, onesMatrix_apply,
        smul_eq_mul]
      ring
    simp_rw [hentry, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ j : Fin 33, (9 : ℝ) * (1 : Matrix (Fin 33) (Fin 33) ℝ) i j * v j) = 9 * v i := by
      have h1 : ∀ j : Fin 33,
          (9 : ℝ) * (1 : Matrix (Fin 33) (Fin 33) ℝ) i j * v j =
            if j = i then 9 * v i else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Matrix.one_apply_ne (Ne.symm hj), hj]
      simp_rw [h1]
      simp
    have hs3 : (∑ j : Fin 33, T.interCountMatrix i j * v j) = -12 * v i := by
      have hi := congr_fun hBv i
      simpa [Matrix.mulVec, dotProduct] using hi
    rw [hs1, hsum_v, hs3]
    ring
  -- Map `T.negTwelveEigenspace` injectively into `{ k // k ∈ Pos1 } → ℝ` via `b.repr`!
  classical
  let e : (Fin 33 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 33) :=
    (WithLp.linearEquiv 2 ℝ (Fin 33 → ℝ)).symm
  let projMap : T.negTwelveEigenspace →ₗ[ℝ] ({ k : Fin 33 // k ∈ Pos1 } → ℝ) :=
    { toFun := fun v k => (b.repr (e v.1)).ofLp k.1
      map_add' := fun v₁ v₂ => by ext k; simp
      map_smul' := fun r v => by ext k; simp }
  have hproj_inj : Function.Injective projMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hall_coord : ∀ k : Fin 33, (b.repr (e v.1)).ofLp k = 0 := by
      intro k
      by_cases hk : k ∈ Pos1
      · exact congr_fun hv ⟨k, hk⟩
      · have hne1 : hX_symm.eigenvalues k ≠ 1 := fun h =>
          hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        have hfix := hX_fix v.1 v.2
        have hinner : (b.repr (e v.1)).ofLp k =
            hX_symm.eigenvalues k * (b.repr (e v.1)).ofLp k := by
          rw [b.repr_apply_apply]
          simp only [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
          have hsym : (∑ i : Fin 33, v.1 i * (b k).ofLp i) =
              ∑ j : Fin 33, (X_proj *ᵥ (b k).ofLp) j * v.1 j := by
            conv_lhs =>
              arg 2; ext i
              rw [← hfix]
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hXij : X_proj i j = X_proj j i :=
              congr_fun (congr_fun (show X_projᵀ = X_proj from hX_symm) j) i
            rw [hXij]; ring
          have hmv : X_proj *ᵥ (b k).ofLp = hX_symm.eigenvalues k • (b k).ofLp :=
            hX_symm.mulVec_eigenvectorBasis k
          change (∑ i : Fin 33, v.1 i * (b k).ofLp i) =
            hX_symm.eigenvalues k * ∑ i : Fin 33, v.1 i * (b k).ofLp i
          nth_rw 1 [hsym]
          rw [hmv]
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have h0 : (hX_symm.eigenvalues k - 1) * (b.repr (e v.1)).ofLp k = 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)
    have hrepr0 : b.repr (e v.1) = 0 := by
      ext k; exact hall_coord k
    have he0 : e v.1 = 0 := b.repr.injective (by rw [hrepr0, map_zero])
    have hv0 : v.1 = 0 := e.injective (by rw [he0, map_zero])
    exact Subtype.ext hv0
  have hle := LinearMap.finrank_le_finrank_of_injective hproj_inj
  rw [Module.finrank_pi, Fintype.card_coe] at hle
  exact le_trans hle hPos1_card

/-- If `finrank ℝ T.negTwelveEigenspace ≤ 5`, at most `15` triangles are pure. -/
theorem card_pureTriangles_le_fifteen_of_finrank_le_five (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) (hdim5 : Module.finrank ℝ T.negTwelveEigenspace ≤ 5) :
    T.pureTriangles.card ≤ 15 := by
  let I₀ := { i : Fin 33 // i ∈ T.pureTriangles }
  let H₀ : SimpleGraph I₀ := T.pureThreeEdgeGraph
  let W₀ : Matrix I₀ (Fin 33) ℝ :=
    Matrix.of fun i k =>
      (9 : ℝ) * (1 : Matrix (Fin 33) (Fin 33) ℝ) i.1 k + 1 - T.interCountMatrix i.1 k
  have hB_pure : ∀ i j : I₀,
      T.interCountMatrix i.1 j.1 =
        (6 : ℝ) * (1 : Matrix I₀ I₀ ℝ) i j + (3 : ℝ) * H₀.adjMatrix ℝ i j := by
    intro i j
    rw [T.interCountMatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp [T.interEdgeCount_self, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl]
    · have hne_val : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have hdeg0 : T.partialPairGraph.degree i.1 = 0 := (Finset.mem_filter.mp i.2).2
      have hnon : ¬ T.partialPairGraph.Adj i.1 j.1 := by
        intro hadj
        have hmem : j.1 ∈ T.partialPairGraph.neighborFinset i.1 :=
          (T.partialPairGraph.mem_neighborFinset _ _).mpr hadj
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg0
        rw [Finset.card_eq_zero.mp hdeg0] at hmem
        exact Finset.notMem_empty _ hmem
      rcases T.interEdgeCount_eq_zero_or_three_of_not_adj hG hne_val hnon with h0 | h3
      · have hnotH₀ : ¬ H₀.Adj i j := fun ⟨_, h⟩ => by omega
        simp [Matrix.one_apply_ne hij, SimpleGraph.adjMatrix_apply, hnotH₀, h0]
      · have hH₀ : H₀.Adj i j := ⟨hij, h3⟩
        simp [Matrix.one_apply_ne hij, SimpleGraph.adjMatrix_apply, hH₀, h3]
  have hrows : ∀ i : I₀, W₀ i ∈ T.negTwelveEigenspace := by
    intro i
    change ((12 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + T.interCountMatrix) *ᵥ (W₀ i) = 0
    ext k
    change (∑ l : Fin 33,
      ((12 : ℝ) * (1 : Matrix (Fin 33) (Fin 33) ℝ) k l + T.interCountMatrix k l) *
        ((9 : ℝ) * (1 : Matrix (Fin 33) (Fin 33) ℝ) i.1 l + 1 - T.interCountMatrix i.1 l)) = 0
    have hM0 : T.deviationGramMatrix k i.1 = 0 :=
      (T.deviationGramMatrix_zero_of_mem_pureTriangles hG i.2 k).2
    -- Notice `((12 • 1 + B₀) * (9 • 1 + J - B₀)) k i.1 = M_ours k i.1 = 0`!
    have hprod : ((12 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + T.interCountMatrix) *
        ((9 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + onesMatrix (Fin 33) -
          T.interCountMatrix) = T.deviationGramMatrix := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        T.interCountMatrix_mul_ones hG]
      unfold deviationGramMatrix
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply,
        smul_eq_mul]
      ring
    have hk_eq : (∑ l : Fin 33,
        ((12 : ℝ) * (1 : Matrix (Fin 33) (Fin 33) ℝ) k l + T.interCountMatrix k l) *
          ((9 : ℝ) * (1 : Matrix (Fin 33) (Fin 33) ℝ) i.1 l + 1 - T.interCountMatrix i.1 l)) =
        (((12 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + T.interCountMatrix) *
          ((9 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + onesMatrix (Fin 33) -
            T.interCountMatrix)) k i.1 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hsym_one : (1 : Matrix (Fin 33) (Fin 33) ℝ) i.1 l =
          (1 : Matrix (Fin 33) (Fin 33) ℝ) l i.1 := by
        by_cases h : i.1 = l
        · subst h; rfl
        · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
      have hsym_B : T.interCountMatrix i.1 l = T.interCountMatrix l i.1 :=
        congr_fun (congr_fun T.interCountMatrix_transpose l) i.1
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply,
        smul_eq_mul, hsym_one, hsym_B]
    rw [hk_eq, hprod, hM0]
  have hWW : W₀ * W₀ᵀ = (21 : ℝ) • pureGramMatrix H₀ := by
    let Q : Matrix (Fin 33) (Fin 33) ℝ :=
      (9 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + onesMatrix (Fin 33) - T.interCountMatrix
    have hQ_sq : Q * Q =
        (189 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + (21 : ℝ) • onesMatrix (Fin 33) -
          (21 : ℝ) • T.interCountMatrix - T.deviationGramMatrix := by
      have hJJ : onesMatrix (Fin 33) * onesMatrix (Fin 33) = (33 : ℝ) • onesMatrix (Fin 33) := by
        ext a b; simp [Matrix.mul_apply]
      dsimp only [Q]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        hJJ, T.interCountMatrix_mul_ones hG, T.ones_mul_interCountMatrix hG]
      unfold deviationGramMatrix
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply,
        smul_eq_mul]
      ring
    have hQ_symm : Qᵀ = Q := by
      simp only [Q, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, onesMatrix_transpose, T.interCountMatrix_transpose]
    ext i j
    have hij_prod : (W₀ * W₀ᵀ) i j = (Q * Q) i.1 j.1 := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hQk : Q k j.1 = Q j.1 k := congr_fun (congr_fun hQ_symm j.1) k
      rw [hQk]
      simp [W₀, Q]
    rw [hij_prod, hQ_sq]
    have hM0 : T.deviationGramMatrix i.1 j.1 = 0 :=
      (T.deviationGramMatrix_zero_of_mem_pureTriangles hG i.2 j.1).1
    have hone_ij : (1 : Matrix (Fin 33) (Fin 33) ℝ) i.1 j.1 = (1 : Matrix I₀ I₀ ℝ) i j := by
      by_cases h : i = j
      · subst h; simp
      · have hv : i.1 ≠ j.1 := fun hv => h (Subtype.ext hv)
        simp [h, hv]
    rw [pureGramMatrix_eq]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hone_ij,
      onesMatrix_apply, hB_pure i j, hM0, smul_eq_mul]
    ring
  have hle := pure_gram_card_le_fifteen_of_rank_le_five H₀ W₀ T.negTwelveEigenspace hrows hdim5 hWW
  rwa [Fintype.card_coe] at hle

/-- **Pure-Triangle Upper Bound (`p₀ ≤ 21`)**: in any `33`-triangle partition `T` of a putative
Conway 99-graph, at most `21` triangles are pure (isolated in `T.partialPairGraph`). -/
theorem card_pureTriangles_le_twenty_one (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) :
    T.pureTriangles.card ≤ 21 := by
  let I₀ := { i : Fin 33 // i ∈ T.pureTriangles }
  let S := { u : Fin 33 // u ∈ T.activeTriangles }
  let H₀ : SimpleGraph I₀ := T.pureThreeEdgeGraph
  let W₀ : Matrix I₀ (Fin 33) ℝ :=
    Matrix.of fun i k =>
      (9 : ℝ) * (1 : Matrix (Fin 33) (Fin 33) ℝ) i.1 k + 1 - T.interCountMatrix i.1 k
  have hnot_adj_pure : ∀ (i : I₀) (k : Fin 33), i.1 ≠ k → ¬ T.partialPairGraph.Adj i.1 k := by
    intro i k _ hadj
    have hdeg0 : T.partialPairGraph.degree i.1 = 0 := (Finset.mem_filter.mp i.2).2
    have hmem : k ∈ T.partialPairGraph.neighborFinset i.1 :=
      (T.partialPairGraph.mem_neighborFinset _ _).mpr hadj
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg0
    rw [Finset.card_eq_zero.mp hdeg0] at hmem
    exact Finset.notMem_empty _ hmem
  have hB_pure : ∀ i j : I₀,
      T.interCountMatrix i.1 j.1 =
        (6 : ℝ) * (1 : Matrix I₀ I₀ ℝ) i j + (3 : ℝ) * H₀.adjMatrix ℝ i j := by
    intro i j
    rw [T.interCountMatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp [T.interEdgeCount_self, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl]
    · have hne_val : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      rcases T.interEdgeCount_eq_zero_or_three_of_not_adj hG hne_val
          (hnot_adj_pure i j.1 hne_val) with h0 | h3
      · have hnotH₀ : ¬ H₀.Adj i j := fun ⟨_, h⟩ => by omega
        simp [Matrix.one_apply_ne hij, SimpleGraph.adjMatrix_apply, hnotH₀, h0]
      · have hH₀ : H₀.Adj i j := ⟨hij, h3⟩
        simp [Matrix.one_apply_ne hij, SimpleGraph.adjMatrix_apply, hH₀, h3]
  have hrows : ∀ i : I₀, W₀ i ∈ T.negTwelveEigenspace := by
    intro i
    change ((12 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + T.interCountMatrix) *ᵥ (W₀ i) = 0
    ext k
    have hM0 : T.deviationGramMatrix k i.1 = 0 :=
      (T.deviationGramMatrix_zero_of_mem_pureTriangles hG i.2 k).2
    have hprod : ((12 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + T.interCountMatrix) *
        ((9 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + onesMatrix (Fin 33) -
          T.interCountMatrix) = T.deviationGramMatrix := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        T.interCountMatrix_mul_ones hG]
      unfold deviationGramMatrix
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply,
        smul_eq_mul]
      ring
    have hk_eq : (((12 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + T.interCountMatrix) *ᵥ
        (W₀ i)) k =
        (((12 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + T.interCountMatrix) *
          ((9 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + onesMatrix (Fin 33) -
            T.interCountMatrix)) k i.1 := by
      rw [Matrix.mul_apply]
      change (∑ l : Fin 33, _ * _) = _
      refine Finset.sum_congr rfl fun l _ => ?_
      have hsym_one : (1 : Matrix (Fin 33) (Fin 33) ℝ) i.1 l =
          (1 : Matrix (Fin 33) (Fin 33) ℝ) l i.1 := by
        by_cases h : i.1 = l
        · subst h; rfl
        · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
      have hsym_B : T.interCountMatrix i.1 l = T.interCountMatrix l i.1 :=
        congr_fun (congr_fun T.interCountMatrix_transpose l) i.1
      simp only [W₀, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        onesMatrix_apply, smul_eq_mul, hsym_one, hsym_B]
    rw [hk_eq, hprod, hM0]
    rfl
  have hWW : W₀ * W₀ᵀ = (21 : ℝ) • pureGramMatrix H₀ := by
    let Q : Matrix (Fin 33) (Fin 33) ℝ :=
      (9 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + onesMatrix (Fin 33) - T.interCountMatrix
    have hQ_sq : Q * Q =
        (189 : ℝ) • (1 : Matrix (Fin 33) (Fin 33) ℝ) + (21 : ℝ) • onesMatrix (Fin 33) -
          (21 : ℝ) • T.interCountMatrix - T.deviationGramMatrix := by
      have hJJ : onesMatrix (Fin 33) * onesMatrix (Fin 33) = (33 : ℝ) • onesMatrix (Fin 33) := by
        ext a b; simp [Matrix.mul_apply]
      dsimp only [Q]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        hJJ, T.interCountMatrix_mul_ones hG, T.ones_mul_interCountMatrix hG]
      unfold deviationGramMatrix
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply,
        smul_eq_mul]
      ring
    have hQ_symm : Qᵀ = Q := by
      simp only [Q, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, onesMatrix_transpose, T.interCountMatrix_transpose]
    ext i j
    have hij_prod : (W₀ * W₀ᵀ) i j = (Q * Q) i.1 j.1 := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hQk : Q k j.1 = Q j.1 k := congr_fun (congr_fun hQ_symm j.1) k
      rw [hQk]
      simp [W₀, Q]
    rw [hij_prod, hQ_sq]
    have hM0 : T.deviationGramMatrix i.1 j.1 = 0 :=
      (T.deviationGramMatrix_zero_of_mem_pureTriangles hG i.2 j.1).1
    have hone_ij : (1 : Matrix (Fin 33) (Fin 33) ℝ) i.1 j.1 = (1 : Matrix I₀ I₀ ℝ) i j := by
      by_cases h : i = j
      · subst h; simp
      · have hv : i.1 ≠ j.1 := fun hv => h (Subtype.ext hv)
        simp [h, hv]
    rw [pureGramMatrix_eq]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hone_ij,
      onesMatrix_apply, hB_pure i j, hM0, smul_eq_mul]
    ring
  have hdim6 := T.finrank_negTwelveEigenspace_le_six hG
  obtain ⟨f, hf⟩ := pure_gram_embeds_in_cubicSurface H₀ W₀ T.negTwelveEigenspace hrows hdim6 hWW
  -- Construct `C₀ : Matrix I₀ S ℝ` (`C₀ i u = (1 / 3) * B₀ i.1 u.1 ∈ {0, 1}`) and verify `hAC`!
  let C₀ : Matrix I₀ S ℝ := Matrix.of fun i u => (1 / 3 : ℝ) * T.interCountMatrix i.1 u.1
  have hC_bin : ∀ (i : I₀) (u : S), C₀ i u = 0 ∨ C₀ i u = 1 := by
    intro i u
    have hne : i.1 ≠ u.1 := fun heq =>
      Finset.disjoint_left.mp T.disjoint_pureTriangles_activeTriangles i.2 (heq ▸ u.2)
    dsimp only [C₀]
    rw [Matrix.of_apply, T.interCountMatrix_apply]
    rcases T.interEdgeCount_eq_zero_or_three_of_not_adj hG hne (hnot_adj_pure i u.1 hne) with h0 | h3
    · left; rw [h0]; norm_num
    · right; rw [h3]; norm_num
  have hAC : H₀.adjMatrix ℝ * H₀.adjMatrix ℝ + C₀ * C₀ᵀ =
      (6 : ℝ) • (1 : Matrix I₀ I₀ ℝ) + (6 : ℝ) • onesMatrix I₀ -
        (5 : ℝ) • H₀.adjMatrix ℝ := by
    ext i j
    have hM0 : T.deviationGramMatrix i.1 j.1 = 0 :=
      (T.deviationGramMatrix_zero_of_mem_pureTriangles hG i.2 j.1).1
    unfold deviationGramMatrix at hM0
    -- Split `(B₀ * B₀) i.1 j.1` across `T.pureTriangles` and `T.activeTriangles`!
    have hB_sq : (T.interCountMatrix * T.interCountMatrix) i.1 j.1 =
        (36 : ℝ) * (1 : Matrix I₀ I₀ ℝ) i j + (36 : ℝ) * H₀.adjMatrix ℝ i j +
          (9 : ℝ) * (H₀.adjMatrix ℝ * H₀.adjMatrix ℝ) i j +
          (9 : ℝ) * (C₀ * C₀ᵀ) i j := by
      rw [Matrix.mul_apply, ← T.pureTriangles_union_activeTriangles,
        Finset.sum_union T.disjoint_pureTriangles_activeTriangles]
      have hpure_sum : (∑ k ∈ T.pureTriangles,
          T.interCountMatrix i.1 k * T.interCountMatrix k j.1) =
          (36 : ℝ) * (1 : Matrix I₀ I₀ ℝ) i j + (36 : ℝ) * H₀.adjMatrix ℝ i j +
            (9 : ℝ) * (H₀.adjMatrix ℝ * H₀.adjMatrix ℝ) i j := by
        rw [← Finset.sum_attach (s := T.pureTriangles)]
        have hterm : ∀ k : I₀,
            T.interCountMatrix i.1 k.1 * T.interCountMatrix k.1 j.1 =
              ((6 : ℝ) • (1 : Matrix I₀ I₀ ℝ) + (3 : ℝ) • H₀.adjMatrix ℝ) i k *
                ((6 : ℝ) • (1 : Matrix I₀ I₀ ℝ) + (3 : ℝ) • H₀.adjMatrix ℝ) k j := by
          intro k
          rw [hB_pure i k, hB_pure k j]
          simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        change (∑ k : I₀, T.interCountMatrix i.1 k.1 * T.interCountMatrix k.1 j.1) = _
        simp_rw [hterm, ← Matrix.mul_apply]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      have hact_sum : (∑ u ∈ T.activeTriangles,
          T.interCountMatrix i.1 u * T.interCountMatrix u j.1) =
          (9 : ℝ) * (C₀ * C₀ᵀ) i j := by
        rw [← Finset.sum_attach (s := T.activeTriangles)]
        change (∑ u : S, T.interCountMatrix i.1 u.1 * T.interCountMatrix u.1 j.1) = _
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hsym_uj : T.interCountMatrix u.1 j.1 = T.interCountMatrix j.1 u.1 :=
          congr_fun (congr_fun T.interCountMatrix_transpose j.1) u.1
        rw [hsym_uj]
        simp only [C₀, Matrix.transpose_apply, Matrix.of_apply]
        ring
      rw [hpure_sum, hact_sum]
    have hone_ij : (1 : Matrix (Fin 33) (Fin 33) ℝ) i.1 j.1 = (1 : Matrix I₀ I₀ ℝ) i j := by
      by_cases h : i = j
      · subst h; simp
      · have hv : i.1 ≠ j.1 := fun hv => h (Subtype.ext hv)
        simp [h, hv]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hone_ij,
      onesMatrix_apply, hB_pure i j, hB_sq, smul_eq_mul] at hM0 ⊢
    linarith
  have hle21 := pure_binary_factorization_card_le_twenty_one H₀ f hf C₀ hC_bin hAC
  rwa [Fintype.card_coe] at hle21

/-- At least `12` triangles in any `33`-triangle partition of a putative Conway 99-graph are
active (incident to at least `2` partial pairs). -/
theorem twelve_le_card_activeTriangles (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) :
    12 ≤ T.activeTriangles.card := by
  have hsum := T.card_pureTriangles_add_card_activeTriangles
  have hle21 := T.card_pureTriangles_le_twenty_one hG
  omega

/-! ## Spectral and excess-degree proof of `27 ≤ T.partialPairCount` -/

/-- Rational spectral inequality on `32` numbers `β_k ∈ [-12, 9]` with `∑ β_k = 156`:
they cannot all satisfy `(9 - β_k) * (β_k + 12) ≤ 72` when their sum of `(9 - β_k) * (β_k + 12)`
is at most `104` (in fact the minimum possible sum is `> 940 / 9 > 104`). -/
theorem exists_gt_seventy_two_of_trace_le_one_hundred_four
    (E : Finset (Fin 33)) (hE_card : E.card = 32) (β : Fin 33 → ℝ)
    (hβ_sum : (∑ k ∈ E, β k) = 156)
    (hβ_bounds : ∀ k ∈ E, -12 ≤ β k ∧ β k ≤ 9)
    (hquad_le : (∑ k ∈ E, (9 - β k) * (β k + 12)) ≤ 104) :
    ∃ k ∈ E, 72 < (9 - β k) * (β k + 12) := by
  by_contra hall
  push Not at hall
  let s : Fin 33 → ℝ := fun k => min (9 - β k) (β k + 12)
  have hs_nonneg : ∀ k ∈ E, 0 ≤ s k := by
    intro k hk
    obtain ⟨h1, h2⟩ := hβ_bounds k hk
    exact le_min (by linarith) (by linarith)
  have hs_quad : ∀ k ∈ E, (9 - β k) * (β k + 12) = s k * (21 - s k) := by
    intro k _
    dsimp only [s]
    by_cases h : 9 - β k ≤ β k + 12
    · rw [min_eq_left h]; ring
    · rw [min_eq_right (le_of_not_ge h)]; ring
  have hs_lt : ∀ k ∈ E, s k < 13 / 3 := by
    intro k hk
    by_contra hge
    have hge' : 13 / 3 ≤ s k := le_of_not_gt hge
    have hle_half : s k ≤ 21 / 2 := by
      have h1 : s k ≤ 9 - β k := min_le_left _ _
      have h2 : s k ≤ β k + 12 := min_le_right _ _
      linarith
    have hq_le := hall k hk
    rw [hs_quad k hk] at hq_le
    nlinarith
  -- Step 1: `6 ≤ ∑ k ∈ E, s k` by partitioning `E` at `-3 / 2`.
  have hS_ge6 : (6 : ℝ) ≤ ∑ k ∈ E, s k := by
    classical
    let L_set := E.filter fun k => β k < -3 / 2
    let R_set := E.filter fun k => ¬ (β k < -3 / 2)
    have hpart : L_set ∪ R_set = E := Finset.filter_union_filter_not_eq _ E
    have hdisj : Disjoint L_set R_set := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hcard_LR : L_set.card + R_set.card = 32 := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart, hE_card]
    have hsum_β_LR : (∑ k ∈ L_set, β k) + (∑ k ∈ R_set, β k) = 156 := by
      rw [← Finset.sum_union hdisj, hpart, hβ_sum]
    have hs_L : ∀ k ∈ L_set, s k = β k + 12 := by
      intro k hk
      have hlt : β k < -3 / 2 := (Finset.mem_filter.mp hk).2
      exact min_eq_right (by linarith)
    have hs_R : ∀ k ∈ R_set, s k = 9 - β k := by
      intro k hk
      have hge : ¬ (β k < -3 / 2) := (Finset.mem_filter.mp hk).2
      exact min_eq_left (by linarith)
    have hsum_s : (∑ k ∈ E, s k) =
        (∑ k ∈ L_set, (β k + 12)) + ∑ k ∈ R_set, (9 - β k) := by
      conv_lhs => rw [← hpart]
      rw [Finset.sum_union hdisj, Finset.sum_congr rfl hs_L, Finset.sum_congr rfl hs_R]
    have hL_sum : (∑ k ∈ L_set, (β k + 12)) = (∑ k ∈ L_set, β k) + 12 * (L_set.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const]
      simp [mul_comm]
    have hR_sum : (∑ k ∈ R_set, (9 - β k)) = 9 * (R_set.card : ℝ) - ∑ k ∈ R_set, β k := by
      rw [Finset.sum_sub_distrib, Finset.sum_const]
      simp [mul_comm]
    by_cases hL6 : L_set.card ≤ 6
    · have hL_ge : -(12 : ℝ) * (L_set.card : ℝ) ≤ ∑ k ∈ L_set, β k := by
        have hle := Finset.sum_le_sum fun k (hk : k ∈ L_set) =>
          (hβ_bounds k (Finset.mem_filter.mp hk).1).1
        rw [Finset.sum_const] at hle
        simp only [nsmul_eq_mul] at hle
        linarith
      have hLR_real : (L_set.card : ℝ) + (R_set.card : ℝ) = 32 := by exact_mod_cast hcard_LR
      have hL6_real : (L_set.card : ℝ) ≤ 6 := by exact_mod_cast hL6
      linarith
    · have hL7 : 7 ≤ L_set.card := by omega
      have hR_le : (∑ k ∈ R_set, β k) ≤ 9 * (R_set.card : ℝ) := by
        have hle := Finset.sum_le_sum fun k (hk : k ∈ R_set) =>
          (hβ_bounds k (Finset.mem_filter.mp hk).1).2
        rw [Finset.sum_const] at hle
        simp only [nsmul_eq_mul] at hle
        linarith
      have hLR_real : (L_set.card : ℝ) + (R_set.card : ℝ) = 32 := by exact_mod_cast hcard_LR
      have hL7_real : (7 : ℝ) ≤ (L_set.card : ℝ) := by exact_mod_cast hL7
      linarith
  -- Step 2: Deduce `940 / 9 ≤ ∑ k ∈ E, s k * (21 - s k)`, contradicting `≤ 104`!
  have hsum_quad_eq : (∑ k ∈ E, (9 - β k) * (β k + 12)) = ∑ k ∈ E, s k * (21 - s k) :=
    Finset.sum_congr rfl hs_quad
  rw [hsum_quad_eq] at hquad_le
  set S : ℝ := ∑ k ∈ E, s k
  by_cases hS_big : (20 / 3 : ℝ) ≤ S
  · have hlin : ∀ k ∈ E, (50 / 3 : ℝ) * s k ≤ s k * (21 - s k) := by
      intro k hk
      have hnn := hs_nonneg k hk
      have hlt := hs_lt k hk
      nlinarith
    have hge := Finset.sum_le_sum hlin
    rw [← Finset.mul_sum] at hge
    change (50 / 3 : ℝ) * S ≤ _ at hge
    linarith
  · -- Here `6 ≤ S < 20 / 3`. Extract the maximum `k_max ∈ E` of `s`.
    have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k_max, hk_max_mem, hk_max⟩ := E.exists_max_image s hE_ne
    let M : ℝ := s k_max
    have hM_lt : M < 13 / 3 := hs_lt k_max hk_max_mem
    by_cases hM_le3 : M ≤ 3
    · have h18 : ∀ k ∈ E, (18 : ℝ) * s k ≤ s k * (21 - s k) := by
        intro k hk
        have hnn := hs_nonneg k hk
        have hleM : s k ≤ M := hk_max k hk
        nlinarith
      have hge := Finset.sum_le_sum h18
      rw [← Finset.mul_sum] at hge
      change (18 : ℝ) * S ≤ _ at hge
      linarith
    · -- `3 < M < 13 / 3` and `6 ≤ S < 20 / 3`.
      let R_sum : ℝ := ∑ k ∈ E.erase k_max, s k
      have hS_split : M + R_sum = S := Finset.add_sum_erase E s hk_max_mem
      have hsq_rest : (∑ k ∈ E.erase k_max, (s k) ^ 2) ≤ R_sum ^ 2 := by
        have hterm : ∀ k ∈ E.erase k_max, (s k) ^ 2 ≤ R_sum * s k := by
          intro k hk
          have hkE : k ∈ E := Finset.mem_of_mem_erase hk
          have hnn := hs_nonneg k hkE
          have hle_R : s k ≤ R_sum :=
            Finset.single_le_sum (fun j hj => hs_nonneg j (Finset.mem_of_mem_erase hj)) hk
          nlinarith
        have hle := Finset.sum_le_sum hterm
        rw [← Finset.mul_sum] at hle
        simpa [R_sum, sq] using hle
      have hquad_split : (∑ k ∈ E, s k * (21 - s k)) =
          M * (21 - M) + ((21 : ℝ) * R_sum - ∑ k ∈ E.erase k_max, (s k) ^ 2) := by
        rw [← Finset.add_sum_erase E (fun k => s k * (21 - s k)) hk_max_mem]
        congr 1
        have hexp : ∀ k ∈ E.erase k_max, s k * (21 - s k) = 21 * s k - (s k) ^ 2 :=
          fun k _ => by ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hquad_ge : 21 * S - M ^ 2 - (S - M) ^ 2 ≤ ∑ k ∈ E, s k * (21 - s k) := by
        have hR_eq : R_sum = S - M := by linarith
        rw [hquad_split, hR_eq]
        rw [hR_eq] at hsq_rest
        linarith
      have hid : 21 * S - M ^ 2 - (S - M) ^ 2 - 940 / 9 =
          2 * (13 / 3 - M) * (M - 5 / 3) + (S - 6) * (15 - S + 2 * M) := by ring
      nlinarith

/-- Elementary Cauchy–Schwarz bound relating `xᵀ M_ours x = 3 ‖W x‖²` to `2 ‖A_H |x|‖²`:
for every vector `x : Fin 33 → ℝ`,
`∑ i, ∑ j, x i * M_ours i j * x j ≤ 2 * ∑ i, ((H.adjMatrix ℝ *ᵥ fun j => |x j|) i) ^ 2`. -/
theorem deviationGramMatrix_quad_le_two_adjMatrix_abs_sq (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) (x : Fin 33 → ℝ) :
    (∑ i : Fin 33, ∑ j : Fin 33, x i * T.deviationGramMatrix i j * x j) ≤
      (2 : ℝ) * ∑ i : Fin 33,
        ((T.partialPairGraph.adjMatrix ℝ *ᵥ fun j => |x j|) i) ^ 2 := by
  have hquad_W : (∑ i : Fin 33, ∑ j : Fin 33, x i * T.deviationGramMatrix i j * x j) =
      (3 : ℝ) * ∑ u : V, ((T.deviationMatrix *ᵥ x) u) ^ 2 := by
    rw [T.deviationGramMatrix_eq_three_smul hG]
    calc
      (∑ i : Fin 33, ∑ j : Fin 33,
          x i * ((3 : ℝ) • (T.deviationMatrixᵀ * T.deviationMatrix)) i j * x j)
        = (3 : ℝ) * ∑ i : Fin 33, ∑ j : Fin 33, ∑ u : V,
            (T.deviationMatrix u i * x i) * (T.deviationMatrix u j * x j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
            rw [show (3 : ℝ) * ∑ u : V,
                (T.deviationMatrix u i * x i) * (T.deviationMatrix u j * x j) =
              ∑ u : V, (3 : ℝ) * ((T.deviationMatrix u i * x i) *
                (T.deviationMatrix u j * x j)) from Finset.mul_sum _ _ _]
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ = (3 : ℝ) * ∑ u : V, ((T.deviationMatrix *ᵥ x) u) ^ 2 := by
            congr 1
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            change _ = (∑ i : Fin 33, T.deviationMatrix u i * x i) ^ 2
            rw [sq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
  rw [hquad_W]
  have hpw : ((Finset.univ : Finset (Fin 33)) : Set (Fin 33)).PairwiseDisjoint T.part :=
    fun a _ b _ hab => T.pairwiseDisjoint hab
  conv_lhs =>
    arg 2; arg 1
    rw [← T.biUnion_part_eq_univ hG]
  rw [Finset.sum_biUnion hpw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  -- Bound `3 * ∑ u ∈ T.part i, ((W *ᵥ x) u) ^ 2 ≤ 2 * (∑ j ∈ N_H(i), |x j|) ^ 2`.
  let Ni := T.partialPairGraph.neighborFinset i
  have hWx_on_part : ∀ u ∈ T.part i,
      (T.deviationMatrix *ᵥ x) u = ∑ j ∈ Ni, T.deviationMatrix u j * x j := by
    intro u hu
    change (∑ j : Fin 33, T.deviationMatrix u j * x j) = _
    refine (Finset.sum_subset (Finset.subset_univ Ni) ?_).symm
    intro j _ hj_not
    have hnon : ¬ T.partialPairGraph.Adj i j := fun h =>
      hj_not ((T.partialPairGraph.mem_neighborFinset _ _).mpr h)
    rw [T.deviationMatrix_eq_zero_of_not_adj hG hnon hu, zero_mul]
  have hAH_i : (T.partialPairGraph.adjMatrix ℝ *ᵥ fun j => |x j|) i =
      ∑ j ∈ Ni, |x j| := by
    change (∑ j : Fin 33, T.partialPairGraph.adjMatrix ℝ i j * |x j|) = _
    have h1 : ∀ j : Fin 33, T.partialPairGraph.adjMatrix ℝ i j * |x j| =
        if j ∈ Ni then |x j| else 0 := by
      intro j
      by_cases h : T.partialPairGraph.Adj i j
      · have hm : j ∈ Ni := (T.partialPairGraph.mem_neighborFinset _ _).mpr h
        simp [SimpleGraph.adjMatrix_apply, h, hm]
      · have hm : j ∉ Ni := fun hmem =>
          h ((T.partialPairGraph.mem_neighborFinset _ _).mp hmem)
        simp [SimpleGraph.adjMatrix_apply, h, hm]
    simp_rw [h1]
    rw [← Finset.sum_subset (Finset.subset_univ Ni)]
    · refine Finset.sum_congr rfl fun j hj => by simp [hj]
    · intro j _ hj; simp [hj]
  rw [hAH_i]
  have hpart_sq : (∑ u ∈ T.part i, ((T.deviationMatrix *ᵥ x) u) ^ 2) =
      ∑ j ∈ Ni, ∑ k ∈ Ni, x j * x k *
        (∑ u ∈ T.part i, T.deviationMatrix u j * T.deviationMatrix u k) := by
    have hu_eq : ∀ u ∈ T.part i,
        ((T.deviationMatrix *ᵥ x) u) ^ 2 =
          ∑ j ∈ Ni, ∑ k ∈ Ni,
            x j * x k * (T.deviationMatrix u j * T.deviationMatrix u k) := by
      intro u hu
      rw [hWx_on_part u hu, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl hu_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
  rw [hpart_sq]
  have hrhs_sq : ((∑ j ∈ Ni, |x j|) ^ 2) = ∑ j ∈ Ni, ∑ k ∈ Ni, |x j| * |x k| := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  rw [hrhs_sq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  -- Show `3 * (x j * x k * ∑ u ∈ T.part i, W u j * W u k) ≤ 2 * (|x j| * |x k|)`!
  have hadj_ij : T.partialPairGraph.Adj i j :=
    (T.partialPairGraph.mem_neighborFinset _ _).mp hj
  have hadj_ik : T.partialPairGraph.Adj i k :=
    (T.partialPairGraph.mem_neighborFinset _ _).mp hk
  have hnorm_j : (∑ u ∈ T.part i, (T.deviationMatrix u j) ^ 2) = 2 / 3 := by
    rw [T.sum_part_deviationMatrix_sq hG i j]
    simp only [hadj_ij, ↓reduceIte]
  have hnorm_k : (∑ u ∈ T.part i, (T.deviationMatrix u k) ^ 2) = 2 / 3 := by
    rw [T.sum_part_deviationMatrix_sq hG i k]
    simp only [hadj_ik, ↓reduceIte]
  have habs_ip : |∑ u ∈ T.part i, T.deviationMatrix u j * T.deviationMatrix u k| ≤ 2 / 3 := by
    have h1 : |∑ u ∈ T.part i, T.deviationMatrix u j * T.deviationMatrix u k| ≤
        ∑ u ∈ T.part i, |T.deviationMatrix u j * T.deviationMatrix u k| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ u ∈ T.part i, |T.deviationMatrix u j * T.deviationMatrix u k|) ≤
        (1 / 2 : ℝ) * ((∑ u ∈ T.part i, (T.deviationMatrix u j) ^ 2) +
          ∑ u ∈ T.part i, (T.deviationMatrix u k) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [abs_mul]
      have hsq1 : |T.deviationMatrix u j| ^ 2 = (T.deviationMatrix u j) ^ 2 := sq_abs _
      have hsq2 : |T.deviationMatrix u k| ^ 2 = (T.deviationMatrix u k) ^ 2 := sq_abs _
      have hdiff : 0 ≤ (|T.deviationMatrix u j| - |T.deviationMatrix u k|) ^ 2 := sq_nonneg _
      linarith
    rw [hnorm_j, hnorm_k] at h2
    linarith
  have hprod_le : x j * x k * (∑ u ∈ T.part i, T.deviationMatrix u j * T.deviationMatrix u k) ≤
      |x j| * |x k| * |∑ u ∈ T.part i, T.deviationMatrix u j * T.deviationMatrix u k| := by
    have hle := le_abs_self
      (x j * x k * ∑ u ∈ T.part i, T.deviationMatrix u j * T.deviationMatrix u k)
    rwa [abs_mul, abs_mul] at hle
  have hmul_nn : 0 ≤ |x j| * |x k| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left habs_ip hmul_nn
  linarith

/-- **Headline Theorem (`p ≥ 27`)**: any partition `T` of a putative Conway 99-graph `G` into `33`
vertex-disjoint triangles has at least **`27` partial pairs** (unordered pairs of triangles joined
by `1` or `2` edges), strictly improving Yi Yu's December 2026 bound `26 ≤ T.partialPairCount`. -/
theorem twenty_seven_le_partialPairCount (hG : IsConwayNinetyNineGraph G)
    (T : TrianglePartition G) :
    27 ≤ T.partialPairCount := by
  by_contra hlt27
  have hp_le26 : T.partialPairCount ≤ 26 := by omega
  have hs_ge12 : 12 ≤ T.activeTriangles.card := T.twelve_le_card_activeTriangles hG
  -- Step 1: Diagonalize `B_shift := B₀ - 2 • J` so the `1`-eigenvector has isolated eigenvalue `-24`.
  let B_shift : Matrix (Fin 33) (Fin 33) ℝ :=
    T.interCountMatrix - (2 : ℝ) • onesMatrix (Fin 33)
  have hBs : B_shift.IsHermitian := by
    change B_shiftᵀ = B_shift
    simp only [B_shift, Matrix.transpose_sub, T.interCountMatrix_transpose, Matrix.transpose_smul,
      onesMatrix_transpose]
  let b := hBs.eigenvectorBasis
  let β := hBs.eigenvalues
  have hM_psd : ∀ v : Fin 33 → ℝ,
      0 ≤ ∑ i : Fin 33, ∑ j : Fin 33, v i * T.deviationGramMatrix i j * v j := by
    intro v
    rw [T.deviationGramMatrix_eq_three_smul hG]
    have hsq : (∑ i : Fin 33, ∑ j : Fin 33,
        v i * ((3 : ℝ) • (T.deviationMatrixᵀ * T.deviationMatrix)) i j * v j) =
        (3 : ℝ) * ∑ u : V, ((T.deviationMatrix *ᵥ v) u) ^ 2 := by
      calc
        (∑ i : Fin 33, ∑ j : Fin 33,
            v i * ((3 : ℝ) • (T.deviationMatrixᵀ * T.deviationMatrix)) i j * v j)
          = (3 : ℝ) * ∑ i : Fin 33, ∑ j : Fin 33, ∑ u : V,
              (T.deviationMatrix u i * v i) * (T.deviationMatrix u j * v j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
              rw [show (3 : ℝ) * ∑ u : V,
                  (T.deviationMatrix u i * v i) * (T.deviationMatrix u j * v j) =
                ∑ u : V, (3 : ℝ) * ((T.deviationMatrix u i * v i) *
                  (T.deviationMatrix u j * v j)) from Finset.mul_sum _ _ _]
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by ring
        _ = (3 : ℝ) * ∑ u : V, ((T.deviationMatrix *ᵥ v) u) ^ 2 := by
              congr 1
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext j
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              change _ = (∑ i : Fin 33, T.deviationMatrix u i * v i) ^ 2
              rw [sq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
    rw [hsq]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => sq_nonneg _)
  -- Helper: any vector `v` with `∑ i, v i = 0` and `B_shift *ᵥ v = μ • v` satisfies
  -- `B₀ *ᵥ v = μ • v` and `M_ours *ᵥ v = ((9 - μ) * (μ + 12)) • v`.
  have hzero_sum_eig : ∀ (v : Fin 33 → ℝ) (μ : ℝ),
      (∑ i : Fin 33, v i) = 0 → B_shift *ᵥ v = μ • v →
      T.interCountMatrix *ᵥ v = μ • v ∧
        T.deviationGramMatrix *ᵥ v = ((9 - μ) * (μ + 12)) • v := by
    intro v μ hv0 hBsv
    have hJv : onesMatrix (Fin 33) *ᵥ v = 0 := by
      ext i
      change (∑ j : Fin 33, (1 : ℝ) * v j) = 0
      simpa using hv0
    have hB0v : T.interCountMatrix *ᵥ v = μ • v := by
      have hsub : B_shift *ᵥ v = T.interCountMatrix *ᵥ v - (2 : ℝ) • (onesMatrix (Fin 33) *ᵥ v) := by
        simp [B_shift, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [hJv, smul_zero, sub_zero] at hsub
      rwa [← hsub]
    refine ⟨hB0v, ?_⟩
    have hB0_sq : (T.interCountMatrix * T.interCountMatrix) *ᵥ v = (μ ^ 2) • v := by
      rw [← Matrix.mulVec_mulVec, hB0v, Matrix.mulVec_smul, hB0v, smul_smul, sq]
    unfold deviationGramMatrix
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hJv, hB0v, hB0_sq, smul_zero]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  have hBs_ones : ∀ v : Fin 33 → ℝ,
      (∑ i : Fin 33, (B_shift *ᵥ v) i) = (-24 : ℝ) * ∑ j : Fin 33, v j := by
    intro v
    change (∑ i : Fin 33, ∑ j : Fin 33, B_shift i j * v j) = _
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hcolB := congr_fun (congr_fun (T.ones_mul_interCountMatrix hG) 0) j
    simp only [Matrix.mul_apply, onesMatrix_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
      mul_one] at hcolB
    have hsub : ∀ i : Fin 33, B_shift i j = T.interCountMatrix i j - 2 := fun i => by
      simp [B_shift]
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, hcolB, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  -- Every eigenvector `b k` with `β k ≠ -24` has zero coordinate sum and `-12 ≤ β k ≤ 9`.
  have heig_not_neg24 : ∀ k : Fin 33, β k ≠ -24 →
      (∑ i : Fin 33, (b k).ofLp i) = 0 ∧
        T.deviationGramMatrix *ᵥ (b k).ofLp = ((9 - β k) * (β k + 12)) • (b k).ofLp ∧
        -12 ≤ β k ∧ β k ≤ 9 := by
    intro k hne
    have hsum_k : (∑ i : Fin 33, (b k).ofLp i) = 0 := by
      have h1 := hBs_ones (b k).ofLp
      have hmv : B_shift *ᵥ (b k).ofLp = β k • (b k).ofLp := hBs.mulVec_eigenvectorBasis k
      rw [hmv] at h1
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1
      have h2 : (β k + 24) * (∑ i : Fin 33, (b k).ofLp i) = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (by intro h; apply hne; linarith)
    obtain ⟨_, hM_k⟩ := hzero_sum_eig (b k).ofLp (β k) hsum_k (hBs.mulVec_eigenvectorBasis k)
    have hpsd_k := hM_psd (b k).ofLp
    have hquad_k : (∑ i : Fin 33, ∑ j : Fin 33,
        (b k).ofLp i * T.deviationGramMatrix i j * (b k).ofLp j) =
        (9 - β k) * (β k + 12) := by
      have h1 : ∀ i : Fin 33,
          (∑ j : Fin 33, (b k).ofLp i * T.deviationGramMatrix i j * (b k).ofLp j) =
            (b k).ofLp i * (T.deviationGramMatrix *ᵥ (b k).ofLp) i := by
        intro i
        change _ = (b k).ofLp i * ∑ j : Fin 33, T.deviationGramMatrix i j * (b k).ofLp j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, hM_k, Pi.smul_apply, smul_eq_mul]
      have h2 : ∀ i : Fin 33,
          (b k).ofLp i * (((9 - β k) * (β k + 12)) * (b k).ofLp i) =
            ((9 - β k) * (β k + 12)) * ((b k).ofLp i) ^ 2 := fun i => by ring
      have hn1 : (∑ i : Fin 33, ((b k).ofLp i) ^ 2) = 1 :=
        eigenvector_norm_sq_eq_one hBs k
      simp_rw [h2, ← Finset.mul_sum, hn1, mul_one]
    rw [hquad_k] at hpsd_k
    have hlo : -12 ≤ β k := by
      by_contra hlt
      nlinarith
    have hhi : β k ≤ 9 := by
      by_contra hgt
      nlinarith
    exact ⟨hsum_k, hM_k, hlo, hhi⟩
  -- Exists a unique index `k₀ : Fin 33` with `β k₀ = -24`, and `(b k₀).ofLp` is constant!
  have hex_k0 : ∃ k₀ : Fin 33, β k₀ = -24 := by
    by_contra hall_ne
    push Not at hall_ne
    let e : (Fin 33 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 33) :=
      (WithLp.linearEquiv 2 ℝ (Fin 33 → ℝ)).symm
    let oneE : EuclideanSpace ℝ (Fin 33) := e (fun _ => (1 : ℝ))
    have hcoord0 : ∀ k : Fin 33, (b.repr oneE).ofLp k = 0 := by
      intro k
      rw [b.repr_apply_apply]
      simp only [oneE, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
      change (∑ i : Fin 33, (1 : ℝ) * (b k).ofLp i) = 0
      simp_rw [one_mul]
      exact (heig_not_neg24 k (hall_ne k)).1
    have hrepr0 : b.repr oneE = 0 := by ext k; exact hcoord0 k
    have hone0 : (fun _ : Fin 33 => (1 : ℝ)) = 0 :=
      e.injective (b.repr.injective (by rw [hrepr0, map_zero, map_zero]))
    have h10 := congr_fun hone0 0
    norm_num at h10
  obtain ⟨k₀, hk₀_eq⟩ := hex_k0
  have hBs_const_one : B_shift *ᵥ (fun _ : Fin 33 => (1 : ℝ)) =
      (-24 : ℝ) • (fun _ : Fin 33 => (1 : ℝ)) := by
    ext i
    simp only [B_shift, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      onesMatrix_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    have hrow := congr_fun (congr_fun (T.interCountMatrix_mul_ones hG) i) 0
    simp only [Matrix.mul_apply, onesMatrix_apply, mul_one, Matrix.smul_apply, smul_eq_mul] at hrow
    rw [Finset.sum_sub_distrib, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hneg24_const : ∀ k : Fin 33, β k = -24 →
      (b k).ofLp = ((∑ j : Fin 33, (b k).ofLp j) / 33) • (fun _ : Fin 33 => (1 : ℝ)) := by
    intro k hk_val
    let c : ℝ := (∑ j : Fin 33, (b k).ofLp j) / 33
    let w : Fin 33 → ℝ := (b k).ofLp - c • (fun _ : Fin 33 => (1 : ℝ))
    have hw_sum : (∑ i : Fin 33, w i) = 0 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [c]
      ring
    have hw_eig : B_shift *ᵥ w = (-24 : ℝ) • w := by
      have hmv : B_shift *ᵥ (b k).ofLp = β k • (b k).ofLp := hBs.mulVec_eigenvectorBasis k
      dsimp only [w]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hmv, hk_val,
        hBs_const_one, smul_sub, smul_comm]
    obtain ⟨_, hMw⟩ := hzero_sum_eig w (-24) hw_sum hw_eig
    have hpsd_w := hM_psd w
    have hquad_w : (∑ i : Fin 33, ∑ j : Fin 33, w i * T.deviationGramMatrix i j * w j) =
        (-396 : ℝ) * ∑ i : Fin 33, (w i) ^ 2 := by
      have h1 : ∀ i : Fin 33,
          (∑ j : Fin 33, w i * T.deviationGramMatrix i j * w j) =
            w i * (T.deviationGramMatrix *ᵥ w) i := by
        intro i
        change _ = w i * ∑ j : Fin 33, T.deviationGramMatrix i j * w j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, hMw, Pi.smul_apply, smul_eq_mul]
      have h2 : ∀ i : Fin 33,
          w i * (((9 - (-24 : ℝ)) * ((-24 : ℝ) + 12)) * w i) = (-396 : ℝ) * (w i) ^ 2 :=
        fun i => by ring
      simp_rw [h2, ← Finset.mul_sum]
    rw [hquad_w] at hpsd_w
    have hw_nn : 0 ≤ ∑ i : Fin 33, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hw_sq0 : (∑ i : Fin 33, (w i) ^ 2) = 0 := by linarith
    ext i
    have hwi0 : w i = 0 :=
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hw_sq0 i
        (Finset.mem_univ i))
    dsimp only [w, Pi.sub_apply] at hwi0
    exact sub_eq_zero.mp hwi0
  have hk₀_uniq : ∀ k : Fin 33, k ≠ k₀ → β k ≠ -24 := by
    intro k hne hval
    have hc1 := hneg24_const k hval
    have hc0 := hneg24_const k₀ hk₀_eq
    have hdot := eigenvector_dot_eq_zero_of_ne hBs hne
    rw [hc1, hc0] at hdot
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hdot
    have hmul0 : (∑ j : Fin 33, (b k).ofLp j) * (∑ j : Fin 33, (b k₀).ofLp j) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hs0 | hs0
    · rw [hs0, zero_div, zero_smul] at hc1
      have hn := eigenvector_norm_sq_eq_one hBs k
      rw [hc1] at hn
      simp at hn
    · rw [hs0, zero_div, zero_smul] at hc0
      have hn := eigenvector_norm_sq_eq_one hBs k₀
      rw [hc0] at hn
      simp at hn
  -- Step 2: Apply `exists_gt_seventy_two_of_trace_le_one_hundred_four` on `E := univ.erase k₀`!
  let E : Finset (Fin 33) := Finset.univ.erase k₀
  have hE_card : E.card = 32 := by simp [E]
  have hβ_sum_E : (∑ k ∈ E, β k) = 156 := by
    have htr := hBs.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    have htr_val : Matrix.trace B_shift = 132 := by
      simp only [B_shift, Matrix.trace, Matrix.diag, Matrix.sub_apply, T.interCountMatrix_apply,
        T.interEdgeCount_self, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul]
      norm_num
    rw [htr_val, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at htr
    change (132 : ℝ) = β k₀ + ∑ k ∈ E, β k at htr
    rw [hk₀_eq] at htr
    linarith
  have hβ_bounds_E : ∀ k ∈ E, -12 ≤ β k ∧ β k ≤ 9 := by
    intro k hk
    have hne := hk₀_uniq k (Finset.ne_of_mem_erase hk)
    exact ⟨(heig_not_neg24 k hne).2.2.1, (heig_not_neg24 k hne).2.2.2⟩
  have hM_k₀_zero : T.deviationGramMatrix *ᵥ (b k₀).ofLp = 0 := by
    rw [hneg24_const k₀ hk₀_eq, Matrix.mulVec_smul]
    have hM1 : T.deviationGramMatrix *ᵥ (fun _ : Fin 33 => (1 : ℝ)) = 0 := by
      unfold deviationGramMatrix
      have hB1 : T.interCountMatrix *ᵥ (fun _ : Fin 33 => (1 : ℝ)) =
          (42 : ℝ) • (fun _ : Fin 33 => (1 : ℝ)) := by
        ext i
        have h := congr_fun (congr_fun (T.interCountMatrix_mul_ones hG) i) 0
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
      have hB2 : (T.interCountMatrix * T.interCountMatrix) *ᵥ (fun _ : Fin 33 => (1 : ℝ)) =
          (1764 : ℝ) • (fun _ : Fin 33 => (1 : ℝ)) := by
        rw [← Matrix.mulVec_mulVec, hB1, Matrix.mulVec_smul, hB1, smul_smul]
        norm_num
      have hJ1 : onesMatrix (Fin 33) *ᵥ (fun _ : Fin 33 => (1 : ℝ)) =
          (33 : ℝ) • (fun _ : Fin 33 => (1 : ℝ)) := by
        ext i; simp [Matrix.mulVec, dotProduct]
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hJ1, hB1, hB2, smul_smul]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      norm_num
    rw [hM1, smul_zero]
  have hquad_sum_E : (∑ k ∈ E, (9 - β k) * (β k + 12)) = (4 : ℝ) * (T.partialPairCount : ℝ) := by
    have htrM := trace_eq_sum_orthonormalBasis_quad T.deviationGramMatrix b
    rw [T.trace_deviationGramMatrix hG, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at htrM
    have hk₀_term : (∑ i : Fin 33, (b k₀).ofLp i * (T.deviationGramMatrix *ᵥ (b k₀).ofLp) i) = 0 := by
      simp [hM_k₀_zero]
    have hE_terms : ∀ k ∈ E,
        (∑ i : Fin 33, (b k).ofLp i * (T.deviationGramMatrix *ᵥ (b k).ofLp) i) =
          (9 - β k) * (β k + 12) := by
      intro k hk
      have hne := hk₀_uniq k (Finset.ne_of_mem_erase hk)
      rw [(heig_not_neg24 k hne).2.1]
      simp only [Pi.smul_apply, smul_eq_mul]
      have h2 : ∀ i : Fin 33,
          (b k).ofLp i * (((9 - β k) * (β k + 12)) * (b k).ofLp i) =
            ((9 - β k) * (β k + 12)) * ((b k).ofLp i) ^ 2 := fun i => by ring
      have hn1 : (∑ i : Fin 33, ((b k).ofLp i) ^ 2) = 1 :=
        eigenvector_norm_sq_eq_one hBs k
      simp_rw [h2, ← Finset.mul_sum, hn1, mul_one]
    rw [hk₀_term, zero_add, Finset.sum_congr rfl hE_terms] at htrM
    exact htrM.symm
  have hquad_le104 : (∑ k ∈ E, (9 - β k) * (β k + 12)) ≤ 104 := by
    rw [hquad_sum_E]
    have hp_real : (T.partialPairCount : ℝ) ≤ 26 := by exact_mod_cast hp_le26
    linarith
  obtain ⟨k_star, hk_star_E, hgt72⟩ :=
    exists_gt_seventy_two_of_trace_le_one_hundred_four E hE_card β hβ_sum_E hβ_bounds_E hquad_le104
  -- Step 3: Deduce `36 < ∑ i, ((A_H *ᵥ |b k_star|) i) ^ 2`, hence an eigenvalue `|μ| > 6` of `A_H`.
  let x : Fin 33 → ℝ := (b k_star).ofLp
  have hx_quad : 72 < ∑ i : Fin 33, ∑ j : Fin 33, x i * T.deviationGramMatrix i j * x j := by
    have hne := hk₀_uniq k_star (Finset.ne_of_mem_erase hk_star_E)
    have hM_star : T.deviationGramMatrix *ᵥ x =
        ((9 - β k_star) * (β k_star + 12)) • x := (heig_not_neg24 k_star hne).2.1
    have h1 : ∀ i : Fin 33,
        (∑ j : Fin 33, x i * T.deviationGramMatrix i j * x j) =
          x i * (T.deviationGramMatrix *ᵥ x) i := by
      intro i
      change _ = x i * ∑ j : Fin 33, T.deviationGramMatrix i j * x j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1, hM_star, Pi.smul_apply, smul_eq_mul]
    have h2 : ∀ i : Fin 33,
        x i * (((9 - β k_star) * (β k_star + 12)) * x i) =
          ((9 - β k_star) * (β k_star + 12)) * (x i) ^ 2 := fun i => by ring
    have hn1 : (∑ i : Fin 33, (x i) ^ 2) = 1 :=
      eigenvector_norm_sq_eq_one hBs k_star
    simp_rw [h2, ← Finset.mul_sum, hn1, mul_one]
    exact hgt72
  have hcs := T.deviationGramMatrix_quad_le_two_adjMatrix_abs_sq hG x
  have hgt36 : 36 < ∑ i : Fin 33,
      ((T.partialPairGraph.adjMatrix ℝ *ᵥ fun j => |x j|) i) ^ 2 := by linarith
  have habs_norm : (∑ j : Fin 33, (|x j|) ^ 2) = 1 := by
    simp_rw [sq_abs]
    exact eigenvector_norm_sq_eq_one hBs k_star
  let A_H : Matrix (Fin 33) (Fin 33) ℝ := T.partialPairGraph.adjMatrix ℝ
  have hAH_herm : A_H.IsHermitian := by
    change A_Hᵀ = A_H
    exact SimpleGraph.transpose_adjMatrix T.partialPairGraph
  obtain ⟨k_H, hk_H_gt⟩ := exists_eigenvalue_sq_gt A_H hAH_herm (fun j => |x j|) 36 habs_norm hgt36
  -- Step 4: Take `u := (hAH_herm.eigenvectorBasis k_H).ofLp`, `z i := |u i|`, `h := |μ| > 6`,
  -- and prove `30 < h * (h - 1) ≤ 2 * p - 2 * s + 2`!
  let μ : ℝ := hAH_herm.eigenvalues k_H
  let h : ℝ := |μ|
  have hh_gt6 : 6 < h := by
    have hsq : 6 ^ 2 < h ^ 2 := by
      dsimp only [h, μ]
      rw [sq_abs]
      linarith
    have hnn : 0 ≤ h := abs_nonneg μ
    nlinarith
  let u : Fin 33 → ℝ := (hAH_herm.eigenvectorBasis k_H).ofLp
  have hu_eig : A_H *ᵥ u = μ • u := hAH_herm.mulVec_eigenvectorBasis k_H
  let z : Fin 33 → ℝ := fun i => |u i|
  have hz_nn : ∀ i : Fin 33, 0 ≤ z i := fun i => abs_nonneg _
  have hz_pure0 : ∀ i ∈ T.pureTriangles, z i = 0 := by
    intro i hi
    have hdeg0 : T.partialPairGraph.degree i = 0 := (Finset.mem_filter.mp hi).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg0
    have hemp : T.partialPairGraph.neighborFinset i = ∅ := Finset.card_eq_zero.mp hdeg0
    have hAu_i : (A_H *ᵥ u) i = 0 := by
      change (∑ j : Fin 33, T.partialPairGraph.adjMatrix ℝ i j * u j) = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnon : ¬ T.partialPairGraph.Adj i j := by
        intro hadj
        have hmem : j ∈ T.partialPairGraph.neighborFinset i :=
          (T.partialPairGraph.mem_neighborFinset _ _).mpr hadj
        rw [hemp] at hmem
        exact Finset.notMem_empty j hmem
      simp [SimpleGraph.adjMatrix_apply, hnon]
    rw [hu_eig] at hAu_i
    simp only [Pi.smul_apply, smul_eq_mul] at hAu_i
    have habs := congr_arg abs hAu_i
    rw [abs_mul, abs_zero] at habs
    change h * z i = 0 at habs
    nlinarith
  have hz_sum_pos : 0 < ∑ i ∈ T.activeTriangles, z i := by
    by_contra hle0
    have hall0 : ∀ i ∈ T.activeTriangles, z i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hz_nn j).mp
        (le_antisymm (le_of_not_gt hle0) (Finset.sum_nonneg fun j _ => hz_nn j)) i hi
    have hu_all0 : ∀ i : Fin 33, u i = 0 := by
      intro i
      have hi_mem : i ∈ T.pureTriangles ∪ T.activeTriangles := by
        rw [T.pureTriangles_union_activeTriangles]; exact Finset.mem_univ i
      rcases Finset.mem_union.mp hi_mem with hp | ha
      · exact abs_eq_zero.mp (hz_pure0 i hp)
      · exact abs_eq_zero.mp (hall0 i ha)
    have hnorm1 := eigenvector_norm_sq_eq_one hAH_herm k_H
    change (∑ i : Fin 33, (u i) ^ 2) = 1 at hnorm1
    simp [hu_all0] at hnorm1
  have hz_eig_ineq : ∀ i : Fin 33,
      h * z i ≤ ∑ j ∈ T.partialPairGraph.neighborFinset i, z j := by
    intro i
    have hi := congr_fun hu_eig i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    have habs := congr_arg abs hi.symm
    rw [abs_mul] at habs
    change h * z i = |(A_H *ᵥ u) i| at habs
    have hAu_eq : (A_H *ᵥ u) i = ∑ j ∈ T.partialPairGraph.neighborFinset i, u j := by
      change (∑ j : Fin 33, T.partialPairGraph.adjMatrix ℝ i j * u j) = _
      have h1 : ∀ j : Fin 33, T.partialPairGraph.adjMatrix ℝ i j * u j =
          if j ∈ T.partialPairGraph.neighborFinset i then u j else 0 := by
        intro j
        by_cases hadj : T.partialPairGraph.Adj i j
        · have hm : j ∈ T.partialPairGraph.neighborFinset i :=
            (T.partialPairGraph.mem_neighborFinset _ _).mpr hadj
          simp [SimpleGraph.adjMatrix_apply, hadj, hm]
        · have hm : j ∉ T.partialPairGraph.neighborFinset i := fun hmem =>
            hadj ((T.partialPairGraph.mem_neighborFinset _ _).mp hmem)
          simp [SimpleGraph.adjMatrix_apply, hadj, hm]
      simp_rw [h1]
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun j hj => by simp [hj]
      · intro j _ hj; simp [hj]
    rw [habs, hAu_eq]
    exact Finset.abs_sum_le_sum_abs _ _
  -- Excess degree bound for every `i ∈ T.activeTriangles`:
  -- `∑ j ∈ N_H(i), deg_H(j) ≤ (2 * p - 2 * s + 2) + deg_H(i)`.
  have hsum_deg_active :
      (∑ j ∈ T.activeTriangles, (T.partialPairGraph.degree j : ℝ)) =
        (2 : ℝ) * (T.partialPairCount : ℝ) := by
    have htot : (∑ j : Fin 33, (T.partialPairGraph.degree j : ℝ)) =
        (2 : ℝ) * (T.partialPairCount : ℝ) := by
      unfold partialPairCount
      exact_mod_cast T.partialPairGraph.sum_degrees_eq_twice_card_edges
    rw [← T.pureTriangles_union_activeTriangles,
      Finset.sum_union T.disjoint_pureTriangles_activeTriangles] at htot
    have hp0 : (∑ j ∈ T.pureTriangles, (T.partialPairGraph.degree j : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hd0 : T.partialPairGraph.degree j = 0 := (Finset.mem_filter.mp hj).2
      simp [hd0]
    linarith
  have hdeg_neighbor_le : ∀ i ∈ T.activeTriangles,
      (∑ j ∈ T.partialPairGraph.neighborFinset i, (T.partialPairGraph.degree j : ℝ)) ≤
        ((2 : ℝ) * (T.partialPairCount : ℝ) - (2 : ℝ) * (T.activeTriangles.card : ℝ) + 2) +
          (T.partialPairGraph.degree i : ℝ) := by
    intro i hi
    have hNi_sub : T.partialPairGraph.neighborFinset i ⊆ T.activeTriangles.erase i := by
      intro j hj
      have hadj : T.partialPairGraph.Adj i j :=
        (T.partialPairGraph.mem_neighborFinset _ _).mp hj
      refine Finset.mem_erase.mpr ⟨hadj.ne.symm, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨i, (T.partialPairGraph.mem_neighborFinset _ _).mpr hadj.symm⟩
    have hr_nn : ∀ j ∈ T.activeTriangles.erase i,
        0 ≤ (T.partialPairGraph.degree j : ℝ) - 2 := by
      intro j hj
      have hge2 := T.two_le_degree_of_mem_activeTriangles hG (Finset.mem_of_mem_erase hj)
      have hr : (2 : ℝ) ≤ (T.partialPairGraph.degree j : ℝ) := by exact_mod_cast hge2
      linarith
    have hexcess_le :
        (∑ j ∈ T.partialPairGraph.neighborFinset i, ((T.partialPairGraph.degree j : ℝ) - 2)) ≤
          ∑ j ∈ T.activeTriangles.erase i, ((T.partialPairGraph.degree j : ℝ) - 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hNi_sub fun j hj _ => hr_nn j hj
    have hlhs : (∑ j ∈ T.partialPairGraph.neighborFinset i,
        ((T.partialPairGraph.degree j : ℝ) - 2)) =
        (∑ j ∈ T.partialPairGraph.neighborFinset i, (T.partialPairGraph.degree j : ℝ)) -
          (2 : ℝ) * (T.partialPairGraph.degree i : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree]
      simp [mul_comm]
    have hrhs : (∑ j ∈ T.activeTriangles.erase i, ((T.partialPairGraph.degree j : ℝ) - 2)) =
        ((2 : ℝ) * (T.partialPairCount : ℝ) - (2 : ℝ) * (T.activeTriangles.card : ℝ)) -
          ((T.partialPairGraph.degree i : ℝ) - 2) := by
      have htot_ex : (∑ j ∈ T.activeTriangles, ((T.partialPairGraph.degree j : ℝ) - 2)) =
          (2 : ℝ) * (T.partialPairCount : ℝ) - (2 : ℝ) * (T.activeTriangles.card : ℝ) := by
        rw [Finset.sum_sub_distrib, hsum_deg_active, Finset.sum_const]
        simp [mul_comm]
      have hadd := Finset.add_sum_erase T.activeTriangles
        (fun j => (T.partialPairGraph.degree j : ℝ) - 2) hi
      linarith
    linarith
  -- Double-sum against `z i`:
  have hN_sub_act : ∀ i : Fin 33,
      T.partialPairGraph.neighborFinset i ⊆ T.activeTriangles := by
    intro i j hj
    have hadj := (T.partialPairGraph.mem_neighborFinset _ _).mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨i, (T.partialPairGraph.mem_neighborFinset _ _).mpr hadj.symm⟩
  have hswap_z_f : ∀ f : Fin 33 → ℝ,
      (∑ i ∈ T.activeTriangles, z i * ∑ j ∈ T.partialPairGraph.neighborFinset i, f j) =
        ∑ j ∈ T.activeTriangles, f j * ∑ i ∈ T.partialPairGraph.neighborFinset j, z i := by
    intro f
    have h1 : ∀ i ∈ T.activeTriangles,
        z i * (∑ j ∈ T.partialPairGraph.neighborFinset i, f j) =
          ∑ j ∈ T.activeTriangles,
            if T.partialPairGraph.Adj i j then z i * f j else 0 := by
      intro i _
      rw [Finset.mul_sum, ← Finset.sum_subset (hN_sub_act i)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hadj := (T.partialPairGraph.mem_neighborFinset _ _).mp hj
        simp [hadj]
      · intro j _ hj_not
        have hnon : ¬ T.partialPairGraph.Adj i j := fun h =>
          hj_not ((T.partialPairGraph.mem_neighborFinset _ _).mpr h)
        simp [hnon]
    have h2 : ∀ j ∈ T.activeTriangles,
        f j * (∑ i ∈ T.partialPairGraph.neighborFinset j, z i) =
          ∑ i ∈ T.activeTriangles,
            if T.partialPairGraph.Adj i j then z i * f j else 0 := by
      intro j _
      rw [Finset.mul_sum, ← Finset.sum_subset (hN_sub_act j)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hadj := ((T.partialPairGraph.mem_neighborFinset _ _).mp hi).symm
        simp [hadj, mul_comm]
      · intro i _ hi_not
        have hnon : ¬ T.partialPairGraph.Adj i j := fun h =>
          hi_not ((T.partialPairGraph.mem_neighborFinset _ _).mpr h.symm)
        simp [hnon]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  -- Apply `hswap_z_f` with `f = 1` and `f j = deg_H(j)`!
  have hdeg_z_ge :
      h * (∑ i ∈ T.activeTriangles, z i) ≤
        ∑ j ∈ T.activeTriangles, (T.partialPairGraph.degree j : ℝ) * z j := by
    have h1 := (hswap_z_f fun _ => (1 : ℝ)).symm
    have hlhs : h * (∑ j ∈ T.activeTriangles, z j) ≤
        ∑ j ∈ T.activeTriangles,
          (1 : ℝ) * ∑ i ∈ T.partialPairGraph.neighborFinset j, z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [one_mul]
      exact hz_eig_ineq j
    have hrhs : (∑ i ∈ T.activeTriangles,
        z i * ∑ _j ∈ T.partialPairGraph.neighborFinset i, (1 : ℝ)) =
        ∑ j ∈ T.activeTriangles, (T.partialPairGraph.degree j : ℝ) * z j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree]
      simp [mul_comm]
    linarith
  have hdouble_ineq :
      h * (∑ j ∈ T.activeTriangles, (T.partialPairGraph.degree j : ℝ) * z j) ≤
        ((2 : ℝ) * (T.partialPairCount : ℝ) - (2 : ℝ) * (T.activeTriangles.card : ℝ) + 2) *
          (∑ i ∈ T.activeTriangles, z i) +
          ∑ i ∈ T.activeTriangles, (T.partialPairGraph.degree i : ℝ) * z i := by
    have h1 := hswap_z_f fun j => (T.partialPairGraph.degree j : ℝ)
    have hge : h * (∑ j ∈ T.activeTriangles, (T.partialPairGraph.degree j : ℝ) * z j) ≤
        ∑ j ∈ T.activeTriangles, (T.partialPairGraph.degree j : ℝ) *
          ∑ i ∈ T.partialPairGraph.neighborFinset j, z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hd_nn : 0 ≤ (T.partialPairGraph.degree j : ℝ) := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_left (hz_eig_ineq j) hd_nn
      linarith
    have hle : (∑ i ∈ T.activeTriangles, z i *
        ∑ j ∈ T.partialPairGraph.neighborFinset i, (T.partialPairGraph.degree j : ℝ)) ≤
        ∑ i ∈ T.activeTriangles, z i *
          (((2 : ℝ) * (T.partialPairCount : ℝ) - (2 : ℝ) * (T.activeTriangles.card : ℝ) + 2) +
            (T.partialPairGraph.degree i : ℝ)) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hdeg_neighbor_le i hi) (hz_nn i)
    have hrhs_expand : (∑ i ∈ T.activeTriangles, z i *
        (((2 : ℝ) * (T.partialPairCount : ℝ) - (2 : ℝ) * (T.activeTriangles.card : ℝ) + 2) +
          (T.partialPairGraph.degree i : ℝ))) =
        ((2 : ℝ) * (T.partialPairCount : ℝ) - (2 : ℝ) * (T.activeTriangles.card : ℝ) + 2) *
          (∑ i ∈ T.activeTriangles, z i) +
          ∑ i ∈ T.activeTriangles, (T.partialPairGraph.degree i : ℝ) * z i := by
      have hexp : ∀ i : Fin 33,
          z i * (((2 : ℝ) * (T.partialPairCount : ℝ) -
            (2 : ℝ) * (T.activeTriangles.card : ℝ) + 2) +
              (T.partialPairGraph.degree i : ℝ)) =
          ((2 : ℝ) * (T.partialPairCount : ℝ) -
            (2 : ℝ) * (T.activeTriangles.card : ℝ) + 2) * z i +
            (T.partialPairGraph.degree i : ℝ) * z i := fun i => by ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hh_sub1_pos : 0 < h - 1 := by linarith
  have hcomb1 : (h - 1) * (h * ∑ i ∈ T.activeTriangles, z i) ≤
      (h - 1) * ∑ j ∈ T.activeTriangles, (T.partialPairGraph.degree j : ℝ) * z j :=
    mul_le_mul_of_nonneg_left hdeg_z_ge (le_of_lt hh_sub1_pos)
  have hcomb2 : h * (h - 1) * (∑ i ∈ T.activeTriangles, z i) ≤
      ((2 : ℝ) * (T.partialPairCount : ℝ) - (2 : ℝ) * (T.activeTriangles.card : ℝ) + 2) *
        (∑ i ∈ T.activeTriangles, z i) := by
    linarith
  have hh_prod_gt30 : 30 < h * (h - 1) := by nlinarith
  have h30_lt : (30 : ℝ) <
      (2 : ℝ) * (T.partialPairCount : ℝ) - (2 : ℝ) * (T.activeTriangles.card : ℝ) + 2 := by
    nlinarith
  have hp_real : (T.partialPairCount : ℝ) ≤ 26 := by exact_mod_cast hp_le26
  have hs_real : (12 : ℝ) ≤ (T.activeTriangles.card : ℝ) := by exact_mod_cast hs_ge12
  linarith

end ConwayPartitionProperties

end TrianglePartition

end TruthMines.ConwayNinetyNineGraph
