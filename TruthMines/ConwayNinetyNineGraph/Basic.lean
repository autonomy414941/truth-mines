import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundational Structure of a Putative Conway Ninety-Nine Graph

Conway's 99-graph problem asks whether there exists a simple graph `G` on `99` vertices in which
every pair of adjacent vertices has a unique common neighbor (`λ = 1`) and every pair of distinct
non-adjacent vertices has exactly two common neighbors (`μ = 2`).

Starting solely from these local common-neighbor axioms (without assuming regularity up front), this
module establishes:

* the exact real adjacency-square identity `A * A = D - 2 • 1 - A + 2 • J`;
* automatic `14`-regularity (`degree_eq_fourteen`, `isRegularOfDegree_fourteen`) via the commutator
  with `A`, yielding `693` edges (`card_edgeFinset_eq_six_hundred_ninety_three`) and the strongly
  regular polynomial `A * A = 12 • 1 - A + 2 • J`;
* unique triangle completion of every edge and the exact triangle count `231`
  (`card_triangles_eq_two_hundred_thirty_one`);
* forced first- and second-neighborhood structure around any base vertex `v₀`: `|N₂(v₀)| = 84`,
  `2` neighbors in `N₁(v₀)` and `12` neighbors inside `N₂(v₀)` for every `w ∈ N₂(v₀)`, and an
  explicit bijection between `N₂(v₀)` and the `84` non-adjacent unordered pairs in `N₁(v₀)`;
* the explicit symmetric idempotent `-4`-eigenspace projector
  `negFourProjector = (1 / 7 : ℝ) • (3 • 1 - A + (1 / 9 : ℝ) • J)` of trace `44`.
-/

set_option autoImplicit false

namespace TruthMines.ConwayNinetyNineGraph

open scoped BigOperators Matrix

/-- A graph `G` on a finite vertex type `V` satisfies Conway's 99-graph hypotheses if `|V| = 99`,
adjacent vertices share a unique common neighbor, and distinct non-adjacent vertices share exactly
two common neighbors. Regularity is not assumed and is proved automatically below. -/
structure IsConwayNinetyNineGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  card_verts : Fintype.card V = 99
  common_adj : ∀ ⦃u v : V⦄, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = 1
  common_nonadj : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
    (G.neighborFinset u ∩ G.neighborFinset v).card = 2

/-- The all-ones matrix on `V` over `ℝ`. -/
def onesMatrix (V : Type*) : Matrix V V ℝ :=
  Matrix.of fun _ _ => (1 : ℝ)

@[simp]
theorem onesMatrix_apply {V : Type*} (u v : V) : onesMatrix V u v = 1 := rfl

theorem onesMatrix_transpose (V : Type*) : (onesMatrix V)ᵀ = onesMatrix V := by
  ext u v; rfl

section FoundationalProperties

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem onesMatrix_mul_onesMatrix (hG : IsConwayNinetyNineGraph G) :
    onesMatrix V * onesMatrix V = (99 : ℝ) • onesMatrix V := by
  ext u v
  simp [Matrix.mul_apply, hG.card_verts]

/-- The diagonal degree matrix of `G` over `ℝ`. -/
def degreeMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.diagonal fun v => (G.degree v : ℝ)

/-- Entrywise common-neighbor count via `(G.adjMatrix ℝ * G.adjMatrix ℝ) u v`. -/
theorem adjMatrix_mul_self_apply (u v : V) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) u v =
      ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ w : V, G.adjMatrix ℝ u w * G.adjMatrix ℝ w v =
      if w ∈ G.neighborFinset u ∩ G.neighborFinset v then (1 : ℝ) else 0 := by
    intro w
    by_cases hu : G.Adj u w <;> by_cases hv : G.Adj v w
    · have hvw : G.Adj w v := G.adj_symm hv
      have hmem : w ∈ G.neighborFinset u ∩ G.neighborFinset v := by
        simp [SimpleGraph.mem_neighborFinset, hu, hv]
      simp [SimpleGraph.adjMatrix_apply, hu, hvw, hmem]
    · have hvw : ¬ G.Adj w v := fun h => hv (G.adj_symm h)
      have hmem : w ∉ G.neighborFinset u ∩ G.neighborFinset v := by
        simp [SimpleGraph.mem_neighborFinset, hv]
      simp [SimpleGraph.adjMatrix_apply, hu, hvw, hmem]
    · have hmem : w ∉ G.neighborFinset u ∩ G.neighborFinset v := by
        simp [SimpleGraph.mem_neighborFinset, hu]
      simp [SimpleGraph.adjMatrix_apply, hu, hmem]
    · have hmem : w ∉ G.neighborFinset u ∩ G.neighborFinset v := by
        simp [SimpleGraph.mem_neighborFinset, hu]
      simp [SimpleGraph.adjMatrix_apply, hu, hmem]
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_univ_mem]

/-- Matrix form of the local common-neighbor conditions:
`A * A = D - 2 • 1 - A + 2 • J`. -/
theorem adjMatrix_mul_self_eq_degree (hG : IsConwayNinetyNineGraph G) :
    G.adjMatrix ℝ * G.adjMatrix ℝ =
      degreeMatrix G - (2 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
        (2 : ℝ) • onesMatrix V := by
  ext u v
  rw [adjMatrix_mul_self_apply]
  by_cases huv : u = v
  · subst huv
    simp only [Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, degreeMatrix, Matrix.diagonal_apply, ↓reduceIte,
      Matrix.one_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, onesMatrix_apply,
      smul_eq_mul]
    ring
  · by_cases hadj : G.Adj u v
    · have hc := hG.common_adj hadj
      simp only [hc, Nat.cast_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        degreeMatrix, Matrix.diagonal_apply, huv, ↓reduceIte, Matrix.one_apply_ne huv,
        SimpleGraph.adjMatrix_apply, hadj, onesMatrix_apply, smul_eq_mul]
      ring
    · have hc := hG.common_nonadj huv hadj
      simp only [hc, Nat.cast_ofNat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        degreeMatrix, Matrix.diagonal_apply, huv, ↓reduceIte, Matrix.one_apply_ne huv,
        SimpleGraph.adjMatrix_apply, hadj, onesMatrix_apply, smul_eq_mul]
      ring

/-- Row sum of `G.adjMatrix ℝ` at `u` equals `(G.degree u : ℝ)`. -/
theorem sum_adjMatrix_row (u : V) :
    (∑ w : V, G.adjMatrix ℝ u w) = (G.degree u : ℝ) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : ∀ w : V, G.adjMatrix ℝ u w = if w ∈ G.neighborFinset u then (1 : ℝ) else 0 := by
    intro w
    by_cases hw : G.Adj u w
    · have hm : w ∈ G.neighborFinset u := by rwa [SimpleGraph.mem_neighborFinset]
      simp [SimpleGraph.adjMatrix_apply, hw, hm]
    · have hm : w ∉ G.neighborFinset u := by rwa [SimpleGraph.mem_neighborFinset]
      simp [SimpleGraph.adjMatrix_apply, hw, hm]
  simp_rw [h]
  rw [Finset.sum_boole, Finset.filter_univ_mem]

/-- Column sum of `G.adjMatrix ℝ` at `v` equals `(G.degree v : ℝ)`. -/
theorem sum_adjMatrix_col (v : V) :
    (∑ w : V, G.adjMatrix ℝ w v) = (G.degree v : ℝ) := by
  have hsym : ∀ w : V, G.adjMatrix ℝ w v = G.adjMatrix ℝ v w := fun w => by
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  simp_rw [hsym]
  exact sum_adjMatrix_row v

theorem adjMatrix_mul_onesMatrix_apply (u v : V) :
    (G.adjMatrix ℝ * onesMatrix V) u v = (G.degree u : ℝ) := by
  rw [Matrix.mul_apply]
  simp_rw [onesMatrix_apply, mul_one]
  exact sum_adjMatrix_row u

theorem onesMatrix_mul_adjMatrix_apply (u v : V) :
    (onesMatrix V * G.adjMatrix ℝ) u v = (G.degree v : ℝ) := by
  rw [Matrix.mul_apply]
  simp_rw [onesMatrix_apply, one_mul]
  exact sum_adjMatrix_col v

/-- Every two vertices of a putative Conway 99-graph have the same degree, deduced via the
commutator `[A, A²] = 0`. -/
theorem degree_eq_degree (hG : IsConwayNinetyNineGraph G) (u v : V) :
    G.degree u = G.degree v := by
  have hcomm : G.adjMatrix ℝ * (G.adjMatrix ℝ * G.adjMatrix ℝ) -
      (G.adjMatrix ℝ * G.adjMatrix ℝ) * G.adjMatrix ℝ = 0 := by
    rw [Matrix.mul_assoc, sub_self]
  rw [adjMatrix_mul_self_eq_degree hG] at hcomm
  -- Distribute `A` over `D - 2 • 1 - A + 2 • J` on both sides.
  have hexp :
      G.adjMatrix ℝ * (degreeMatrix G - (2 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
          (2 : ℝ) • onesMatrix V) -
        (degreeMatrix G - (2 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
          (2 : ℝ) • onesMatrix V) * G.adjMatrix ℝ =
      (G.adjMatrix ℝ * degreeMatrix G - degreeMatrix G * G.adjMatrix ℝ) +
        (2 : ℝ) • (G.adjMatrix ℝ * onesMatrix V - onesMatrix V * G.adjMatrix ℝ) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_sub]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  rw [hexp] at hcomm
  have hentry := congr_fun (congr_fun hcomm u) v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    degreeMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, adjMatrix_mul_onesMatrix_apply,
    onesMatrix_mul_adjMatrix_apply, smul_eq_mul] at hentry
  have hfactor : (2 - G.adjMatrix ℝ u v) * ((G.degree u : ℝ) - (G.degree v : ℝ)) = 0 := by
    linarith
  have hnonzero : (2 : ℝ) - G.adjMatrix ℝ u v ≠ 0 := by
    rw [SimpleGraph.adjMatrix_apply]
    by_cases h : G.Adj u v
    · simp [h]; norm_num
    · simp [h]
  have hsub : (G.degree u : ℝ) - (G.degree v : ℝ) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hnonzero
  exact Nat.cast_injective (sub_eq_zero.mp hsub)

/-- Every vertex of a putative Conway 99-graph has degree `14`. -/
theorem degree_eq_fourteen (hG : IsConwayNinetyNineGraph G) (v : V) :
    G.degree v = 14 := by
  have h1 := congr_arg (fun M => (M * onesMatrix V) v v) (adjMatrix_mul_self_eq_degree hG)
  have hLHS : ((G.adjMatrix ℝ * G.adjMatrix ℝ) * onesMatrix V) v v = ((G.degree v : ℝ)) ^ 2 := by
    rw [Matrix.mul_assoc]
    have hAO : G.adjMatrix ℝ * onesMatrix V = (G.degree v : ℝ) • onesMatrix V := by
      ext a b
      rw [adjMatrix_mul_onesMatrix_apply, degree_eq_degree hG a v]
      simp
    rw [hAO, Matrix.mul_smul, hAO]
    simp [sq]
  have hRHS : ((degreeMatrix G - (2 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ +
      (2 : ℝ) • onesMatrix V) * onesMatrix V) v v = 196 := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      onesMatrix_mul_onesMatrix hG, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      adjMatrix_mul_onesMatrix_apply, onesMatrix_apply, smul_eq_mul]
    have hDO : (degreeMatrix G * onesMatrix V) v v = (G.degree v : ℝ) := by
      simp [degreeMatrix, Matrix.diagonal_mul]
    rw [hDO]
    ring
  rw [hLHS, hRHS] at h1
  have hsq_nat : G.degree v * G.degree v = 14 * 14 := by
    have hcast : ((G.degree v * G.degree v : ℕ) : ℝ) = ((14 * 14 : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_injective hcast
  nlinarith

/-- A putative Conway 99-graph is `14`-regular. -/
theorem isRegularOfDegree_fourteen (hG : IsConwayNinetyNineGraph G) :
    G.IsRegularOfDegree 14 :=
  fun v => degree_eq_fourteen hG v

/-- A putative Conway 99-graph has `693` edges. -/
theorem card_edgeFinset_eq_six_hundred_ninety_three (hG : IsConwayNinetyNineGraph G) :
    G.edgeFinset.card = 693 := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 99 * 14 := by
    simp [degree_eq_fourteen hG, hG.card_verts]
  omega

/-- Strongly regular adjacency matrix equation `A * A = 12 • 1 - A + 2 • J`. -/
theorem adjMatrix_mul_self_eq (hG : IsConwayNinetyNineGraph G) :
    G.adjMatrix ℝ * G.adjMatrix ℝ =
      (12 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ + (2 : ℝ) • onesMatrix V := by
  rw [adjMatrix_mul_self_eq_degree hG]
  have hD : degreeMatrix G = (14 : ℝ) • (1 : Matrix V V ℝ) := by
    ext u v
    by_cases h : u = v
    · subst h; simp [degreeMatrix, degree_eq_fourteen hG]
    · simp [degreeMatrix, h]
  rw [hD]
  ext u v
  by_cases h : u = v
  · subst h; simp; norm_num
  · simp [Matrix.one_apply_ne h]

/-- Row sum of `G.adjMatrix ℝ` against the all-ones matrix: `A * J = 14 • J`. -/
theorem adjMatrix_mul_onesMatrix (hG : IsConwayNinetyNineGraph G) :
    G.adjMatrix ℝ * onesMatrix V = (14 : ℝ) • onesMatrix V := by
  ext u v
  rw [adjMatrix_mul_onesMatrix_apply, degree_eq_fourteen hG]
  simp

/-- Column sum of `G.adjMatrix ℝ` against the all-ones matrix: `J * A = 14 • J`. -/
theorem onesMatrix_mul_adjMatrix (hG : IsConwayNinetyNineGraph G) :
    onesMatrix V * G.adjMatrix ℝ = (14 : ℝ) • onesMatrix V := by
  ext u v
  rw [onesMatrix_mul_adjMatrix_apply, degree_eq_fourteen hG]
  simp

/-- The explicit orthogonal projector onto the `-4`-eigenspace of `G.adjMatrix ℝ`:
`P_{-4} = (1 / 7) • (3 • 1 - A + (1 / 9) • J)`. -/
noncomputable def negFourProjector (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (1 / 7 : ℝ) • ((3 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ + (1 / 9 : ℝ) • onesMatrix V)

omit [Fintype V] in
theorem negFourProjector_transpose :
    (negFourProjector G)ᵀ = negFourProjector G := by
  unfold negFourProjector
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, SimpleGraph.transpose_adjMatrix, Matrix.transpose_smul,
    onesMatrix_transpose]

theorem negFourProjector_mul_self (hG : IsConwayNinetyNineGraph G) :
    negFourProjector G * negFourProjector G = negFourProjector G := by
  unfold negFourProjector
  rw [smul_mul_smul_comm]
  have hexp :
      ((3 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ + (1 / 9 : ℝ) • onesMatrix V) *
        ((3 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ + (1 / 9 : ℝ) • onesMatrix V) =
      (7 : ℝ) • ((3 : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ + (1 / 9 : ℝ) • onesMatrix V) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
      adjMatrix_mul_self_eq hG, adjMatrix_mul_onesMatrix hG, onesMatrix_mul_adjMatrix hG,
      onesMatrix_mul_onesMatrix hG]
    ext u v
    by_cases h : u = v
    · subst h; simp [SimpleGraph.adjMatrix_apply]; norm_num
    · by_cases hadj : G.Adj u v
      · simp [Matrix.one_apply_ne h, SimpleGraph.adjMatrix_apply, hadj]; norm_num
      · simp [Matrix.one_apply_ne h, SimpleGraph.adjMatrix_apply, hadj]; norm_num
  rw [hexp, smul_smul]
  norm_num

/-- Trace of the `-4`-eigenspace projector equals `44` (the multiplicity of eigenvalue `-4`). -/
theorem trace_negFourProjector (hG : IsConwayNinetyNineGraph G) :
    Matrix.trace (negFourProjector G) = 44 := by
  unfold negFourProjector
  simp [Matrix.trace, Matrix.diag, SimpleGraph.adjMatrix_apply, hG.card_verts]
  norm_num

/-- Every edge of a putative Conway 99-graph lies in a unique triangle (`3`-clique). -/
theorem card_triangles_through_edge (hG : IsConwayNinetyNineGraph G) {u v : V} (huv : G.Adj u v) :
    ((G.cliqueFinset 3).filter fun t => u ∈ t ∧ v ∈ t).card = 1 := by
  have hc := hG.common_adj huv
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  rw [Finset.eq_singleton_iff_unique_mem] at hw
  have hfilter : (G.cliqueFinset 3).filter (fun t => u ∈ t ∧ v ∈ t) = {({u, v, w} : Finset V)} := by
    ext t
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hclq, hcard⟩, hu, hv⟩
      have hne_uv : u ≠ v := G.ne_of_adj huv
      have hsub : ({u, v} : Finset V) ⊆ t := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard2 : ({u, v} : Finset V).card = 2 := Finset.card_pair hne_uv
      have hdiff_card : (t \ {u, v}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hcard, hcard2]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff_card
      have hz_mem : z ∈ t \ {u, v} := by rw [hz]; exact Finset.mem_singleton_self z
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
      rcases hz_mem with ⟨hzt, hzu, hzv⟩
      have hzu_adj : G.Adj u z := hclq hu hzt (Ne.symm hzu)
      have hzv_adj : G.Adj v z := hclq hv hzt (Ne.symm hzv)
      have hz_comm : z ∈ G.neighborFinset u ∩ G.neighborFinset v := by
        simp [SimpleGraph.mem_neighborFinset, hzu_adj, hzv_adj]
      have hzw : z = w := hw.2 z hz_comm
      subst hzw
      ext x
      constructor
      · intro hxt
        by_cases hxu : x = u
        · simp [hxu]
        · by_cases hxv : x = v
          · simp [hxv]
          · have hxd : x ∈ t \ {u, v} := by
              simp [hxt, hxu, hxv]
            rw [hz, Finset.mem_singleton] at hxd
            simp [hxd]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    · rintro rfl
      have hw_comm := hw.1
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        at hw_comm
      rcases hw_comm with ⟨huw, hvw⟩
      have hne_uv : u ≠ v := G.ne_of_adj huv
      have hne_uw : u ≠ w := G.ne_of_adj huw
      have hne_vw : v ≠ w := G.ne_of_adj hvw
      refine ⟨⟨?_, ?_⟩, by simp, by simp⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first
          | exact (hxy rfl).elim
          | exact huv
          | exact G.adj_symm huv
          | exact huw
          | exact G.adj_symm huw
          | exact hvw
          | exact G.adj_symm hvw
      · have hnot : u ∉ ({v, w} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_uv, hne_uw⟩
        rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hne_vw]
  rw [hfilter, Finset.card_singleton]

/-- A putative Conway 99-graph has exactly `231` triangles (`3`-cliques). -/
theorem card_triangles_eq_two_hundred_thirty_one (hG : IsConwayNinetyNineGraph G) :
    (G.cliqueFinset 3).card = 231 := by
  let adjPairs : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2
  have hadjPairs_card : adjPairs.card = 99 * 14 := by
    have hsum : adjPairs.card = ∑ u : V, (G.neighborFinset u).card := by
      have hpart : adjPairs =
          Finset.univ.biUnion fun u : V => (G.neighborFinset u).image fun v => (u, v) := by
        ext ⟨u, v⟩
        simp [adjPairs, SimpleGraph.mem_neighborFinset]
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ ?_
        intro a b h
        exact (Prod.mk.inj h).2
      · intro u _ u' _ huu'
        change Disjoint ((G.neighborFinset u).image fun v => (u, v))
          ((G.neighborFinset u').image fun v => (u', v))
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨v1, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨v2, _, heq⟩
        exact huu' (Prod.mk.inj heq).1.symm
    rw [hsum]
    simp [SimpleGraph.card_neighborFinset_eq_degree, degree_eq_fourteen hG, hG.card_verts]
  have hdouble :
      (∑ p ∈ adjPairs, ((G.cliqueFinset 3).filter fun t => p.1 ∈ t ∧ p.2 ∈ t).card) =
        ∑ t ∈ G.cliqueFinset 3, (adjPairs.filter fun p => p.1 ∈ t ∧ p.2 ∈ t).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hLHS : (∑ p ∈ adjPairs, ((G.cliqueFinset 3).filter fun t => p.1 ∈ t ∧ p.2 ∈ t).card) =
      99 * 14 := by
    have h1 : ∀ p ∈ adjPairs,
        ((G.cliqueFinset 3).filter fun t => p.1 ∈ t ∧ p.2 ∈ t).card = 1 := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact card_triangles_through_edge hG hp.2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hadjPairs_card]
  have hRHS : (∑ t ∈ G.cliqueFinset 3, (adjPairs.filter fun p => p.1 ∈ t ∧ p.2 ∈ t).card) =
      (G.cliqueFinset 3).card * 6 := by
    have h6 : ∀ t ∈ G.cliqueFinset 3,
        (adjPairs.filter fun p => p.1 ∈ t ∧ p.2 ∈ t).card = 6 := by
      intro t ht
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at ht
      rcases ht with ⟨hclq, hcard⟩
      have hset : adjPairs.filter (fun p => p.1 ∈ t ∧ p.2 ∈ t) = t.offDiag := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag, adjPairs]
        constructor
        · rintro ⟨hadj, hu, hv⟩
          exact ⟨hu, hv, G.ne_of_adj hadj⟩
        · rintro ⟨hu, hv, hne⟩
          exact ⟨hclq hu hv hne, hu, hv⟩
      rw [hset, Finset.offDiag_card, hcard]
    rw [Finset.sum_congr rfl h6, Finset.sum_const, smul_eq_mul]
  omega

/-- The second neighborhood `N₂(v₀) = V \ ({v₀} ∪ N₁(v₀))` of a base vertex `v₀`. -/
def secondNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) : Finset V :=
  Finset.univ.filter fun w => w ≠ v₀ ∧ ¬ G.Adj v₀ w

/-- The second neighborhood of every vertex in a putative Conway 99-graph has cardinality `84`. -/
theorem card_secondNeighborhood (hG : IsConwayNinetyNineGraph G) (v₀ : V) :
    (secondNeighborhood G v₀).card = 84 := by
  have hpart : (secondNeighborhood G v₀) = Finset.univ \ insert v₀ (G.neighborFinset v₀) := by
    ext w
    simp [secondNeighborhood, SimpleGraph.mem_neighborFinset]
  have hsub : insert v₀ (G.neighborFinset v₀) ⊆ Finset.univ := Finset.subset_univ _
  have hnotmem : v₀ ∉ G.neighborFinset v₀ := by simp [SimpleGraph.mem_neighborFinset]
  rw [hpart, Finset.card_sdiff_of_subset hsub, Finset.card_univ, hG.card_verts,
    Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree,
    degree_eq_fourteen hG]

/-- Every vertex `w ∈ N₂(v₀)` has `2` neighbors in `N₁(v₀)` and `12` neighbors inside `N₂(v₀)`. -/
theorem secondNeighborhood_internal_degree (hG : IsConwayNinetyNineGraph G) (v₀ w : V)
    (hw : w ∈ secondNeighborhood G v₀) :
    (G.neighborFinset w ∩ G.neighborFinset v₀).card = 2 ∧
      (G.neighborFinset w ∩ secondNeighborhood G v₀).card = 12 := by
  rw [secondNeighborhood, Finset.mem_filter] at hw
  rcases hw with ⟨_, hw_ne, hw_nonadj⟩
  have h1 : (G.neighborFinset w ∩ G.neighborFinset v₀).card = 2 :=
    hG.common_nonadj hw_ne (fun h => hw_nonadj (G.adj_symm h))
  have hdisj : Disjoint (G.neighborFinset w ∩ G.neighborFinset v₀)
      (G.neighborFinset w ∩ secondNeighborhood G v₀) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx1
    rw [Finset.mem_inter, secondNeighborhood, Finset.mem_filter] at hx2
    exact hx2.2.2.2 hx1.2
  have hunion : (G.neighborFinset w ∩ G.neighborFinset v₀) ∪
      (G.neighborFinset w ∩ secondNeighborhood G v₀) = G.neighborFinset w := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      secondNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hxw, _⟩ | ⟨hxw, _⟩) <;> exact hxw
    · intro hxw
      by_cases hxv0 : G.Adj v₀ x
      · exact Or.inl ⟨hxw, hxv0⟩
      · refine Or.inr ⟨hxw, ?_, hxv0⟩
        rintro rfl
        exact hw_nonadj (G.adj_symm hxw)
  have hcard_u := Finset.card_union_of_disjoint hdisj
  rw [hunion, SimpleGraph.card_neighborFinset_eq_degree, degree_eq_fourteen hG, h1] at hcard_u
  exact ⟨h1, by omega⟩

/-- The `84` non-adjacent unordered pairs inside `N₁(v₀)`. -/
def nonBladePairs (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) : Finset (Finset V) :=
  ((G.neighborFinset v₀).powersetCard 2).filter fun p => ∀ ⦃x y : V⦄, x ∈ p → y ∈ p → ¬ G.Adj x y

/-- Bijection between `N₂(v₀)` and `nonBladePairs G v₀`: sending `w ∈ N₂(v₀)` to its `2`-element
neighbor intersection `N₁(w) ∩ N₁(v₀)` inside `N₁(v₀)`. -/
theorem secondNeighborhood_bij_nonBladePairs (hG : IsConwayNinetyNineGraph G) (v₀ : V) :
    (nonBladePairs G v₀).card = 84 ∧
      Finset.image (fun w => G.neighborFinset w ∩ G.neighborFinset v₀)
        (secondNeighborhood G v₀) = nonBladePairs G v₀ := by
  have himg : Finset.image (fun w => G.neighborFinset w ∩ G.neighborFinset v₀)
      (secondNeighborhood G v₀) = nonBladePairs G v₀ := by
    ext p
    simp only [Finset.mem_image, nonBladePairs, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hcard2 := (secondNeighborhood_internal_degree hG v₀ w hw).1
      rw [secondNeighborhood, Finset.mem_filter] at hw
      rcases hw with ⟨_, hw_ne, _⟩
      refine ⟨⟨Finset.inter_subset_right, hcard2⟩, ?_⟩
      intro x y hx hy hxy
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx hy
      have hc := hG.common_adj hxy
      have hsub : ({v₀, w} : Finset V) ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp [SimpleGraph.mem_neighborFinset, G.adj_symm hx.2, G.adj_symm hy.2]
        · simp [SimpleGraph.mem_neighborFinset, G.adj_symm hx.1, G.adj_symm hy.1]
      have hle := Finset.card_le_card hsub
      rw [hc, Finset.card_pair hw_ne.symm] at hle
      omega
    · rintro ⟨⟨hp_sub, hp_card⟩, hp_nonadj⟩
      obtain ⟨x, y, hxy_ne, rfl⟩ := Finset.card_eq_two.mp hp_card
      have hx_v0 : G.Adj v₀ x := by
        have := hp_sub (by simp : x ∈ ({x, y} : Finset V))
        rwa [SimpleGraph.mem_neighborFinset] at this
      have hy_v0 : G.Adj v₀ y := by
        have := hp_sub (by simp : y ∈ ({x, y} : Finset V))
        rwa [SimpleGraph.mem_neighborFinset] at this
      have hnon : ¬ G.Adj x y := hp_nonadj (by simp) (by simp)
      have hc := hG.common_nonadj hxy_ne hnon
      have hv0_mem : v₀ ∈ G.neighborFinset x ∩ G.neighborFinset y := by
        simp [SimpleGraph.mem_neighborFinset, G.adj_symm hx_v0, G.adj_symm hy_v0]
      have hdiff : ((G.neighborFinset x ∩ G.neighborFinset y) \ {v₀}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv0_mem), hc,
          Finset.card_singleton]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff
      have hw_mem : w ∈ (G.neighborFinset x ∩ G.neighborFinset y) \ {v₀} := by
        rw [hw_eq]; exact Finset.mem_singleton_self w
      rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw_mem
      rcases hw_mem with ⟨⟨hxw, hyw⟩, hw_ne_v0⟩
      have hw_not_adj_v0 : ¬ G.Adj v₀ w := by
        intro hv0w
        -- If `v₀ ~ w`, then `x` and `y` (`x ≠ y`) are both common neighbors of `v₀` and `w`,
        -- contradicting `λ = 1` for the edge `v₀ ~ w`.
        have hc_vw := hG.common_adj hv0w
        have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset v₀ ∩ G.neighborFinset w := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · simp [SimpleGraph.mem_neighborFinset, hx_v0, G.adj_symm hxw]
          · simp [SimpleGraph.mem_neighborFinset, hy_v0, G.adj_symm hyw]
        have hle := Finset.card_le_card hsub
        rw [hc_vw, Finset.card_pair hxy_ne] at hle
        omega
      have hw_sec : w ∈ secondNeighborhood G v₀ := by
        simp [secondNeighborhood, hw_ne_v0, hw_not_adj_v0]
      refine ⟨w, hw_sec, ?_⟩
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact ⟨G.adj_symm hxw, hx_v0⟩
        · rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
          exact ⟨G.adj_symm hyw, hy_v0⟩
      · rw [(secondNeighborhood_internal_degree hG v₀ w hw_sec).1, Finset.card_pair hxy_ne]
  have hinj : Set.InjOn (fun w => G.neighborFinset w ∩ G.neighborFinset v₀)
      (secondNeighborhood G v₀) := by
    intro w1 hw1 w2 hw2 hsame
    by_contra hne
    have hcard2 := (secondNeighborhood_internal_degree hG v₀ w1 hw1).1
    obtain ⟨x, y, hxy_ne, hpair⟩ := Finset.card_eq_two.mp hcard2
    have hx1 : x ∈ G.neighborFinset w1 ∩ G.neighborFinset v₀ := by rw [hpair]; simp
    have hy1 : y ∈ G.neighborFinset w1 ∩ G.neighborFinset v₀ := by rw [hpair]; simp
    dsimp only at hsame
    have hx2 : x ∈ G.neighborFinset w2 ∩ G.neighborFinset v₀ := by rwa [← hsame]
    have hy2 : y ∈ G.neighborFinset w2 ∩ G.neighborFinset v₀ := by rwa [← hsame]
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      at hx1 hy1 hx2 hy2
    rw [Finset.mem_coe, secondNeighborhood, Finset.mem_filter] at hw1 hw2
    -- `x` and `y` share three distinct common neighbors `v₀`, `w1`, `w2`, impossible (`≤ 2`)!
    have hsub : ({v₀, w1, w2} : Finset V) ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simp [SimpleGraph.mem_neighborFinset, G.adj_symm hx1.2, G.adj_symm hy1.2]
      · simp [SimpleGraph.mem_neighborFinset, G.adj_symm hx1.1, G.adj_symm hy1.1]
      · simp [SimpleGraph.mem_neighborFinset, G.adj_symm hx2.1, G.adj_symm hy2.1]
    have hcard3 : ({v₀, w1, w2} : Finset V).card = 3 := by
      have hnot : v₀ ∉ ({w1, w2} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hw1.2.1, Ne.symm hw2.2.1⟩
      rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hne]
    have hle := Finset.card_le_card hsub
    rw [hcard3] at hle
    by_cases hxy_adj : G.Adj x y
    · rw [hG.common_adj hxy_adj] at hle; omega
    · rw [hG.common_nonadj hxy_ne hxy_adj] at hle; omega
  refine ⟨?_, himg⟩
  rw [← himg, Finset.card_image_of_injOn hinj, card_secondNeighborhood hG v₀]

end FoundationalProperties

end TruthMines.ConwayNinetyNineGraph
