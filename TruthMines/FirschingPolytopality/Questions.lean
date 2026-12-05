import TruthMines.Frontier
import TruthMines.FirschingPolytopality.Realization

/-!
# Named Question and Frontier for Polytopality of Firsching's Sphere `F374225`

This module bundles and registers the end-to-end formal proof of the 4-polytope realizability of
Firsching's 12-vertex neighborly 3-sphere `F374225` (Firsching, *Math. Program.* 166 (2017),
Theorem 21(iv) and the first half of Question 4) from
`experiments/firsching-polytope-realizability/README.md`:

* `FirschingF374225Polytopality`:
  1. **Explicit integer realization and strict general position**: the 12 explicit integer points
     `f374225Point : Fin 12 → (Fin 4 → ℝ)` (all coordinates in `[-70794, 70794]`) are injective,
     satisfy affine independence on all `792` five-element subsets and all `495` four-element
     subsets, place at most `4` vertices on any nontrivial hyperplane in `ℝ^4`, and span a
     full-dimensional 4-polytope `f374225Polytope := convexHull ℝ (Set.range f374225Point)`
     (`affineSpan ℝ f374225Polytope = ⊤`).
  2. **Exact facets and extreme points**: each of the `54` facets `F ∈ f374225Facets` determines a
     strict supporting hyperplane `H_F` of `f374225Polytope` such that
     `f374225Polytope ∩ H_F = convexHull ℝ (f374225Point '' F)` is a 3-simplex facet, and the
     extreme points of `f374225Polytope` are precisely the `12` points `Set.range f374225Point`.
  3. **Complete facet classification**: for every 4-element subset `F ⊆ Fin 12`, all 8 remaining
     vertices lie strictly on one side of a hyperplane through `F` if and only if
     `F ∈ f374225Facets`; moreover, every nontrivial supporting hyperplane `H` of `f374225Polytope`
     containing at least `4` vertices satisfies `H ∩ Set.range f374225Point = f374225Point '' F`
     and `f374225Polytope ∩ H = convexHull ℝ (f374225Point '' F)` for a unique `F ∈ f374225Facets`.
  4. **2-neighborly closed 3-pseudomanifold combinatorics**: `f374225Facets` has `54` four-element
     facets, all `66 = C(12, 2)` edges (2-neighborly), `108` ridges each contained in exactly `2`
     facets, and a connected dual facet-ridge graph.

Scope note (matching `experiments/firsching-polytope-realizability/README.md`):
- This formalizes the polytopality of Firsching's single remaining 12-vertex neighborly 3-sphere
  `F374225`, settling the first half of Firsching (2017, Question 4) and completing the missing case
  of Theorem 21(iv).
- The corollary count (`556,062` combinatorial types of neighborly 4-polytopes on 12 vertices)
  additionally relies on the prior Miyata–Padrol (2015) enumeration of all `556,144` neighborly
  rank-5 oriented matroids and Firsching's (2017) classification of the other `556,143` cases, which
  are not formalized here.
- The second half of Question 4 (inscribability of `F374225`), Question 5 (the 14-vertex sphere
  `T2775`), and Question 2 (inscribability of the thirteen 10-vertex polytopes) remain open and are
  not part of this theorem.
-/

namespace TruthMines.FirschingPolytopality

/-- Complete bundled statement of the 4-polytope realizability of Firsching's neighborly 3-sphere
`F374225`, directly over Mathlib's `convexHull ℝ`, `Set.extremePoints ℝ`, `AffineIndependent ℝ`,
`affineSpan ℝ`, and supporting hyperplanes in `ℝ^4`. -/
def FirschingF374225PolytopalityStatement : Prop :=
  -- (a) Explicit integer bounds, strict general position (all 792 five-tuples and all 495
  -- four-tuples affinely independent), injectivity, hyperplane capacity <= 4, full 4-dimensionality
  ((∀ i : Fin 12, ∀ k : Fin 4, |f374225IntPoint i k| ≤ 70794) ∧
   Function.Injective f374225Point ∧
   (∀ S : Finset (Fin 12), S.card = 5 → AffineIndependent ℝ (fun i : S ↦ f374225Point i)) ∧
   (∀ F : Finset (Fin 12), F.card = 4 → AffineIndependent ℝ (fun i : F ↦ f374225Point i)) ∧
   (∀ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), φ ≠ 0 →
     (Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)).card ≤ 4) ∧
   affineSpan ℝ f374225Polytope = ⊤) ∧
  -- (b) All 54 facets are strict 3-simplex facets of convexHull ℝ (Set.range f374225Point),
  -- and extreme points = the 12 vertices
  ((∀ F ∈ f374225Facets,
     ∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
       IsStrictSupportingHyperplane f374225Polytope φ c ∧
       f374225Polytope ∩ hyperplane φ c = convexHull ℝ (f374225Point '' (F : Set (Fin 12))) ∧
       AffineIndependent ℝ (fun i : F ↦ f374225Point i)) ∧
   Set.extremePoints ℝ f374225Polytope = Set.range f374225Point) ∧
  -- (c) Exact 4-subset one-sidedness iff membership in f374225Facets, exposed face = convex hull
  -- of its on-hyperplane vertices (<= 4) for every supporting hyperplane, and unique facet
  -- identification whenever a supporting hyperplane contains at least 4 vertices
  ((∀ F : Finset (Fin 12), F.card = 4 →
     ((∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
       φ ≠ 0 ∧ (∀ u ∈ F, φ (f374225Point u) = c) ∧
       ((∀ v ∉ F, φ (f374225Point v) < c) ∨ (∀ v ∉ F, c < φ (f374225Point v)))) ↔
     F ∈ f374225Facets)) ∧
   (∀ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
     IsSupportingHyperplane f374225Polytope φ c →
     let S := Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)
     S.card ≤ 4 ∧
     hyperplane φ c ∩ Set.range f374225Point = f374225Point '' (S : Set (Fin 12)) ∧
     f374225Polytope ∩ hyperplane φ c = convexHull ℝ (f374225Point '' (S : Set (Fin 12)))) ∧
   (∀ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
     IsSupportingHyperplane f374225Polytope φ c →
     4 ≤ (Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)).card →
     ∃! F : Finset (Fin 12),
       F ∈ f374225Facets ∧
       hyperplane φ c ∩ Set.range f374225Point = f374225Point '' (F : Set (Fin 12)) ∧
       f374225Polytope ∩ hyperplane φ c = convexHull ℝ (f374225Point '' (F : Set (Fin 12))))) ∧
  -- (d) 2-neighborly closed 3-pseudomanifold combinatorics with connected dual facet graph
  (f374225Facets.card = 54 ∧
   (∀ F ∈ f374225Facets, F.card = 4) ∧
   (∀ u v : Fin 12, u ≠ v → ∃ F ∈ f374225Facets, u ∈ F ∧ v ∈ F) ∧
   f374225Edges.card = 66 ∧
   (∀ R : Finset (Fin 12), R.card = 3 → (∃ F ∈ f374225Facets, R ⊆ F) →
     (f374225Facets.filter (fun F ↦ R ⊆ F)).card = 2) ∧
   f374225Ridges.card = 108 ∧
   (∀ F ∈ f374225Facets, ∀ G ∈ f374225Facets, Relation.ReflTransGen RidgeAdjacent F G))

/-- Complete proof of `FirschingF374225PolytopalityStatement`. -/
theorem firsching_f374225_polytopality : FirschingF374225PolytopalityStatement := by
  refine ⟨⟨f374225IntPoint_abs_le, f374225Point_injective, f374225_affineIndependent_five,
      f374225_affineIndependent_four, f374225_hyperplane_card_le_four, f374225_full_dimensional⟩,
    ⟨fun F hF ↦ ?_, f374225_extremePoints_eq_range⟩,
    ⟨f374225_fourSubset_oneSided_iff, f374225_supportingHyperplane_face_eq_convexHull,
      f374225_supportingHyperplane_four_vertices_unique_facet⟩,
    ⟨f374225Facets_card, fun _ hF ↦ card_eq_four_of_mem_f374225Facets hF,
      f374225_two_neighborly, f374225Edges_card, ridge_in_exactly_two_facets,
      f374225Ridges_card, f374225_facet_graph_connected⟩⟩
  obtain ⟨φ, c, hsup, _, _, hInter, hInd⟩ := f374225_facet_realized hF
  exact ⟨φ, c, hsup, hInter, hInd⟩

/-! ## Settled questions -/

/-- **Polytopality of Firsching's Neighborly 3-Sphere `F374225`** (settling the open case of
M. Firsching, *Math. Program.* 166 (2017), Theorem 21(iv) and answering the first half of
Question 4): the 12-vertex 2-neighborly simplicial 3-sphere `F374225` (54 facets, 108 ridges, 66
edges, connected dual facet-ridge graph) is realized as the exact boundary complex of the
4-dimensional convex polytope `convexHull ℝ (Set.range f374225Point)` spanned by 12 explicit
integer points in `[-70794, 70794]^4` in strict general position, where every exposed face is the
convex hull of at most 4 on-hyperplane vertices and the 4-vertex exposed faces are uniquely the 54
facets of `F374225`. Combined externally with the Miyata–Padrol (2015) / Firsching (2017) census of
the remaining 556,143 cases, this settles the number of combinatorial types of neighborly
4-polytopes on 12 vertices as 556,062; inscribability (second half of Question 4), `T2775`
(Question 5), and the thirteen 10-vertex spheres (Question 2) are separate and not formalized here.
Settled by `firsching_f374225_polytopality`. -/
@[open_question, search_keys "Firsching" "F374225" "neighborly 4-polytope" "simplicial 3-sphere" "polytopality" "realizability" "convex hull" "supporting hyperplane"]
def FirschingF374225Polytopality : Prop :=
  FirschingF374225PolytopalityStatement

/-- Proof of `FirschingF374225Polytopality` from `firsching_f374225_polytopality`. -/
theorem firschingF374225Polytopality_proved : FirschingF374225Polytopality :=
  firsching_f374225_polytopality

end TruthMines.FirschingPolytopality
