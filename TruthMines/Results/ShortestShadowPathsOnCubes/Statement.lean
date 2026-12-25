module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

@[expose] public section

/-!
# Shortest shadows of geometric cubes

A vertex labelled by a bit string is a point of real affine space. The nonempty exposed
faces of its convex hull have precisely the labelled vertex sets of the standard cube.
A shadow is defined by the complete argmax of a pencil of real linear functionals.
-/
namespace TruthMines.Results.ShortestShadowPathsOnCubes

abbrev Vertex (d : ℕ) := Fin d → Bool
abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Objective (d : ℕ) := Space d →ₗ[ℝ] ℝ

/-- The coordinates in `s` may vary. All other coordinates agree with `u`. -/
def box {d : ℕ} (s : Finset (Fin d)) (u : Vertex d) : Set (Vertex d) :=
  {x | ∀ i, i ∉ s → x i = u i}

/-- Labels maximizing a score over the indicated set of labels. -/
def winners {X : Type*} (S : Set X) (f : X → ℝ) : Set X :=
  {x | x ∈ S ∧ ∀ y ∈ S, f y ≤ f x}

/-- V-representation with an identification of the nonempty exposed-face lattice with
the coordinate faces of a cube. Faces are specified by their vertices. -/
structure Cube (d : ℕ) where
  point : Vertex d → Space d
  injective : Function.Injective point
  spans : affineSpan ℝ (Set.range point) = ⊤
  faces : ∀ S : Set (Vertex d), S.Nonempty →
    ((∃ a : Objective d, winners Set.univ (fun x => a (point x)) = S) ↔
      ∃ s u, S = box s u)

/-- The realized polytope in its ambient real vector space. -/
def Cube.body {d : ℕ} (P : Cube d) : Set (Space d) := convexHull ℝ (Set.range P.point)

def pencil {d : ℕ} (P : Cube d) (w c : Objective d) (t : ℝ) (x : Vertex d) : ℝ :=
  w (P.point x) + t * c (P.point x)

def differs {d : ℕ} (u v : Vertex d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => u i ≠ v i)

/-- One edge of the labelled cube, in direction `i`. -/
def Flip {d : ℕ} (i : Fin d) (u v : Vertex d) : Prop :=
  u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j

/-- Exact trace over a closed time interval. A pivot has one interior switch, at which
precisely the two indicated edge endpoints maximize. Concatenation records each pivot
direction once, allowing arbitrary dwell intervals. -/
inductive Trace {d : ℕ} (Q : ℝ → Set (Vertex d)) :
    ℝ → ℝ → Vertex d → Vertex d → List (Fin d) → Prop where
  | dwell {a b u} (hab : a ≤ b) (h : ∀ t, a ≤ t → t ≤ b → Q t = {u}) :
      Trace Q a b u u []
  | pivot {a b u v i} (h : Flip i u v) (τ : ℝ) (ha : a < τ) (hb : τ < b)
      (before : ∀ t, a ≤ t → t < τ → Q t = {u})
      (atSwitch : Q τ = {u, v}) (after : ∀ t, τ < t → t ≤ b → Q t = {v}) :
      Trace Q a b u v [i]
  | join {a b c u v z l r} (left : Trace Q a b u v l) (right : Trace Q b c v z r) :
      Trace Q a c u z (l ++ r)

/-- An entire finite-time shadow followed by its constant terminal ray. -/
def Shadows {d : ℕ} (P : Cube d) (S : Set (Vertex d)) (w c : Objective d)
    (u v : Vertex d) (steps : List (Fin d)) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ Trace (fun t => winners S (pencil P w c t)) 0 T u v steps ∧
    ∀ t, T ≤ t → winners S (pencil P w c t) = {v}

/-- Geometric edge graph on vertex labels. Its adjacency predicate exposes precisely two
distinct vertices by an actual linear objective. -/
def Cube.graph {d : ℕ} (P : Cube d) : SimpleGraph (Vertex d) where
  Adj x y := x ≠ y ∧ ∃ a : Objective d, winners Set.univ (fun z => a (P.point z)) = {x,y}
  symm := by
    constructor
    rintro x y ⟨hne,a,ha⟩
    exact ⟨hne.symm,a,ha.trans (Set.pair_comm _ _)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Black's shortest-shadow question in graph-distance form, for every fixed target
objective, including targets constant on a positive-dimensional face. -/
def ShortestPathStatement : Prop :=
  ∀ (d : ℕ) (P : Cube d) (u : Vertex d) (c : Objective d),
    let F := winners Set.univ (fun x => c (P.point x))
    ∃ (v : Vertex d) (w : Objective d) (steps : List (Fin d)),
      v ∈ F ∧ (∀ x ∈ F, x ≠ v → P.graph.dist u v < P.graph.dist u x) ∧
      winners P.body w = {P.point u} ∧ Shadows P Set.univ w c u v steps ∧
      steps.length = P.graph.dist u v ∧ steps.length ≤ d

/-- Independent source and target catalogs shared by every ordered pair. The permutation
lists the original coordinate labels in the prescribed order. -/
def EndpointCatalogStatement : Prop :=
  ∀ (d : ℕ) (P : Cube d) (order : Fin d ≃ Fin d),
    ∃ w c : Vertex d → Objective d,
      (∀ u, winners Set.univ (fun x => w u (P.point x)) = {u}) ∧
      (∀ v, winners Set.univ (fun x => c v (P.point x)) = {v}) ∧
      ∀ u v, Shadows P Set.univ (w u) (c v) u v
        ((List.ofFn order).filter (fun i => u i != v i))

/-- Theorem 1. A prescribed objective admits an auxiliary objective realizing the
distance from any starting vertex to its maximizing face. -/
def Claim.shortestCubeShadow : Prop := ShortestPathStatement

/-- Theorem 2. Two catalogs of objectives realize every ordered pair of vertices,
with the differing coordinates traversed in a single prescribed order. -/
def Claim.cubeShadowCatalogs : Prop := EndpointCatalogStatement

/-- On the whole convex body, the nonempty exposed sets in Mathlib's sense are
exactly the convex hulls of the coordinate faces in the labelling. -/
def Claim.exposed_iff_box_hull : Prop :=
  ∀ {d : ℕ} (P : Cube d) {F : Set (Space d)}, F.Nonempty →
    (IsExposed ℝ P.body F ↔ ∃ s u, F = convexHull ℝ (P.point '' box s u))

/-- The labelled vertices are precisely the Mathlib extreme points of the realization. -/
def Claim.extremePoints_body : Prop :=
  ∀ {d : ℕ} (P : Cube d), P.body.extremePoints ℝ = Set.range P.point

/-- Each edge of the graph is exposed as the full geometric segment in the convex body. -/
def Claim.exposed_edge_segment : Prop :=
  ∀ {d : ℕ} (P : Cube d) {u v : Vertex d}, P.graph.Adj u v →
    IsExposed ℝ P.body (segment ℝ (P.point u) (P.point v))

end TruthMines.Results.ShortestShadowPathsOnCubes
