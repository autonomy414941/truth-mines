module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Logic.Relation

/-!
# Definitions and Claims for Polytopality of Firsching's Sphere `F374225`

This module defines the 12 explicit integer vertices (`f374225IntTuple`, `f374225IntPoint`,
`f374225Point`), the 54 tetrahedral facets (`f374225FacetTuples`, `quadFinset`, `f374225Facets`),
the edges, ridges, and ridge adjacency (`f374225Edges`, `f374225Ridges`, `RidgeAdjacent`),
hyperplane predicates (`hyperplane`, `IsSupportingHyperplane`, `IsStrictSupportingHyperplane`),
`f374225Polytope`, and the closed claim `Claim.firschingF374225Polytopality`.
-/

@[expose] public section

namespace TruthMines.Geometry.NeighborlySpherePolytopality

/-- The 12 explicit integer 4-tuples giving the realization of `F374225`. -/
def f374225IntTuple : Fin 12 → ℤ × ℤ × ℤ × ℤ
  | ⟨0, _⟩  => (3096, 29190, -4945, -13571)
  | ⟨1, _⟩  => (12253, 16601, -4991, -4482)
  | ⟨2, _⟩  => (3065, 29705, -4037, -2690)
  | ⟨3, _⟩  => (3306, 23521, -5137, 1094)
  | ⟨4, _⟩  => (4141, 43275, -3553, -12014)
  | ⟨5, _⟩  => (-247, 34255, 5084, -10925)
  | ⟨6, _⟩  => (-14355, -70794, 13822, 28190)
  | ⟨7, _⟩  => (-12300, -60082, 10178, 5346)
  | ⟨8, _⟩  => (221, 24251, 10240, -11086)
  | ⟨9, _⟩  => (-10190, -49079, 6451, -18030)
  | ⟨10, _⟩ => (4278, -70729, -13539, 52994)
  | ⟨11, _⟩ => (3406, 21110, -5574, 2564)

/-- Integer coordinates `Fin 12 → Fin 4 → ℤ` of the realization of `F374225`. -/
def f374225IntPoint (i : Fin 12) : Fin 4 → ℤ
  | ⟨0, _⟩ => (f374225IntTuple i).1
  | ⟨1, _⟩ => (f374225IntTuple i).2.1
  | ⟨2, _⟩ => (f374225IntTuple i).2.2.1
  | ⟨3, _⟩ => (f374225IntTuple i).2.2.2

/-- Real coordinates `Fin 12 → (Fin 4 → ℝ)` of the realization of `F374225`. -/
def f374225Point (i : Fin 12) : Fin 4 → ℝ :=
  fun k ↦ (f374225IntPoint i k : ℝ)

/-- The 54 sorted 4-tuples of vertices forming the tetrahedral facets of `F374225`. -/
def f374225FacetTuples : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) :=
  [ (0, 1, 4, 8), (0, 1, 4, 10), (0, 1, 8, 9), (0, 1, 9, 10), (0, 2, 3, 6),
    (0, 2, 3, 11), (0, 2, 4, 9), (0, 2, 4, 11), (0, 2, 6, 7), (0, 2, 7, 9),
    (0, 3, 6, 7), (0, 3, 7, 9), (0, 3, 9, 11), (0, 4, 5, 8), (0, 4, 5, 9),
    (0, 4, 10, 11), (0, 5, 8, 9), (0, 9, 10, 11), (1, 2, 3, 4), (1, 2, 3, 8),
    (1, 2, 4, 5), (1, 2, 5, 8), (1, 3, 4, 11), (1, 3, 8, 11), (1, 4, 5, 8),
    (1, 4, 10, 11), (1, 6, 7, 9), (1, 6, 7, 10), (1, 6, 8, 9), (1, 6, 8, 10),
    (1, 7, 9, 10), (1, 8, 10, 11), (2, 3, 4, 11), (2, 3, 5, 6), (2, 3, 5, 10),
    (2, 3, 8, 10), (2, 4, 5, 6), (2, 4, 6, 7), (2, 4, 7, 9), (2, 5, 8, 10),
    (3, 5, 6, 11), (3, 5, 10, 11), (3, 6, 7, 11), (3, 7, 9, 11), (3, 8, 10, 11),
    (4, 5, 6, 7), (4, 5, 7, 9), (5, 6, 7, 8), (5, 6, 8, 10), (5, 6, 10, 11),
    (5, 7, 8, 9), (6, 7, 8, 9), (6, 7, 10, 11), (7, 9, 10, 11) ]

/-- Convert a 4-tuple of vertices to a 4-element `Finset (Fin 12)`. -/
def quadFinset (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) : Finset (Fin 12) :=
  {t.1, t.2.1, t.2.2.1, t.2.2.2}

/-- The set of 54 tetrahedral facets of Firsching's 12-vertex neighborly 3-sphere `F374225`. -/
def f374225Facets : Finset (Finset (Fin 12)) :=
  (f374225FacetTuples.map quadFinset).toFinset

/-- The set of 2-element edges contained in facets of `F374225`. -/
def f374225Edges : Finset (Finset (Fin 12)) :=
  (Finset.powersetCard 2 (Finset.univ : Finset (Fin 12))).filter
    (fun E ↦ ∃ F ∈ f374225Facets, E ⊆ F)

/-- The set of 3-element ridges of `F374225`. -/
def f374225Ridges : Finset (Finset (Fin 12)) :=
  (Finset.powersetCard 3 (Finset.univ : Finset (Fin 12))).filter
    (fun R ↦ ∃ F ∈ f374225Facets, R ⊆ F)

/-- Two distinct facets of `F374225` are ridge-adjacent if they share a 3-element ridge. -/
def RidgeAdjacent (F G : Finset (Fin 12)) : Prop :=
  F ∈ f374225Facets ∧ G ∈ f374225Facets ∧ F ≠ G ∧ (F ∩ G).card = 3

/-- The affine hyperplane `{x ∈ ℝ^4 | φ x = c}` defined by a linear functional `φ` and level `c`. -/
def hyperplane (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | φ x = c}

/-- A nontrivial supporting hyperplane of `P ⊆ ℝ^4`. -/
def IsSupportingHyperplane (P : Set (Fin 4 → ℝ)) (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  φ ≠ 0 ∧ (∃ x ∈ P, φ x = c) ∧ ((∀ x ∈ P, φ x ≤ c) ∨ (∀ x ∈ P, c ≤ φ x))

/-- A strict supporting hyperplane of `P ⊆ ℝ^4`. -/
def IsStrictSupportingHyperplane (P : Set (Fin 4 → ℝ)) (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  IsSupportingHyperplane P φ c ∧ ∃ x ∈ P, φ x ≠ c

/-- The 4-dimensional convex polytope spanned by the 12 explicit vertices of `F374225`. -/
abbrev f374225Polytope : Set (Fin 4 → ℝ) :=
  convexHull ℝ (Set.range f374225Point)

/-- Complete bundled statement of the 4-polytope realizability of Firsching's neighborly 3-sphere
`F374225`. -/
def FirschingF374225PolytopalityStatement : Prop :=
  ((∀ i : Fin 12, ∀ k : Fin 4, |f374225IntPoint i k| ≤ 70794) ∧
   Function.Injective f374225Point ∧
   (∀ S : Finset (Fin 12), S.card = 5 → AffineIndependent ℝ (fun i : S ↦ f374225Point i)) ∧
   (∀ F : Finset (Fin 12), F.card = 4 → AffineIndependent ℝ (fun i : F ↦ f374225Point i)) ∧
   (∀ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), φ ≠ 0 →
     (Finset.univ.filter (fun i : Fin 12 ↦ φ (f374225Point i) = c)).card ≤ 4) ∧
   affineSpan ℝ f374225Polytope = ⊤) ∧
  ((∀ F ∈ f374225Facets,
     ∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
       IsStrictSupportingHyperplane f374225Polytope φ c ∧
       f374225Polytope ∩ hyperplane φ c = convexHull ℝ (f374225Point '' (F : Set (Fin 12))) ∧
       AffineIndependent ℝ (fun i : F ↦ f374225Point i)) ∧
   Set.extremePoints ℝ f374225Polytope = Set.range f374225Point) ∧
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
  (f374225Facets.card = 54 ∧
   (∀ F ∈ f374225Facets, F.card = 4) ∧
   (∀ u v : Fin 12, u ≠ v → ∃ F ∈ f374225Facets, u ∈ F ∧ v ∈ F) ∧
   f374225Edges.card = 66 ∧
   (∀ R : Finset (Fin 12), R.card = 3 → (∃ F ∈ f374225Facets, R ⊆ F) →
     (f374225Facets.filter (fun F ↦ R ⊆ F)).card = 2) ∧
   f374225Ridges.card = 108 ∧
   (∀ F ∈ f374225Facets, ∀ G ∈ f374225Facets, Relation.ReflTransGen RidgeAdjacent F G))

def FirschingF374225Polytopality : Prop :=
  FirschingF374225PolytopalityStatement

/-! ## Claims -/

def Claim.firschingF374225Polytopality : Prop :=
  FirschingF374225Polytopality

end TruthMines.Geometry.NeighborlySpherePolytopality
