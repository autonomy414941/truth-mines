module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Statements for Higher-Dimensional and Spatial Erdős–Szekeres Numbers and Convex Holes

Defines strict general position (`InGeneralPosition`), convex position (`InConvexPosition`),
empty convex polytopes / convex holes (`IsConvexHole`), `HasConvexPolytope`, `HasConvexHole`, and
the exact `ENat` thresholds `erdosSzekeresThreshold` and `convexHoleThreshold`, together with all
14 settled lower-bound claims across dimensions `3`, `4`, and `5`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HigherDimErdosSzekeres

/-- A finite point set `pts` in `ℝ^dim` is in strict general position if every `(dim + 1)`-element
subset of `pts` is affinely independent over `ℝ`. -/
def InGeneralPosition (dim : ℕ) (pts : Finset (Fin dim → ℝ)) : Prop :=
  ∀ sub : Finset (Fin dim → ℝ), sub ⊆ pts → sub.card = dim + 1 →
    AffineIndependent ℝ (fun pt : sub => (pt : Fin dim → ℝ))

/-- A finite point set `sub` in `ℝ^dim` is in convex position if no point of `sub` lies in the
convex hull of the remaining points of `sub`. -/
def InConvexPosition (dim : ℕ) (sub : Finset (Fin dim → ℝ)) : Prop :=
  ∀ pt ∈ sub, pt ∉ convexHull ℝ ((sub.erase pt : Finset (Fin dim → ℝ)) : Set (Fin dim → ℝ))

/-- A subset `sub` of `pts` is a convex hole (empty convex polytope) in `pts` if `sub` is in convex
position and no point of `pts \ sub` lies in `convexHull ℝ sub`. -/
def IsConvexHole (dim : ℕ) (pts sub : Finset (Fin dim → ℝ)) : Prop :=
  sub ⊆ pts ∧ InConvexPosition dim sub ∧
    ∀ pt ∈ pts, pt ∉ sub → pt ∉ convexHull ℝ (sub : Set (Fin dim → ℝ))

/-- `pts` contains a `size`-element subset in convex position (a convex `size`-polytope). -/
def HasConvexPolytope (dim size : ℕ) (pts : Finset (Fin dim → ℝ)) : Prop :=
  ∃ sub ⊆ pts, sub.card = size ∧ InConvexPosition dim sub

/-- `pts` contains a `size`-element convex hole. -/
def HasConvexHole (dim size : ℕ) (pts : Finset (Fin dim → ℝ)) : Prop :=
  ∃ sub : Finset (Fin dim → ℝ), sub.card = size ∧ IsConvexHole dim pts sub

/-- The exact higher-dimensional Erdős–Szekeres number `g^(dim)(size)` as an `ENat`. -/
noncomputable def erdosSzekeresThreshold (dim size : ℕ) : ENat :=
  sInf {bound : ENat |
    ∃ cardBound : ℕ, bound = (cardBound : ENat) ∧
      ∀ pts : Finset (Fin dim → ℝ), pts.card = cardBound →
        InGeneralPosition dim pts → HasConvexPolytope dim size pts}

/-- The exact higher-dimensional convex hole number `h^(dim)(size)` as an `ENat`. -/
noncomputable def convexHoleThreshold (dim size : ℕ) : ENat :=
  sInf {bound : ENat |
    ∃ cardBound : ℕ, bound = (cardBound : ENat) ∧
      ∀ pts : Finset (Fin dim → ℝ), pts.card = cardBound →
        InGeneralPosition dim pts → HasConvexHole dim size pts}

def Claim.fiveDimNineGonLowerBound : Prop := ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 5 9
def Claim.fiveDimNineHoleLowerBound : Prop := ((13 : ℕ) : ENat) ≤ convexHoleThreshold 5 9
def Claim.fourDimEightGonLowerBound : Prop := ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 8
def Claim.fourDimEightHoleLowerBound : Prop := ((13 : ℕ) : ENat) ≤ convexHoleThreshold 4 8
def Claim.fourDimNineGonLowerBound : Prop := ((15 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 9
def Claim.fourDimNineHoleLowerBound : Prop := ((15 : ℕ) : ENat) ≤ convexHoleThreshold 4 9
def Claim.spatialSevenHoleLowerBound : Prop := ((14 : ℕ) : ENat) ≤ convexHoleThreshold 3 7
def Claim.spatialSevenGonLowerBound : Prop := ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 7
def Claim.spatialEightGonLowerBound : Prop := ((17 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 8
def Claim.spatialEightHoleLowerBound : Prop := ((17 : ℕ) : ENat) ≤ convexHoleThreshold 3 8
def Claim.spatialNineGonLowerBound : Prop := ((20 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 9
def Claim.spatialNineHoleLowerBound : Prop := ((20 : ℕ) : ENat) ≤ convexHoleThreshold 3 9
def Claim.spatialTenGonLowerBound : Prop := ((21 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 10
def Claim.spatialTenHoleLowerBound : Prop := ((21 : ℕ) : ENat) ≤ convexHoleThreshold 3 10

end TruthMines.Results.HigherDimErdosSzekeres
