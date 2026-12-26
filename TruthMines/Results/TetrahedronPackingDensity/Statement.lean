module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup

/-!
# Statements for Regular Tetrahedron Packing Density in `ℝ³`

Declares the Euclidean packing definitions (`E3`, `IsRegularTetrahedron`, `IsTetrahedronPacking`,
`uniformUpperBallPackingDensity`, `uniformUpperCubePackingDensity`, `dihedralTheta`,
`dihedralAlpha`, `localVoidFraction`, `packingDensityUpperBound`, `ballFraction`, `openHalfSpace`,
`IsTetrahedralPair`, `openWedge`, `LocalSlot`, `LocalConfig`, `LocalConfig.uncoveredFraction`)
and the three settled claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TetrahedronPackingDensity

open MeasureTheory Set Filter

/-- Three-dimensional Euclidean space `ℝ³` equipped with the standard `L²` Euclidean metric and
3D Lebesgue measure `volume`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)


/-- A subset `T ⊆ ℝ³` is a regular tetrahedron of edge length `a` if `a > 0` and `T` is the convex
hull of four vertices at mutual Euclidean distance `a`. This intrinsic Euclidean definition includes
all rotated, reflected, and translated congruent regular tetrahedra of edge length `a`. -/
def IsRegularTetrahedron (a : ℝ) (T : Set E3) : Prop :=
  0 < a ∧ ∃ v : Fin 4 → E3,
    (∀ i j : Fin 4, i ≠ j → dist (v i) (v j) = a) ∧
    T = convexHull ℝ (Set.range v)


/-- A packing of congruent regular tetrahedra of edge length `a` in `ℝ³` is an indexed family of
regular tetrahedra of edge length `a` with pairwise disjoint interiors. Touching along faces,
edges, or vertices is permitted. -/
def IsTetrahedronPacking {ι : Type*} (a : ℝ) (T : ι → Set E3) : Prop :=
  (∀ i : ι, IsRegularTetrahedron a (T i)) ∧
  Pairwise (fun i j => Disjoint (interior (T i)) (interior (T j)))


/-- Union of all tetrahedra in an indexed family `T`. -/
def packingUnion {ι : Type*} (T : ι → Set E3) : Set E3 :=
  ⋃ i : ι, T i

/-- Closed axis-aligned cube of side length `L` centered at `c ∈ ℝ³`. -/
def closedCube (c : E3) (L : ℝ) : Set E3 :=
  {x : E3 | ∀ k : Fin 3, |x k - c k| ≤ L / 2}

/-- Volume fraction of the closed Euclidean ball `B̄(c, R)` covered by `packingUnion T`. -/
noncomputable def ballPackingDensity {ι : Type*} (T : ι → Set E3) (c : E3) (R : ℝ) : ℝ :=
  (volume (packingUnion T ∩ Metric.closedBall c R)).toReal /
    (volume (Metric.closedBall c R)).toReal

/-- Volume fraction of the closed cube `closedCube c L` covered by `packingUnion T`. -/
noncomputable def cubePackingDensity {ι : Type*} (T : ι → Set E3) (c : E3) (L : ℝ) : ℝ :=
  (volume (packingUnion T ∩ closedCube c L)).toReal /
    (volume (closedCube c L)).toReal


/-- Translation-uniform upper packing density in Euclidean balls:
`limsup_{R → +∞} sup_{c ∈ ℝ³} ballPackingDensity T c R`. -/
noncomputable def uniformUpperBallPackingDensity {ι : Type*} (T : ι → Set E3) : ℝ :=
  Filter.limsup (fun R => ⨆ c : E3, ballPackingDensity T c R) Filter.atTop


/-- Translation-uniform upper packing density in axis-aligned cubes:
`limsup_{L → +∞} sup_{c ∈ ℝ³} cubePackingDensity T c L`. -/
noncomputable def uniformUpperCubePackingDensity {ι : Type*} (T : ι → Set E3) : ℝ :=
  Filter.limsup (fun L => ⨆ c : E3, cubePackingDensity T c L) Filter.atTop


/-- Regular-tetrahedron dihedral angle `θ = arccos (1 / 3)`. -/
noncomputable def dihedralTheta : ℝ := Real.arccos (1 / 3)

/-- Fraction `α = θ / (2π)` of a ball or sphere occupied by a centered tetrahedral wedge. -/
noncomputable def dihedralAlpha : ℝ := dihedralTheta / (2 * Real.pi)


/-- Certified universal lower bound `T_* = 51 / 20_000_000_000 = 2.55 × 10⁻⁹` on the uncovered
volume fraction in `B₁` of any finite family of disjoint wedges containing a centered wedge. -/
noncomputable def localVoidFraction : ℝ := 51 / 20000000000

/-- Certified upper bound `1 - 3 × 10⁻¹²` on the upper packing density of congruent regular
tetrahedra in `ℝ³` (3× stronger void gap than `1 - 10⁻¹²`). -/
noncomputable def packingDensityUpperBound : ℝ := 1 - 3 / 1000000000000


/-- Normalized volume fraction of `U ∩ B₁` in the open unit ball `B₁ ⊂ ℝ³`. -/
noncomputable def ballFraction (U : Set E3) : ℝ :=
  (volume (U ∩ Metric.ball (0 : E3) 1)).toReal / (4 * Real.pi / 3)


/-- Open half-space `{x ∈ ℝ³ | ⟪x, n⟫ < a}`. -/
def openHalfSpace (n : E3) (a : ℝ) : Set E3 :=
  {x : E3 | @inner ℝ E3 _ x n < a}


/-- Pair of outward unit face normals `(n₁, n₂)` at a regular-tetrahedron edge (`n₁ · n₂ = -1/3`). -/
def IsTetrahedralPair (n₁ n₂ : E3) : Prop :=
  ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ @inner ℝ E3 _ n₁ n₂ = -1 / 3

/-- Open tetrahedral wedge `{x ∈ ℝ³ | ⟪x, n₁⟫ < a₁ ∧ ⟪x, n₂⟫ < a₂}`. -/
def openWedge (n₁ n₂ : E3) (a₁ a₂ : ℝ) : Set E3 :=
  {x : E3 | @inner ℝ E3 _ x n₁ < a₁ ∧ @inner ℝ E3 _ x n₂ < a₂}


/-- A slot in a local configuration around a centered wedge: empty, an open half-space cap,
or an open tetrahedral wedge. -/
inductive LocalSlot : Type
  | empty : LocalSlot
  | cap (m : E3) (hm : ‖m‖ = 1) (a : ℝ) : LocalSlot
  | wedge (n₁ n₂ : E3) (hpair : IsTetrahedralPair n₁ n₂) (a₁ a₂ : ℝ) : LocalSlot

/-- The open subset of `E3` represented by a `LocalSlot`. -/
def LocalSlot.toSet : LocalSlot → Set E3
  | .empty => ∅
  | .cap m _ a => openHalfSpace m a
  | .wedge n₁ n₂ _ a₁ a₂ => openWedge n₁ n₂ a₁ a₂

/-- True iff the slot is `.empty` or `.cap` (allowed in a cap slot). -/
def LocalSlot.IsCapOrEmpty : LocalSlot → Prop
  | .empty => True
  | .cap _ _ _ => True
  | .wedge _ _ _ _ _ => False


/-- A valid local configuration in `Metric.ball 0 1` with `1` central tetrahedral wedge,
`c` cap slots, and `nw` noncentral wedge-or-cap slots. -/
structure LocalConfig (c nw : ℕ) where
  n₀₁ : E3
  n₀₂ : E3
  h₀ : IsTetrahedralPair n₀₁ n₀₂
  caps : Fin c → LocalSlot
  hcaps : ∀ i, (caps i).IsCapOrEmpty
  wedges : Fin nw → LocalSlot
  disj_caps_central : ∀ i,
    Disjoint ((caps i).toSet ∩ Metric.ball (0 : E3) 1)
      (openWedge n₀₁ n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1)
  disj_wedges_central : ∀ j,
    Disjoint ((wedges j).toSet ∩ Metric.ball (0 : E3) 1)
      (openWedge n₀₁ n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1)
  disj_caps : Pairwise fun i₁ i₂ =>
    Disjoint ((caps i₁).toSet ∩ Metric.ball (0 : E3) 1)
      ((caps i₂).toSet ∩ Metric.ball (0 : E3) 1)
  disj_wedges : Pairwise fun j₁ j₂ =>
    Disjoint ((wedges j₁).toSet ∩ Metric.ball (0 : E3) 1)
      ((wedges j₂).toSet ∩ Metric.ball (0 : E3) 1)
  disj_cap_wedge : ∀ i j,
    Disjoint ((caps i).toSet ∩ Metric.ball (0 : E3) 1)
      ((wedges j).toSet ∩ Metric.ball (0 : E3) 1)

/-- The uncovered volume fraction of `Metric.ball 0 1` left by `K : LocalConfig c nw`. -/
noncomputable def LocalConfig.uncoveredFraction {c nw : ℕ} (K : LocalConfig c nw) : ℝ :=
  1 - (dihedralAlpha + (∑ i : Fin c, ballFraction (K.caps i).toSet) +
    (∑ j : Fin nw, ballFraction (K.wedges j).toSet))


/-- **Unconditional `1 - 3 × 10⁻¹²` Uniform Upper Ball Packing Density Bound for Regular
Tetrahedra in `ℝ³`**. -/
def RegularTetrahedronUniformUpperBallPackingDensityBound : Prop :=
  ∀ (ι : Type) (a : ℝ) (T : ι → Set E3),
    0 < a → IsTetrahedronPacking a T →
      uniformUpperBallPackingDensity T ≤ packingDensityUpperBound

def Claim.regularTetrahedronUniformUpperBallPackingDensityBound_proved : Prop :=
  RegularTetrahedronUniformUpperBallPackingDensityBound

/-- **Unconditional `1 - 3 × 10⁻¹²` Uniform Upper Cube Packing Density Bound for Regular
Tetrahedra in `ℝ³`**. -/
def RegularTetrahedronUniformUpperCubePackingDensityBound : Prop :=
  ∀ (ι : Type) (a : ℝ) (T : ι → Set E3),
    0 < a → IsTetrahedronPacking a T →
      uniformUpperCubePackingDensity T ≤ packingDensityUpperBound

def Claim.regularTetrahedronUniformUpperCubePackingDensityBound_proved : Prop :=
  RegularTetrahedronUniformUpperCubePackingDensityBound

/-- **Local Edge-Centered Unit-Ball Uncovered Fraction Lower Bound (`51 / 20000000000`)**. -/
def RegularTetrahedronLocalEdgeBallVoidBound : Prop :=
  ∀ (M : ℕ) (K : LocalConfig 0 M),
    localVoidFraction ≤ K.uncoveredFraction

def Claim.regularTetrahedronLocalEdgeBallVoidBound_proved : Prop :=
  RegularTetrahedronLocalEdgeBallVoidBound

end TruthMines.Results.TetrahedronPackingDensity
