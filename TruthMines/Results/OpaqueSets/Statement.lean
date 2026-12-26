module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Statements for Planar Opaque Set Lower Bounds

Defines the Euclidean plane `E2`, point constructor `mkE2`, directional orthogonal projection
`proj`, planar opacity `IsOpaque`, countable rectifiable-curve barriers `RectifiableBarrier` and
their arc length `RectifiableBarrier.length`, and the three canonical planar convex bodies
`unitSquare`, `unitDisk`, and `unitEquilateralTriangle`, together with the four settled headline
lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.OpaqueSets

open scoped ENNReal

/-- The Euclidean plane `ℝ²` equipped with its standard Euclidean `ℓ²` metric. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in `E2`. -/
noncomputable def mkE2 (x y : ℝ) : E2 :=
  WithLp.toLp 2 ![x, y]

/-- Orthogonal projection of `p` onto the unit direction `(cos α, sin α)`. -/
noncomputable def proj (α : ℝ) (p : E2) : ℝ :=
  p 0 * Real.cos α + p 1 * Real.sin α

/-- `B` is an opaque set (barrier) for `K` if every line meeting `K` also meets `B`,
equivalently `proj α '' K ⊆ proj α '' B` for all angles `α`. -/
def IsOpaque (K B : Set E2) : Prop :=
  ∀ α t : ℝ, (∃ p ∈ K, proj α p = t) → ∃ q ∈ B, proj α q = t

/-- A rectifiable barrier for `K` is a countable family of continuous curves on `[0, 1]` whose
union is opaque for `K`. This matches Kawamura–Moriyama–Otachi–Pach (2019), Izumi (2016), and
Kiderlen–Pausinger (2026). -/
structure RectifiableBarrier (K : Set E2) where
  curve : ℕ → ℝ → E2
  continuous_curve : ∀ n, ContinuousOn (curve n) (Set.Icc 0 1)
  opaque_union : IsOpaque K (⋃ n, curve n '' Set.Icc 0 1)

/-- Total Euclidean arc length of a rectifiable barrier, defined via `eVariationOn`. -/
noncomputable def RectifiableBarrier.length {K : Set E2} (B : RectifiableBarrier K) : ℝ≥0∞ :=
  ∑' n, eVariationOn (B.curve n) (Set.Icc 0 1)

/-- Centered unit square `[-1/2, 1/2]²` (side length 1, perimeter 4, Jones bound 2). -/
def unitSquare : Set E2 :=
  {p | |p 0| ≤ 1 / 2 ∧ |p 1| ≤ 1 / 2}

/-- Closed unit disk `{p | ‖p‖ ≤ 1}` (radius 1, perimeter `2π`, Jones bound `π`). -/
def unitDisk : Set E2 :=
  Metric.closedBall (0 : E2) 1

/-- Unit equilateral triangle with vertices `(0, 0)`, `(1, 0)`, `(1/2, √3 / 2)`
(side length 1, perimeter 3, Jones bound `3/2`). -/
noncomputable def unitEquilateralTriangle : Set E2 :=
  convexHull ℝ ({mkE2 0 0, mkE2 1 0, mkE2 (1 / 2) (Real.sqrt 3 / 2)} : Set E2)

/-- **Unrestricted Unit Square Opaque Set Lower Bound (`2 + 1472 / 10 ^ 6`)**:
Every rectifiable barrier `B` for `unitSquare` has parametrized total Euclidean length at least
`2.001472`. -/
def Claim.unitSquareOpaqueLowerBound : Prop :=
  ∀ B : RectifiableBarrier unitSquare, ENNReal.ofReal (2 + 1472 / 10 ^ 6) ≤ B.length

/-- **Interior Unit Square Opaque Set Lower Bound (`2 + 331 / 10 ^ 5`)**:
Every rectifiable barrier `B` contained inside `unitSquare` has parametrized total Euclidean
length at least `2.00331`. -/
def Claim.unitSquareInteriorOpaqueLowerBound : Prop :=
  ∀ B : RectifiableBarrier unitSquare,
    (⋃ n, B.curve n '' Set.Icc 0 1) ⊆ unitSquare →
    ENNReal.ofReal (2 + 331 / 10 ^ 5) ≤ B.length

/-- **Unrestricted Unit Disk (Beam Detection Constant) Lower Bound (`π + 894 / 10 ^ 7`)**:
Every rectifiable barrier `B` for `unitDisk` has parametrized total Euclidean length at least
`π + 8.94 × 10⁻⁵`. -/
def Claim.unitDiskOpaqueLowerBound : Prop :=
  ∀ B : RectifiableBarrier unitDisk, ENNReal.ofReal (Real.pi + 894 / 10 ^ 7) ≤ B.length

/-- **Unrestricted Unit Equilateral Triangle Opaque Set Lower Bound (`3 / 2 + 166 / 10 ^ 6`)**:
Every rectifiable barrier `B` for `unitEquilateralTriangle` has parametrized total Euclidean
length at least `1.500166`. -/
def Claim.equilateralTriangleOpaqueLowerBound : Prop :=
  ∀ B : RectifiableBarrier unitEquilateralTriangle,
    ENNReal.ofReal (3 / 2 + 166 / 10 ^ 6) ≤ B.length

end TruthMines.Results.OpaqueSets
