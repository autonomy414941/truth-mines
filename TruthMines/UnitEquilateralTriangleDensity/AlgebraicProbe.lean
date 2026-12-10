import TruthMines.UnitEquilateralTriangleDensity.Defs
import Mathlib.Analysis.Real.Sqrt

/-!
# Algebraic Coordinate Ring `ℤ[ω, η]` and the 23-Point Coupled Moser-Spindle Probe

Represents points `a + b ω + c η + e ω η` (`ω = (1 + i √3) / 2`, `η = (5 + i √11) / 6`) by
exact integer quadruples `⟨a, b, c, e⟩` and embeds them into `Plane = ℝ²`, proving the exact
algebraic squared-distance formula `144 * dist² = A + B √33` and certifying all `24` unit
equilateral triangles of the 23-point coupled Moser-spindle configuration used in the
`1726 / 3125 = 0.55232` upper-bound certificate.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

/-- Integer coordinates `⟨a, b, c, e⟩` representing `a + b ω + c η + e ω η ∈ ℤ[ω, η]`. -/
structure ZOmegaEta where
  a : Int
  b : Int
  c : Int
  e : Int
deriving DecidableEq, Repr

/-- Exact quadratic integer `u + v √33 ∈ ℤ[√33]` representing `144 * ‖p - q‖²`. -/
structure ZSqrt33 where
  u : Int
  v : Int
deriving DecidableEq, Repr

/-- Exact `144 * ‖p - q‖²` in `ℤ[√33]` for `p, q ∈ ℤ[ω, η]`. -/
def sqDist144 (p q : ZOmegaEta) : ZSqrt33 :=
  let da := p.a - q.a
  let db := p.b - q.b
  let dc := p.c - q.c
  let de := p.e - q.e
  let u0 := 12 * da + 6 * db + 10 * dc + 5 * de
  let v0 := 6 * db + 5 * de
  let w0 := 2 * dc + de
  ⟨u0 * u0 + 33 * de * de + 3 * v0 * v0 + 11 * w0 * w0, 2 * (v0 * w0 - u0 * de)⟩

/-- Real planar embedding of `⟨a, b, c, e⟩ ∈ ℤ[ω, η]` into `Plane = ℝ²`. -/
noncomputable def ZOmegaEta.toPlane (p : ZOmegaEta) : Plane :=
  mkPlane
    (((12 * (p.a : ℝ) + 6 * (p.b : ℝ) + 10 * (p.c : ℝ) + 5 * (p.e : ℝ)) -
        (p.e : ℝ) * Real.sqrt 33) / 12)
    (((6 * (p.b : ℝ) + 5 * (p.e : ℝ)) * Real.sqrt 3 +
        (2 * (p.c : ℝ) + (p.e : ℝ)) * Real.sqrt 11) / 12)

/-- Exact bridge between algebraic `sqDist144` in `ℤ[√33]` and Euclidean distance in `ℝ²`. -/
theorem dist_sq_toPlane_mul_144 (p q : ZOmegaEta) :
    144 * dist p.toPlane q.toPlane ^ 2 =
      ((sqDist144 p q).u : ℝ) + ((sqDist144 p q).v : ℝ) * Real.sqrt 33 := by
  have hsq : dist p.toPlane q.toPlane ^ 2 =
      (p.toPlane 0 - q.toPlane 0) ^ 2 + (p.toPlane 1 - q.toPlane 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    have h0 : dist (p.toPlane 0) (q.toPlane 0) ^ 2 = (p.toPlane 0 - q.toPlane 0) ^ 2 := by
      rw [Real.dist_eq, sq_abs]
    have h1 : dist (p.toPlane 1) (q.toPlane 1) ^ 2 = (p.toPlane 1 - q.toPlane 1) ^ 2 := by
      rw [Real.dist_eq, sq_abs]
    linarith
  rw [hsq]
  unfold ZOmegaEta.toPlane sqDist144
  simp only [mkPlane_zero, mkPlane_one]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hmul : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  push_cast
  rw [← hmul]
  ring_nf
  rw [h3, h11]
  ring

theorem dist_toPlane_eq_one_of_sqDist144 {p q : ZOmegaEta}
    (h : sqDist144 p q = ⟨144, 0⟩) : dist p.toPlane q.toPlane = 1 := by
  have h144 := dist_sq_toPlane_mul_144 p q
  rw [h] at h144
  simp only [Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at h144
  have hsq : dist p.toPlane q.toPlane ^ 2 = 1 := by linarith
  have hnn : 0 ≤ dist p.toPlane q.toPlane := dist_nonneg
  nlinarith

/-- The 23-point coupled Moser-spindle configuration in `ℤ[ω, η]` (ordered with the 6-triangle
9-vertex core at indices `0..8` for balanced depth-14 prefix slicing). -/
def coupledSpindlePoints : Array ZOmegaEta := #[
  ⟨0, 3, 4, 0⟩,
  ⟨0, 4, 4, 0⟩,
  ⟨2, 2, 2, 1⟩,
  ⟨1, 3, 2, 1⟩,
  ⟨2, 3, 2, 1⟩,
  ⟨1, 4, 3, -1⟩,
  ⟨-1, 4, 4, 0⟩,
  ⟨0, 5, 3, -1⟩,
  ⟨1, 5, 3, -1⟩,
  ⟨3, 3, 1, 0⟩,
  ⟨2, 4, 1, 0⟩,
  ⟨3, 3, 2, 1⟩,
  ⟨1, 4, 2, 1⟩,
  ⟨4, 1, 0, 2⟩,
  ⟨1, 1, 3, 2⟩,
  ⟨3, 0, 1, 3⟩,
  ⟨3, 1, 1, 3⟩,
  ⟨2, 2, 1, 3⟩,
  ⟨2, 1, 1, 3⟩,
  ⟨2, 4, 2, 1⟩,
  ⟨0, 2, 3, 2⟩,
  ⟨1, 2, 3, 2⟩,
  ⟨3, 2, 0, 2⟩
]

/-- The 24 unit equilateral triangles `(i, j, k)` (`i < j < k`) inside `coupledSpindlePoints`. -/
def coupledSpindleTriangles : List (Nat × Nat × Nat) := [
  (0, 1, 6),
  (0, 2, 5),
  (0, 2, 14),
  (1, 4, 8),
  (1, 4, 21),
  (2, 3, 4),
  (2, 5, 9),
  (2, 9, 13),
  (2, 13, 15),
  (2, 14, 15),
  (3, 4, 12),
  (3, 6, 7),
  (3, 6, 20),
  (3, 7, 10),
  (3, 10, 22),
  (3, 18, 20),
  (3, 18, 22),
  (4, 11, 19),
  (4, 12, 19),
  (4, 16, 21),
  (5, 7, 8),
  (14, 20, 21),
  (15, 16, 18),
  (16, 17, 18)
]

/-- Boolean check that all 23 points are pairwise distinct (`sqDist144 ≠ ⟨0, 0⟩`) and every
listed triple `(i, j, k)` in `coupledSpindleTriangles` has all three `sqDist144 = ⟨144, 0⟩`. -/
def verifyProbeGeometry : Bool :=
  let pts := coupledSpindlePoints
  let distinctOk := (List.range pts.size).all fun i =>
    (List.range i).all fun j =>
      sqDist144 (pts.getD i ⟨0, 0, 0, 0⟩) (pts.getD j ⟨0, 0, 0, 0⟩) != ⟨0, 0⟩
  let trisOk := coupledSpindleTriangles.all fun (i, j, k) =>
    i < j && j < k && k < pts.size &&
    sqDist144 (pts.getD i ⟨0, 0, 0, 0⟩) (pts.getD j ⟨0, 0, 0, 0⟩) == ⟨144, 0⟩ &&
    sqDist144 (pts.getD j ⟨0, 0, 0, 0⟩) (pts.getD k ⟨0, 0, 0, 0⟩) == ⟨144, 0⟩ &&
    sqDist144 (pts.getD i ⟨0, 0, 0, 0⟩) (pts.getD k ⟨0, 0, 0, 0⟩) == ⟨144, 0⟩
  distinctOk && trisOk

theorem verifyProbeGeometry_eq_true : verifyProbeGeometry = true := rfl

end TruthMines.UnitEquilateralTriangleDensity
