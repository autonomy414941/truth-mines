module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Statements for Moser's Worm Problem

Defines the Euclidean plane `Plane`, unit-length curves `Worms`, direct rigid-motion covers
`DirectCovers` (`SE(2)`), full isometry covers `CongruentCovers` (`E(2)`), the infimal area
constants `convexDirectCoverConstant`, `directCoverConstant`, and `convexCongruentCoverConstant`,
half-plane convex polygons `halfplanePolygon`, and Keller's asymmetric quadrilateral `kellerQuad`,
together with the settled upper-bound and chirality-obstruction claims.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory

namespace TruthMines.Results.MoserWormProblem

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `Plane` from Cartesian coordinates. -/
def pt (x y : ℝ) : Plane := !₂[x, y]

/-- Unit curves of length at most 1, formalized as ranges of 1-Lipschitz maps `[0, 1] → ℝ²`. -/
def Worms : Set (Set Plane) :=
  {s | ∃ f : Set.Icc (0 : ℝ) 1 → Plane, LipschitzWith 1 f ∧ Set.range f = s}

/-- Sets covering every unit curve under direct rigid motions `SE(2)` (`det = 1`, no reflections). -/
def DirectCovers : Set (Set Plane) :=
  {X | MeasurableSet X ∧ ∀ w ∈ Worms, ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
    e.toLinearEquiv.det = 1 ∧ w ⊆ (fun x => e x + v) '' X}

/-- Sets covering every unit curve under general isometries `E(2)` (rotations, translations, reflections). -/
def CongruentCovers : Set (Set Plane) :=
  {X | MeasurableSet X ∧ ∀ w ∈ Worms, ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
    w ⊆ (fun x => e x + v) '' X}

/-- Infimal area of a convex direct rigid-motion (`SE(2)`) universal worm cover (Tao's constant `C13a`). -/
noncomputable def convexDirectCoverConstant : ENNReal :=
  sInf {v | ∃ X ∈ DirectCovers, Convex ℝ X ∧ volume X = v}

/-- Infimal area of a (not necessarily convex) direct rigid-motion (`SE(2)`) universal worm cover. -/
noncomputable def directCoverConstant : ENNReal :=
  sInf {v | ∃ X ∈ DirectCovers, volume X = v}

/-- Infimal area of a convex full-isometry (`E(2)`) universal worm cover. -/
noncomputable def convexCongruentCoverConstant : ENNReal :=
  sInf {v | ∃ X ∈ CongruentCovers, Convex ℝ X ∧ volume X = v}

/-- Convex polygon defined as a finite intersection of closed half-planes `{x | ⟪n_i, x⟫ ≤ h_i}`. -/
def halfplanePolygon {k : ℕ} (normals : Fin k → Plane) (offsets : Fin k → ℝ) : Set Plane :=
  {x | ∀ i : Fin k, inner ℝ (normals i) x ≤ offsets i}

/-- Rational Weierstrass unit vector `n(t) = ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))`. -/
def unitVec (t : ℝ) : Plane :=
  pt ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2))

/-- Side normal parameters of Keller's quadrilateral (`arXiv:2609.21968`). -/
def kellerSigmas : Fin 4 → ℚ
  | 0 => -631 / 58
  | 1 => -1
  | 2 => 7 / 16
  | 3 => 37 / 56

/-- Outward unit normals of Keller's quadrilateral. -/
def kellerNormals (i : Fin 4) : Plane := unitVec (kellerSigmas i : ℝ)

/-- Half-plane offsets of Keller's quadrilateral. -/
def kellerOffsets : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 130783 / 250000
  | 3 => 446199 / 1000000

/-- Keller's asymmetric quadrilateral (`arXiv:2609.21968`). -/
def kellerQuad : Set Plane := halfplanePolygon kellerNormals kellerOffsets

/-- **Mirror-Symmetric Kite `SE(2)` Convex Worm-Cover Upper Bound (`≈ 0.257805343519`)**:
The infimal area `convexDirectCoverConstant` of a convex planar region covering every unit-length
curve under direct rigid motions `SE(2)` is at most
`6586486847528767067 / 25548294529600000000`. -/
def Claim.moserWormSymmetricKiteDirectCoverBound : Prop :=
  convexDirectCoverConstant ≤ ENNReal.ofReal (6586486847528767067 / 25548294529600000000)

/-- **Strict Improvement over Deng's 2026 `SE(2)` Convex Worm-Cover Bound**:
`convexDirectCoverConstant` is strictly smaller than Deng's bound
`11511821678274125 / 44639604443512928 ≈ 0.257883595112` (`arXiv:2609.04591`). -/
def Claim.moserWormDirectCoverBeatsDengBound : Prop :=
  convexDirectCoverConstant < ENNReal.ofReal (11511821678274125 / 44639604443512928)

/-- **Strict Improvement over the `0.26007` General `SE(2)` Worm-Cover Bound**:
The infimal area `directCoverConstant` of a (not necessarily convex) measurable `SE(2)` universal
worm cover is strictly smaller than `26007 / 100000 = 0.26007`. -/
def Claim.moserWormGeneralDirectCoverBeatsNonconvexRecord : Prop :=
  directCoverConstant < ENNReal.ofReal (26007 / 100000)

/-- **Chirality Obstruction for Keller's `E(2)` Quadrilateral under `SE(2)`**:
Keller's chiral convex quadrilateral `kellerQuad` (`arXiv:2609.21968`) does not cover all
unit-length planar curves under direct rigid motions `SE(2)` without reflections. -/
def Claim.moserWormKellerQuadNotDirectCover : Prop :=
  ¬ (kellerQuad ∈ DirectCovers)

/-- **Full Reflection-Transfer Failure Witness for Keller's Quadrilateral**:
`kellerQuad` is convex and measurable, is not in `DirectCovers`, and there exists a unit worm
covered by `kellerQuad` under `E(2)` (with reflection) but not under any direct rigid motion
`SE(2)`. -/
def Claim.reflectionTransferFailsForKellerQuad : Prop :=
  Convex ℝ kellerQuad ∧
  MeasurableSet kellerQuad ∧
  kellerQuad ∉ DirectCovers ∧
  ∃ w ∈ Worms,
    (∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane), w ⊆ (fun x => e x + v) '' kellerQuad) ∧
    (¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      e.toLinearEquiv.det = 1 ∧ w ⊆ (fun x => e x + v) '' kellerQuad)

end TruthMines.Results.MoserWormProblem
