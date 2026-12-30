module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import TruthMines.Core.Geometry.RadoBallCovering
public import TruthMines.Results.RadoBallCovering.Statement

/-!
# Statements for General-Dimension Shrunken-Lattice Covering Bounds

Defines `unitBallVol` and states the five settled claims: resolution of `RadoUnitBalls4DBeatsD4`,
universal non-sharpness of Blichfeldt's 1949 lattice bound (`∀ d ≥ 2, ∀ L ⊂ ℝ^d`), and explicit
shrunken-lattice records in `ℝ⁴` (`413 / 10000`) and `ℝ⁸` (`126 / 100000`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open TruthMines.Core.Geometry.RadoCovering (intVec UnitBallCoveringRatio radoUnitBallConstant)

namespace TruthMines.Results.RadoLatticeCovering

/-- The real-valued `m`-dimensional Lebesgue volume of the closed unit ball `B^m ⊂ ℝ^m`. -/
noncomputable def unitBallVol (m : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal

/-! ## Claims -/

/-- **Resolution of `TruthMines.Results.RadoBallCovering.RadoUnitBalls4DBeatsD4`**. -/
def Claim.radoUnitBalls4DBeatsD4 : Prop :=
  TruthMines.Results.RadoBallCovering.RadoUnitBalls4DBeatsD4

/-- **Universal Non-Sharpness of Blichfeldt's 1949 Lattice Bound (`∀ d ≥ 2, ∀ L ⊂ ℝ^d`)**. -/
def Claim.radoUnitBallsUniversalBeatsBlichfeldt : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (l₁ : ℝ),
      0 < l₁ →
      (∀ z : Fin d → ℤ, z ≠ 0 → l₁ ≤ ‖L (intVec z)‖) →
      unitBallVol d /
          (|LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
            (4 / l₁) ^ d) < radoUnitBallConstant d

/-- **Explicit `413 / 10000` Lower Bound for Congruent Unit Balls in `ℝ⁴` (`0.0413`)**. -/
def Claim.radoUnitBalls4D413Div10000 : Prop :=
  UnitBallCoveringRatio 4 (413 / 10000)

/-- **Eight-Dimensional Congruent Unit Balls Beyond the Blichfeldt–`E₈` Lattice Bound**. -/
def Claim.radoUnitBalls8DBeatsE8 : Prop :=
  ∃ c : ℝ, Real.pi ^ 4 / 98304 < c ∧ UnitBallCoveringRatio 8 c

/-- **Explicit `126 / 100000` Lower Bound for Congruent Unit Balls in `ℝ⁸` (`0.00126`)**. -/
def Claim.radoUnitBalls8D126Div100000 : Prop :=
  UnitBallCoveringRatio 8 (126 / 100000)

end TruthMines.Results.RadoLatticeCovering
