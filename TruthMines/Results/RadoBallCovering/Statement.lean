module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TruthMines.Core.Geometry.RadoBallCovering
public import TruthMines.Results.RadoDiskCovering.Statement

/-!
# Statements for Radó's Covering Problem on 3D and Higher-Dimensional Euclidean Balls

Defines arbitrary-radius covering ratios `BallCoveringRatio`, the many-neighbor dilation
predicate `NeighborDilation`, and the 4D follow-up proposition `RadoUnitBalls4DBeatsD4`
(settled in `TruthMines.Results.RadoLatticeCovering`), together with the settled 3D FCC-beating,
reflected-pair exponential, and neighbor-dilation obstruction claims.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open TruthMines.Core.Geometry.RadoCovering (unionClosedBalls UnitBallCoveringRatio radoUnitBallConstant)

namespace TruthMines.Results.RadoBallCovering

/-- A valid covering ratio for finite indexed families of closed balls with arbitrary nonnegative
radii. Centers may repeat. -/
def BallCoveringRatio (d : ℕ) (c : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ (x : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ), (∀ i, 0 ≤ r i) →
    ∀ S : Finset ι, ∃ Y ⊆ S,
      (Y : Set ι).PairwiseDisjoint (fun i => Metric.closedBall (x i) (r i)) ∧
      ENNReal.ofReal c * volume (⋃ i ∈ S, Metric.closedBall (x i) (r i)) ≤
        volume (⋃ i ∈ Y, Metric.closedBall (x i) (r i))

/-- A candidate dilation in the definition of the many-neighbor constant.
The neighbors have disjoint interiors and each meets the central closed ball. -/
def NeighborDilation (d m : ℕ) (ρ : ℝ) : Prop :=
  ∀ (z : EuclideanSpace ℝ (Fin d)) (X : Finset (EuclideanSpace ℝ (Fin d))), X.card = m →
    (∀ x ∈ X, ¬Disjoint (Metric.closedBall z 1) (Metric.closedBall x 1)) →
    (X : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => Metric.ball x 1) →
    Metric.closedBall z 1 ⊆ unionClosedBalls X ρ

/-- Four-dimensional congruent unit balls beyond the Blichfeldt–`D₄` lattice bound
(settled in `TruthMines.Results.RadoLatticeCovering`). -/
def RadoUnitBalls4DBeatsD4 : Prop :=
  ∃ c : ℝ, Real.pi ^ 2 / 256 < c ∧ UnitBallCoveringRatio 4 c

/-! ## Claims -/

/-- **Resolution of `TruthMines.Results.RadoDiskCovering.RadoUnitBalls3DBeatsFCC`**. -/
def Claim.radoUnitBalls3DBeatsFCC : Prop :=
  TruthMines.Results.RadoDiskCovering.RadoUnitBalls3DBeatsFCC

/-- **Exact Symbolic 3D Improvement over Blichfeldt–FCC**. -/
def Claim.radoUnitBalls3DSymbolicBound : Prop :=
  UnitBallCoveringRatio 3 (65267 * Real.pi / (1500625 * √2))

/-- **Explicit `9661 / 100000` Lower Bound for Congruent Unit Balls in `ℝ³` (`0.09661`)**. -/
def Claim.radoUnitBalls3D9661Div100000 : Prop :=
  UnitBallCoveringRatio 3 (9661 / 100000)

/-- Radó's problem for balls of arbitrary radii in every positive dimension. -/
def Claim.ballCoveringRatio_reflected : Prop :=
  ∀ (d : ℕ) [NeZero d], BallCoveringRatio d (1 / (2 * Real.sqrt (27 / 4) ^ d))

/-- Specialization of the reflected-pair bound to the unit-ball constant. -/
def Claim.reflected_le_radoUnitBallConstant : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 / (2 * Real.sqrt (27 / 4) ^ d) ≤ radoUnitBallConstant d

/-- Every exponential base strictly greater than `√(27/4)` works in sufficiently high dimension,
including for noncongruent balls. -/
def Claim.eventually_ballCoveringRatio : Prop :=
  ∀ {b : ℝ}, Real.sqrt (27 / 4) < b → ∀ᶠ d : ℕ in atTop, BallCoveringRatio d (1 / b ^ d)

/-- Comparison with the two-neighbor bound in Theorem 1.1 of Dall'Ara and Dumitrescu. -/
def Claim.two_neighbor_bound_lt_reflected : Prop :=
  ∀ {d : ℕ}, 5 ≤ d →
    1 / (2 ^ d + Real.sqrt (5 + 2 * Real.sqrt 3) ^ d) <
      1 / (2 * Real.sqrt (27 / 4) ^ d)

/-- Uniform `√7` obstruction for covering by dilates of exponentially many neighbors. -/
def Claim.eventually_neighborDilation_ge_sqrt_seven : Prop :=
  ∀ {b : ℝ}, 1 ≤ b → b * Real.sqrt (27 / 4) < 1 + Real.sqrt 3 →
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {ρ : ℝ}, (m : ℝ) ≤ b ^ n →
      NeighborDilation (n + 1) m ρ → Real.sqrt 7 ≤ ρ

/-- Strict gap between the required dilation for `(26/25)^n` neighbors and the reflected-pair base. -/
def Claim.eventually_neighborDilation_gt_reflected : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {ρ : ℝ}, (m : ℝ) ≤ (26 / 25 : ℝ) ^ n →
    NeighborDilation (n + 1) m ρ → Real.sqrt (27 / 4) < ρ

end TruthMines.Results.RadoBallCovering
