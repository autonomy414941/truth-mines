module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.Core.Geometry.RadoBallCovering

/-!
# Statements for Radó's Covering Problem on Congruent Unit Disks

Defines `UnitDiskCoveringRatio`, `radoUnitDiskConstant`, and the 3D follow-up proposition
`RadoUnitBalls3DBeatsFCC` (settled in `TruthMines.Results.RadoBallCovering`), together with
the four settled planar covering and Voronoi homothety claims.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open TruthMines.Core.Geometry.RadoCovering (unionClosedBalls)

namespace TruthMines.Results.RadoDiskCovering

/-- A real number `c` is a valid covering ratio for congruent unit disks in `ℝ²`. -/
def UnitDiskCoveringRatio (c : ℝ) : Prop :=
  ∀ X : Finset (EuclideanSpace ℝ (Fin 2)),
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun x => Metric.closedBall x 1) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1)

/-- Radó's covering constant `f(B²)` for congruent unit disks in `ℝ²`. -/
noncomputable def radoUnitDiskConstant : ℝ :=
  sSup {c : ℝ | UnitDiskCoveringRatio c}

/-- Three-dimensional congruent unit balls beyond the Blichfeldt–FCC lattice bound
(settled in `TruthMines.Results.RadoBallCovering`). -/
def RadoUnitBalls3DBeatsFCC : Prop :=
  ∃ c : ℝ, Real.pi / (24 * Real.sqrt 2) < c ∧
    ∀ X : Finset (EuclideanSpace ℝ (Fin 3)),
      ∃ Y ⊆ X,
        (Y : Set (EuclideanSpace ℝ (Fin 3))).PairwiseDisjoint (fun x => Metric.closedBall x 1) ∧
        ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1)

/-! ## Claims -/

/-- **Dall'Ara–Dumitrescu Open Problem 2 (`arXiv:2604.17509v3`, §7.2)**. -/
def Claim.dallAraDumitrescuOpenProblem2 : Prop :=
  ∃ c : ℝ, Real.pi / (8 * Real.sqrt 3) < c ∧ UnitDiskCoveringRatio c

/-- **Strict Improvement on Radó's Covering Constant `f(B²)`**. -/
def Claim.radoUnitDisksBeats1949 : Prop :=
  Real.pi / (8 * Real.sqrt 3) < radoUnitDiskConstant

/-- **Explicit `571 / 2500` Lower Bound for Congruent Unit Disks (`0.2284`)**. -/
def Claim.radoUnitDisks571Div2500 : Prop :=
  UnitDiskCoveringRatio (571 / 2500)

/-- **General-Dimension Voronoi Shell Homothety**. -/
def Claim.voronoiShellHomothety : Prop :=
  ∀ (d : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ),
    0 ≤ r → r ≤ 1 →
      ENNReal.ofReal (r ^ d) * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls X r)

end TruthMines.Results.RadoDiskCovering
