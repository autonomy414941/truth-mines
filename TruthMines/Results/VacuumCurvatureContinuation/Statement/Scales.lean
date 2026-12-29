module

public import TruthMines.Results.VacuumCumulativeContinuation.Statement.Window
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # A Dini integral of local square means on rescaled spatial slices -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

/-- A cutoff equal to one on the radius s ball, vanishing outside twice the radius. -/
def cutoff (s : ℝ) (z x : Space) := max 0 (min 1 (2 - ‖x-z‖ / s))

/-- Local square mean at radius s, on the unit spatial slice. The fixed
volume factor of the unit ball is omitted. The value at s=0 is immaterial. -/
def rms (f : Space → ℝ) (s : ℝ) (z : Space) :=
  Real.sqrt (∫ x in Metric.closedBall (0:Space) 1, (cutoff s z x * f x)^2) /
    Real.sqrt (s^3)

/-- Maximize in the center before integrating the spatial scale. -/
def peakRms (f : Space → ℝ) (s : ℝ) :=
  sSup (rms f s '' Metric.closedBall (0:Space) 1)

/-- Integral of the local root-mean-square concentration over radii. -/
def scales (f : Space → ℝ) : ℝ := ∫ s in (0:ℝ)..2, peakRms f s

end TruthMines.Results.VacuumCurvatureContinuation
