module

public import TruthMines.Results.VacuumApparentHorizonPenrose.Statement.Defs

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Results.VacuumTrappedSurfaces.Defs

/-!
# Two-ended asymptotically flat vacuum data, future outer boundaries and ADM mass

The coordinate formulas are on the punctured space `ℝ³ ∖ {0}`. We select the
end at infinity, using a Kelvin chart for the second end. The global surfaces
here separate the two ends. `SelectedEnd` also treats domains with only local
defining functions and without any condition at the other end.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure Matrix Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces




/-! ### 1. Intrinsic Riemannian curve length, path distance, and metric completeness on `ℝ³ \ {0}` -/






/-! ### 2. Asymptotic flatness, ADM energy-momentum flux integrals, and ADM mass -/







/-! ### 3. General `C²` bounding closed `2`-surfaces, null expansions, `T_Σ⁺`, and Riemannian area -/













end TruthMines.VacuumApparentHorizonPenrose
