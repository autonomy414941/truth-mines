/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

abbrev Grad4 := Vec4 →L[ℝ] ℝ

abbrev Hess4 := Vec4 →L[ℝ] Grad4

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
