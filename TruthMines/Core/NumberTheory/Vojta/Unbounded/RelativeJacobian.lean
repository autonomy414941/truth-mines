-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Update module paths and namespaces for Lean and Mathlib 4.35.0.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Transfer.LimitingCount
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.RationalJacobianBound
import TruthMines.Core.NumberTheory.Vojta.Unbounded.Transfer.RelativeBound

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded

/-- The relative Jacobian inequality. -/
public theorem relativeJacobianBound : RelativeJacobianBound :=
  relativeJacobianBound_of_rationalJacobian (rationalJacobianBound_of_jointRadical LinearForms.jointRadicalBound)

end TruthMines.Core.NumberTheory.Vojta.Unbounded
