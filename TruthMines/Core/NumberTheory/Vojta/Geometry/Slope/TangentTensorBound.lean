-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Update module paths and namespaces for Lean and Mathlib 4.35.0.
module

public import TruthMines.Core.NumberTheory.Vojta.Geometry.InvariantTheory.TensorInvariants
public import TruthMines.Core.NumberTheory.Vojta.Geometry.Slope.JacobianControl
import TruthMines.Core.NumberTheory.Vojta.Geometry.Slope.TensorReduction
import TruthMines.Core.NumberTheory.Vojta.Geometry.Slope.TensorSlopeBound
import TruthMines.Core.NumberTheory.Vojta.Geometry.Slope.TangentSlopeBound

/-!
Tensor bound from invariant theory and dlog isometry.
-/

namespace TruthMines.Core.NumberTheory.Vojta.Geometry

public theorem tensorBound (git : InvariantTheory.TensorPrinciple) (iso : DlogIsometry) : TensorBound :=
  tensorReduction (slopeInequality git) (tangentBound_of_transfer iso)

end TruthMines.Core.NumberTheory.Vojta.Geometry
