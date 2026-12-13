-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central.GridEnvelope
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central.Construction
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central

public theorem shiftBound : ShiftBound :=
  of_hermite AlgebraicTransport.Hermite.interpolationBound

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central
