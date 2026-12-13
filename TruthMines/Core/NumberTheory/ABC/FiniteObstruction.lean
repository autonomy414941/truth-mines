-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ABC.Seed
import TruthMines.Core.NumberTheory.ABC.Assembly.Reduction
import TruthMines.Core.NumberTheory.ABC.Cost.Main

/-!
# The finite obstruction theorem

Combining assembly (§§5–8) with the tensor price argument (§§9–12).
-/

namespace TruthMines.Core.NumberTheory.ABC

/-- Finite obstruction (§2; for the precise version see `ABC.Obstruction`). -/
public theorem finite_obstruction : FiniteObstruction :=
  Assembly.reduction Cost.no_transport

end TruthMines.Core.NumberTheory.ABC
