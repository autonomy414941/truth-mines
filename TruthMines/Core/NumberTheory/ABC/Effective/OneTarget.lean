-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ABC.Effective.Criterion
import TruthMines.Core.NumberTheory.ABC.Effective.Assembly
import TruthMines.Core.NumberTheory.ABC.Effective.Fold.SimultaneousTransport
import TruthMines.Core.NumberTheory.ABC.Effective.Price.RepeatedTarget

namespace TruthMines.Core.NumberTheory.ABC.Effective

/-- Simultaneous transport and the price obstruction rule out a single saving target. -/
public theorem one_target : Criterion :=
  Assembly.criterion_of_transport Fold.simultaneous_transport Price.obstruction

end TruthMines.Core.NumberTheory.ABC.Effective
