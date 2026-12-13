-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Template
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Assemble

/-!
# The clock correction formula

Combine the algebraic construction of the correction template with its efficient realization.
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- Existence of the correction formula (one job at the formal level). -/
public theorem formulaThm : FormulaThm :=
  Formula.of_template (@Window.hasTemplate)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock
