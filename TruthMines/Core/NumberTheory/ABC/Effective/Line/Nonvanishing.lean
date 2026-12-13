-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ABC.Vanishing.Stability
import TruthMines.Core.NumberTheory.ABC.Effective.Line.FrobeniusComparison
import TruthMines.Core.NumberTheory.ABC.Effective.Line.ValuedZeroEstimate
import TruthMines.Core.NumberTheory.ABC.Effective.Line.DerivativeEstimate
import TruthMines.Core.NumberTheory.ABC.Effective.Line.SpanIdentity
import TruthMines.Core.NumberTheory.ABC.Effective.Line.DegreeRestoration
import TruthMines.Core.NumberTheory.ABC.Count.Main
import TruthMines.Core.NumberTheory.ABC.Effective.Line.Specialization

/-!
# Nonvanishing on the line

Frobenius comparison gives a valued zero estimate and hence a large
invariant derivative. The span identity and degree restoration then
yield a nonvanishing polynomial at each admissible ratio.
-/

namespace TruthMines.Core.NumberTheory.ABC.Effective.Line

public theorem nonvanishing : Nonvanishing := by
  refine Specialize.reduction ABC.Count.auxBound ?_ restore
  intro s T _
  exact (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
    (fun _ h => Span.identity h)

end TruthMines.Core.NumberTheory.ABC.Effective.Line
