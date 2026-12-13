-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Retain only the uniform linear forms bound.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Degree
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.UniformBoundOfObstruction
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.WittPolynomial
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.SavingsBound
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Nonexistence

/-!
# Linear forms bound

The Witt-polynomial estimate controls the degree of one exceptional equation.
Probe savings and the finite obstruction then give a linear-forms bound
with one constant for every number field.
-/

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms

public theorem uniformFormsBound : UniformFormsBound JetCount.exceptionalDegree :=
  uniformFormsBound_of_listObstruction JetCount.wittPolynomialBound
    ProbePlan.savingsBound FiniteObstruction.listObstruction

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms
