-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ABC.Rational.ListBound
public import TruthMines.Core.NumberTheory.ABC.Seed
import TruthMines.Core.NumberTheory.ABC.Rational.Assembly
import TruthMines.Core.NumberTheory.ABC.Rational.Deduction
import TruthMines.Core.NumberTheory.ABC.Rational.Transfer
import TruthMines.Core.NumberTheory.ABC.Vanishing.Stability
import TruthMines.Core.NumberTheory.ABC.Vanishing.Target
import TruthMines.Core.NumberTheory.ABC.Count.Main
import TruthMines.Core.NumberTheory.ABC.Zero.Main
import TruthMines.Core.NumberTheory.ABC.Rational.ProbesMain
import TruthMines.Core.NumberTheory.ABC.Rational.Residual
import TruthMines.Core.NumberTheory.ABC.Rational.Split

/-!
# Theorem A reduced to the finite obstruction
-/

namespace TruthMines.Core.NumberTheory.ABC.Rational

/-- Finite-list result, from the finite obstruction. -/
public theorem forbidden (h : FiniteObstruction) : Forbidden :=
  assemble (integerObstruction_of_finiteObstruction h)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma

/-- Classical abc, from the finite obstruction. -/
public theorem reduction (h : FiniteObstruction) : Conjecture :=
  of_forbidden (forbidden h)

end TruthMines.Core.NumberTheory.ABC.Rational
