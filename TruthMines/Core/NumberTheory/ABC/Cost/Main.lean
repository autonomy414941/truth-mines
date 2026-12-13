-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ABC.Cost.FinalAssembly
import TruthMines.Core.NumberTheory.ABC.HeightPrice.Close
import TruthMines.Core.NumberTheory.ABC.Cost.UpperRecovery
import TruthMines.Core.NumberTheory.ABC.Cost.StackBoundApply
import TruthMines.Core.NumberTheory.ABC.Cost.MarkedResult
import TruthMines.Core.NumberTheory.ABC.Cost.TailResult
import TruthMines.Core.NumberTheory.ABC.Cost.RestoreResult
import TruthMines.Core.NumberTheory.ABC.Cost.FocusResult

/-!
# Price obstruction (ABC §§9–12)

Statement: `ABC.Cost.Data`.
Assembly by component interfaces: `ABC.Cost.FinalAssembly`.
Here we discharge those interfaces.
-/

namespace TruthMines.Core.NumberTheory.ABC.Cost

/-- Price with menu and recovery. -/
public theorem prices (K : Type) [Field K] [NumberField K] :
    ∃ H : ExtendedRiemannHypothesis.ColdPrice K, HeightPrice.Menu H ∧ Recovery H := by
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  exact ⟨H, menu, recovery_of_productFormulaAt H pf⟩

/-- Price jump at a single winning label
(Lemma `lem:price-jump` for effective abc in stack form). -/
public theorem price_jump : PriceJump :=
  price_jump_of boundSpec markedBound (testSpec tailSpec) activation

/-- Transport and saving are incompatible (`assembly:impossible`). -/
public theorem no_transport : NoTransport :=
  noTransport_of prices boundSpec price_jump

end TruthMines.Core.NumberTheory.ABC.Cost
