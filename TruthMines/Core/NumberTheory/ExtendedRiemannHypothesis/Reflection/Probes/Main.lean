-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.API
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Cost
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonMain

/-! # Radial probe rules -/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Probes

/-- Radial probes for finite tensors, given the upstream finite-read and
mask laws. See `Reflection.Probes.API` for the statement. -/
public theorem rulebook [FiniteRead] [Mask.Law] : Rulebook := by
  intro q hq J E hE hne T
  obtain ⟨D, hD⟩ := exists_tariff J T
  exact D.extend hD

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Probes
