-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Compose
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Binary

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Fan

/-- Integer splitting theorem. -/
public theorem splitting : SplittingThm := by
  intro K _ _
  obtain ⟨C, h⟩ := binary K
  exact ⟨max 10000 C, fun Q hQ =>
    splitting_of_binary (max_le_iff.mp hQ).1 (h Q (max_le_iff.mp hQ).2)⟩

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Fan
