-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to follow the consolidated product formula interface.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight

/-!
# Height input (unconditional)

Apply the height obstruction to obtain a cold price satisfying the height inequality.
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open TruthMines.Core.NumberTheory.Transcendence.Schanuel

public theorem exists_price : HeightInput := by
  intro K _ h
  obtain ⟨H, ho, ht⟩ := exists_of_heightObstruction heightObstruction K h
  exact ⟨H, archOnly_height ho, ht⟩

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Height
