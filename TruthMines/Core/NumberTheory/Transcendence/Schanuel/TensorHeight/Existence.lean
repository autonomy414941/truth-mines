-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.Transcendence.Schanuel.TensorHeight.Plane
public import TruthMines.Core.NumberTheory.Transcendence.Schanuel.Cube.Basic
import TruthMines.Core.NumberTheory.Transcendence.Schanuel.TensorHeight.Amplification

/-!
# Existence of a profile with a height obstruction

For each number field in ℂ containing i, we construct a tight conic
profile satisfying the height condition used in the Schanuel proof.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Schanuel.TensorHeight

theorem HeightObstruction.of_estimates : TensorPrice.Laws → Cube.Amplification → HeightObstruction := by
  intro laws cube K _ _
  obtain ⟨H, metric, square, v, tight, conic, eq⟩ := cube K K.subtype
  exact ⟨v, tight, conic, height_of_fence K H v eq (fence_plane H
    (fun f => fence_square H metric square f))⟩

end TruthMines.Core.NumberTheory.Transcendence.Schanuel.TensorHeight
