-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Defs
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Read

/-! # The read of a sensor -/

public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

open TruthMines.Core.NumberTheory.Transcendence.Tensor (Plane)

lemma Has.read {R L : Type} [CommRing R]
    {S : Sensors R L} {z : L → R} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    (S.bose V).Read (Signal.C z) t.mask.profile := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact V.read_maskBose S.masks S.z i

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
