-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistSpec
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.PriceLaws
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.CopyLaw
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistWire

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open TruthMines.Core.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open TruthMines.Core.NumberTheory.Transcendence.TensorRate

theorem statement [PriceCorrespondence] (copy : CopyLaw) (cap : Capacity.ControlledVectors) :
    Statement := by
  intro K _ _ S hS p hp
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  refine ⟨twistPrice p, ⟨twistPrice_laws p copy, ?_⟩, ?_⟩
  · exact wire_price copy cap hS p hp
  · intro A _ _ a b hb D _ _
    exact mirror_limit p copy a b hb D

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
