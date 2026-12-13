-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Change
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Embedding
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read

/-! # Reading genuine signals from a family of masks -/

public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.View

open TruthMines.Core.NumberTheory.Transcendence.Tensor (Plane)

variable {R L α : Type} [CommRing R] [Finite α]
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)

lemma applied_maskBose (i : α) :
    (M i).Applied (V.maskBose M x) (fun y => Sum.inr ⟨i, y⟩) (Signal.C (x i)) := by
  simpa only [Signal.rename_C] using
    (Bose.empty R V).applied_masks M (fun j => Signal.C (x j)) i

lemma read_maskBose (i : α) :
    (V.maskBose M x).Read (Signal.C (x i)) (M i).profile :=
  (V.applied_maskBose M x i).read

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.View
