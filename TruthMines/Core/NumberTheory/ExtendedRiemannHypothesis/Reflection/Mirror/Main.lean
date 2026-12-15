-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Data
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Bound
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistMain
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityMain
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldProof
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddProof
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MeanWidth
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Existence

/-!
# The mirror bound

Unconditional synthesis.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open scoped TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice

theorem mirrorBound : MirrorBound := by
  have := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.spectralPrice
  have := widLaw_of_rates SpectralPrice.triangle SpectralPrice.flat
  exact @mirrorBound_of _ _ unfold_pages
    (Twist.statement SpectralPrice.copy (Capacity.controlledVectors add_point))

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
