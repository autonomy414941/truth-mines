-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to use Lean 4.35.0 modules and explicit imports.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.DigitSum.UnboundedGain
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Read.FreeCost
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Digit
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Pulse
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem

/-!
# Geometric side of the finite comparison

Here we integrate the digit theorem (pulse construction plus high-digit
upgrade) and the assembly theorem.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

open Primes

attribute [local instance] readKnowledge

/-- Digit theorem for the comparison with arbitrary cold plane prices. -/
theorem hasDigitCircuits {K : Type} [Field K] [NumberField K]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J :=
  Clock.digit Fan.splitting Resonance.pulse Q hq sa H J

/-- Geometric construction: any desired lower bound on gain can be
achieved by admissible examples at sufficiently large regular scales.
See `GainLowerBound` for the quantifiers. -/
theorem gainLowerBound : GainLowerBound := by
  intro K _ _ Q hq sa H J
  exact DigitSum.unboundedGain_of_digitCircuits (hasDigitCircuits Q hq sa H J)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
