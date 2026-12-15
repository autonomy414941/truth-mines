-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTheorem
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Result

/-!
# Full digits

Putting together all the pieces of the clock upgrade: given the split theorem, the pulse theorem
and read results, get full digits at all indices.
-/

public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock

open Primes

/-- Full digit theorem (given splitting, pulse and read results). -/
theorem digit [FiniteRead] (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo, seeds⟩ := pulse Q hq sa H J
  exact Upgrade.digit bits_thm (jobThm split) hq lo seeds

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock
