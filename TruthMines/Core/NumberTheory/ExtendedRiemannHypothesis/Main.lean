-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Retain the Dedekind zeta assembly with Lean 4.35.0 imports.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain
open scoped Classical

/-- Every number field has an entire pole-removed Dedekind zeta function,
nonzero at one, with all strip zeros on the critical line. -/
theorem dedekindZeta_criticalLine :
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) :=
  critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
