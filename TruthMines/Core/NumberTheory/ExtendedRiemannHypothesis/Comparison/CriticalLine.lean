-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include the definitions from Activation.Statement.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob

/-! ## Arithmetic upper bound for the comparison -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open TruthMines.Core.NumberTheory.Transcendence.Tensor NumberField Primes

/-- The arithmetic side of the finite comparison.

As needed for the critical line, following r:bound. For the digit prime,
choose the prices uniformly. As the scale tends to infinity with prime
excess, and with fixed growth parameters (including `C`), the gain per
lane of *any* admissible configuration stays bounded above.

We only target a constant upper bound, not vanishing gain.
See the comparison definitions for minor variations in admissibility
conditions, and `Scale` for the scales and excess used here.
-/
def ArithmeticBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (_ : Chebotarev K)
    (Q : DigitPrime K),
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ),
    ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain H J V lows y ≤ B

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
end

/-!
# Critical line by the finite comparison

The deduction of Theorem 1.1 given:

* `Primes.PrimeTarget` and `HasDigitPrimes` — prime inputs;
* `ArithmeticBound` — upper bound on normalized excess price;
* `GainLowerBound` — geometric construction giving a lower bound on the same quantity.

Cf. the end of the chapter "The finite comparison".
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

open Filter

public theorem critical_line_of_comparison (excess : Primes.PrimeTarget)
    (digits : HasDigitPrimes) (upper : ArithmeticBound)
    (lower : GainLowerBound) : CriticalLine := by
  apply Classical.byContradiction
  intro failure
  obtain ⟨K, _, _, _, cheb, freq⟩ := excess failure
  obtain ⟨Q, large⟩ := digits K 1000000
  obtain ⟨g, params, often⟩ := freq Q.q Q.prime_q
  obtain ⟨H, J, bound⟩ := upper K cheb Q
  obtain ⟨C, build⟩ := lower K Q large.le params H J
  obtain ⟨B, cap⟩ := bound params g C
  obtain ⟨R, hR⟩ := exists_gt B
  apply often
  filter_upwards [build R, cap] with s exampleData bounded hExcess
  obtain ⟨E, _, _, ι, _, n, _, V, lows, y, adm, le_gain⟩ := exampleData
  exact hR.not_ge (le_gain.trans (bounded hExcess adm))

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
