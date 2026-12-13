-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include the definitions from Primes.Target.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Band
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Rational

/-!
# Qualitative Chebotarev input for activation

Activation (the manuscript's `r:boost` and choice of auxiliary split prime)
uses a consequence of the qualitative Chebotarev asymptotic for the fixed
Galois extension. In the `band` statement only the lower bound is needed.
No uniformity in the band (hence none in e.g. digit count).

See `ChebotarevProof` for the derivation from `FrobAnalytic`.
-/

public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter
open scoped Topology

structure Chebotarev (K : Type*) [Field K] [NumberField K] : Prop where
  band (g : Gal(K/ℚ)) (B : Band) {c : ℝ} :
    c < B.logLength / Module.finrank ℚ K →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s (primeWeight g)
  auxPrime :
    ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
      m ^ 2 ≤ Real.log p.val ∧ Real.log p.val ≤ 2 * m ^ 2 ∧ Splits K p

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes

/-!
# From zeros to prime excess

Statement interface. For the proof see `Primes.Theorem`.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter

/-- Prime excess lemma needed for the main argument (cf. Lemma a:target).

Here we select the top field; `q` can be any prime;
split/principal hypotheses are not needed until we do arithmetic with digits, and
primes for that purpose are supplied separately (see `HasDigitPrimes`).
Frequency in `Scale.large` means arbitrarily large scale with fixed parameters including `q`;
see `Primes.Scale` for our exponents, regularity, and asymptotic conventions.
`Chebotarev` is the qualitative input also needed for the same field in the boost step. -/
def PrimeTarget : Prop :=
  ¬ CriticalLine →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Chebotarev K ∧
        ∀ q : ℕ, q.Prime → ∃ (h : Gal(K/ℚ)) (P : ScaleParams),
          ∃ᶠ s in Scale.large q P, s.Excess h

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes
