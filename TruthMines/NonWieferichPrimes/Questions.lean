import TruthMines.Frontier
import TruthMines.NonWieferichPrimes.SilvermanTheorem

/-!
# Frontier Registry for Wieferich and Non-Wieferich Primes

Registers two settled conditional theorems (Silverman 1988: infinitude and quantitative
`≫_a log x` lower bound for non-Wieferich primes in any base `a ≥ 2` under `AbcConjecture`) and
two open unconditional frontier conjectures (infinitude of base-2 Wieferich primes and
unconditional infinitude of base-2 non-Wieferich primes).
-/

set_option autoImplicit false

namespace TruthMines.NonWieferichPrimes

open TruthMines.RamanujanTauPrimeValuesAndAbcBounds

/-! ## Settled conditional theorems -/

/-- Silverman's 1988 theorem: the `abc` conjecture implies infinitely many non-Wieferich primes
in every integer base `a ≥ 2`. -/
@[open_question, search_keys "Silverman" "non-Wieferich" "Wieferich" "abc conjecture" "1988"]
def SilvermanNonWieferichInfinitude : Prop :=
  AbcConjecture → ∀ a : ℕ, 2 ≤ a →
    {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime a p}.Infinite

theorem silvermanNonWieferichInfinitude_settled : SilvermanNonWieferichInfinitude :=
  fun hAbc _ ha ↦ non_wieferich_primes_infinite_of_abcConjecture hAbc ha

/-- Silverman's 1988 quantitative theorem: the `abc` conjecture implies
`#{p ≤ x : p prime ∧ ¬ IsWieferichPrime a p} ≥ c log x - C` for every base `a ≥ 2`
(with `c = 1 / (6 log a)`). -/
@[open_question, search_keys "Silverman" "non-Wieferich" "log x" "abc conjecture" "1988"]
def SilvermanNonWieferichLogarithmicBound : Prop :=
  AbcConjecture → ∀ a : ℕ, 2 ≤ a →
    ∃ c C : ℝ, 0 < c ∧ ∀ x : ℝ, (a : ℝ) ≤ x →
      c * Real.log x - C ≤ (nonWieferichCount a x : ℝ)

theorem silvermanNonWieferichLogarithmicBound_settled :
    SilvermanNonWieferichLogarithmicBound :=
  fun hAbc _ ha ↦ non_wieferich_count_lower_bound_of_abcConjecture hAbc ha

/-! ## Open unconditional conjectures -/

/-- Whether there are infinitely many base-2 Wieferich primes (only `1093` and `3511` are known). -/
@[open_question, search_keys "Wieferich primes" "1093" "3511" "infinitely many"]
def InfinitelyManyBase2WieferichPrimes : Prop :=
  {p : ℕ | IsWieferichPrime 2 p}.Infinite

/-- Unconditional infinitude of base-2 non-Wieferich primes (open without `abc`). -/
@[open_question, search_keys "non-Wieferich primes" "base 2" "unconditional" "infinitely many"]
def InfinitelyManyBase2NonWieferichPrimes : Prop :=
  {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime 2 p}.Infinite

end TruthMines.NonWieferichPrimes
