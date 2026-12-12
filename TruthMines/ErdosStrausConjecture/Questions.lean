import TruthMines.Frontier
import TruthMines.ErdosStrausConjecture.Defs
import TruthMines.ErdosStrausConjecture.MordellReductionAndPrimePartition
import TruthMines.ErdosStrausConjecture.FiniteCoverImpossibilityAndQuadraticObstructions
import TruthMines.ErdosStrausConjecture.HeightAndTwoTermReduction

/-!
# Open Questions and Settled Structural Theorems for Erdős–Straus

This module registers the open frontier conjectures (`ErdosStrausFourNumeratorConjecture`,
`SierpinskiFiveNumeratorConjecture`) and the settled structural theorems
proved in `TruthMines.ErdosStrausConjecture`.
-/

namespace TruthMines.ErdosStrausConjecture

open TruthMines

/-- The Erdős–Straus Conjecture: for every integer `n ≥ 2`, `4 / n = 1 / x + 1 / y + 1 / z`
has a solution in positive integers `x, y, z`. -/
@[open_question, search_keys "Erdos-Straus conjecture" "4/n = 1/x + 1/y + 1/z"]
def ErdosStrausFourNumeratorConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ErdosStrausAt n

/-- The Sierpiński Conjecture (`k = 5`): for every integer `n ≥ 2`, `5 / n = 1 / x + 1 / y + 1 / z`
has a solution in positive integers `x, y, z`. -/
@[open_question, search_keys "Sierpinski conjecture" "5/n = 1/x + 1/y + 1/z"]
def SierpinskiFiveNumeratorConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → SierpinskiAt n

/-- Mordell's `mod 840` prime-class reduction (settled). -/
@[open_question, search_keys "Erdos-Straus Mordell 840 reduction"]
def ErdosStrausMordellPrimeReduction : Prop :=
  (∀ n : ℕ, 2 ≤ n → ErdosStrausAt n) ↔
    (∀ p : ℕ, p.Prime → IsMordellExceptionalModEightForty (p % 840) → ErdosStrausAt p)

theorem erdosStrausMordellPrimeReduction_proved : ErdosStrausMordellPrimeReduction :=
  erdosStraus_iff_prime_mordell_classes

/-- Every Erdős–Straus solution for prime `p ≥ 5` admits an ordered Type I or Type II witness
(settled). -/
@[open_question, search_keys "Erdos-Straus Type I Type II prime partition"]
def ErdosStrausPrimeTypeOneOrTypeTwo : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ErdosStrausAt p →
    ∃ x y z : ℕ, TypeOneWitness p x y z ∨ TypeTwoWitness p x y z

private theorem eq_perm_ordered {p a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : 4 * a * b * c = p * (b * c + a * c + a * b)) :
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ 4 * x * y * z = p * (y * z + x * z + x * y) := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact ⟨a, b, c, ha, hab, hbc, heq⟩
    · by_cases hac : a ≤ c
      · exact ⟨a, c, b, ha, hac, by omega, by linarith [show 4 * a * c * b = 4 * a * b * c by ring,
          show c * b + a * b + a * c = b * c + a * c + a * b by ring]⟩
      · exact ⟨c, a, b, hc, by omega, hab, by linarith [show 4 * c * a * b = 4 * a * b * c by ring,
          show a * b + c * b + c * a = b * c + a * c + a * b by ring]⟩
  · by_cases hac : a ≤ c
    · exact ⟨b, a, c, hb, by omega, hac, by linarith [show 4 * b * a * c = 4 * a * b * c by ring,
        show a * c + b * c + b * a = b * c + a * c + a * b by ring]⟩
    · by_cases hbc : b ≤ c
      · exact ⟨b, c, a, hb, hbc, by omega, by linarith [show 4 * b * c * a = 4 * a * b * c by ring,
          show c * a + b * a + b * c = b * c + a * c + a * b by ring]⟩
      · exact ⟨c, b, a, hc, by omega, by omega, by linarith [show 4 * c * b * a = 4 * a * b * c by ring,
          show b * a + c * a + c * b = b * c + a * c + a * b by ring]⟩

theorem erdosStrausPrimeTypeOneOrTypeTwo_proved : ErdosStrausPrimeTypeOneOrTypeTwo := by
  intro p hp hpFive ⟨a, b, c, ha, hb, hc, heq⟩
  obtain ⟨x, y, z, hx, hxy, hyz, heq'⟩ := eq_perm_ordered ha hb hc heq
  obtain ⟨_, _, _, _, _, _, _, htype, _⟩ :=
    prime_egyptian_exact_partition hp hpFive hx hxy hyz heq'
  exact ⟨x, y, z, htype⟩

/-- CRT simultaneous escape progression avoiding any finite list of prime obstructions `≥ 11`
within `1 (mod 840)` (settled). -/
@[open_question, search_keys "Erdos-Straus CRT simultaneous escape"]
def ErdosStrausInfiniteEscapeProgression : Prop :=
  ∀ L : List (ℕ × ℕ),
    (∀ p ∈ L, p.1.Prime ∧ 11 ≤ p.1) →
    (L.map Prod.fst).Nodup →
    ∃ M R : ℕ, 0 < M ∧ ∀ k : ℕ,
      (R + M * k) % 840 = 1 ∧ ∀ p ∈ L, (R + M * k) % p.1 = p.2 % p.1

theorem erdosStrausInfiniteEscapeProgression_proved : ErdosStrausInfiniteEscapeProgression :=
  infinite_progression_avoids_finite_prime_obstructions

/-- Finiteness of ordered solutions to `k / n = 1 / x + 1 / y + 1 / z` (settled). -/
@[open_question, search_keys "Egyptian fraction finite solution set"]
def EgyptianThreeFiniteSolutionSet : Prop :=
  ∀ k n : ℕ, 0 < k → 0 < n →
    { t : ℕ × ℕ × ℕ | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      k * t.1 * t.2.1 * t.2.2 = n * (t.2.1 * t.2.2 + t.1 * t.2.2 + t.1 * t.2.1) }.Finite

theorem egyptianThreeFiniteSolutionSet_proved : EgyptianThreeFiniteSolutionSet :=
  fun _ _ hk hn => egyptian_three_finite_solutions hk hn

end TruthMines.ErdosStrausConjecture
