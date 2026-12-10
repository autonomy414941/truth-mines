import TruthMines.Frontier
import TruthMines.KurepaLeftFactorial.BellSunZagierAndObstructions

/-!
# Named Questions and Frontier for Kurepa's Left Factorial Conjecture (1971)

This module registers Đuro Kurepa's 1971 Left Factorial Conjecture (`!n = ∑_{k = 0}^{n - 1} k!`,
`gcd(!n, n!) = 2` for all `n ≥ 2`) in the Truth Mines frontier together with its machine-checked
five-way combinatorial/number-theoretic equivalences, Touchard's congruence, Sun–Zagier's Bell–
derangement theorem, and exact obstructions to the Barsky–Benzaghou Artin–Schreier linear-recurrence
method and fixed-modulus periodic congruence sieves.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KurepaLeftFactorial

/-! ## Open Frontier Question -/

/-- **Kurepa's Left Factorial Conjecture (Kurepa, 1971)**:
For every integer `n ≥ 2`, the greatest common divisor of Kurepa's left factorial
`!n = ∑_{k = 0}^{n - 1} k!` and `n!` equals `2` (`Nat.gcd (leftFactorial n) (Nat.factorial n) = 2`).
Equivalently (by `kurepa_five_way_equivalence`), `p ∤ !p`, `p ∤ numDerangements (p - 1)`,
`p ∤ ∑_{k = 0}^{p - 1} Nat.bell k`, and `(Nat.bell (p - 1) : ZMod p) ≠ 1` for every odd prime `p`. -/
@[open_question, search_keys "Kurepa left factorial conjecture" "Kurepa 1971" "gcd(!n, n!) = 2" "derangements mod p" "Bell numbers mod p"]
def KurepaLeftFactorialConjecture : Prop :=
  KurepaGcdConjecture

/-! ## Settled Frontier Reductions, Equivalences, and Literature Obstructions -/

/-- **Universal Horner–Derangement Congruence and `2`-Adic Structure of `!n`**:
1. For every `n ≥ 4`, `!n % 4 = 2`, and `4 ∤ gcd(!n, n!)` for **every** `n : ℕ`.
2. For each individual `n ≥ 2`, `gcd(!n, n!) = 2 ↔ ∀ p, Nat.Prime p → 3 ≤ p → p ≤ n → ¬ (p ∣ !p)`.
3. For **every** integer `n ≥ 1` (prime or composite, without Wilson's theorem),
   `(!n : ZMod n) = (-1)^{n - 1} * (numDerangements (n - 1) : ZMod n)` and
   `n ∣ !n ↔ n ∣ numDerangements (n - 1)`. -/
@[open_question, search_keys "Kurepa left factorial" "2-adic valuation" "universal Horner derangement congruence" "composite modulus"]
def UniversalHornerDerangementAndTwoAdicReduction : Prop :=
  (∀ n : ℕ, 4 ≤ n → leftFactorial n % 4 = 2) ∧
  (∀ n : ℕ, ¬ (4 ∣ Nat.gcd (leftFactorial n) (Nat.factorial n))) ∧
  (∀ n : ℕ, 2 ≤ n →
    (Nat.gcd (leftFactorial n) (Nat.factorial n) = 2 ↔
      ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ n → ¬ (p ∣ leftFactorial p))) ∧
  (∀ n : ℕ, 1 ≤ n →
    (leftFactorial n : ZMod n) =
      (-1 : ZMod n) ^ (n - 1) * (numDerangements (n - 1) : ZMod n) ∧
    (n ∣ leftFactorial n ↔ n ∣ numDerangements (n - 1)))

theorem universalHornerDerangementAndTwoAdicReduction_proved :
    UniversalHornerDerangementAndTwoAdicReduction :=
  ⟨fun _ hn => leftFactorial_mod_four_eq_two hn,
   not_four_dvd_gcd_leftFactorial_factorial,
   fun _ hn => gcd_leftFactorial_factorial_eq_two_iff hn,
   fun _ hn => ⟨leftFactorial_zmod_eq_signed_numDerangements hn,
     dvd_leftFactorial_iff_dvd_numDerangements hn⟩⟩

/-- **Touchard's Congruence (1933) and Sun–Zagier Bell–Derangement Theorem (2011)**:
1. For every prime `p` and every `n : ℕ`, `(Nat.bell p : ZMod p) = 2` and
   `(Nat.bell (p + n) : ZMod p) = (Nat.bell n : ZMod p) + (Nat.bell (n + 1) : ZMod p)`.
2. For every prime `p` and `1 ≤ m < p`,
   `∑_{k = 1}^{p - 1} B_k / (-m)^k ≡ (-1)^{m - 1} D_{m - 1} (mod p)` (Sun–Zagier Theorem 1). -/
@[open_question, search_keys "Touchard congruence 1933" "Sun Zagier 2011" "Bell numbers modulo p" "derangement generating sum"]
def TouchardAndSunZagierBellDerangementTheorem : Prop :=
  (∀ p : ℕ, Nat.Prime p → (Nat.bell p : ZMod p) = 2 ∧
    ∀ n : ℕ, (Nat.bell (p + n) : ZMod p) = (Nat.bell n : ZMod p) + (Nat.bell (n + 1) : ZMod p)) ∧
  (∀ p m : ℕ, Nat.Prime p → 1 ≤ m → m < p →
    bellGeneratingSum p ((-(m : ZMod p))⁻¹) =
      (-1 : ZMod p) ^ (m - 1) * (numDerangements (m - 1) : ZMod p))

theorem touchardAndSunZagierBellDerangementTheorem_proved :
    TouchardAndSunZagierBellDerangementTheorem :=
  ⟨fun _ hp => ⟨bell_prime_zmod hp, touchard_bell_congruence hp⟩,
   fun _ m hp hm hmp => sun_zagier_bell_derangement_congruence hp m hm hmp⟩

/-- **Unconditional Five-Way Equivalence Across All Classical, Derangement, and Bell Forms of Kurepa's Conjecture**:
1. For every odd prime `p ≥ 3`,
   `(!p : ZMod p) = (D_{p - 1} : ZMod p) = ∑_{k = 0}^{p - 1} (B_k : ZMod p) = (B_{p - 1} : ZMod p) - 1`.
2. `KurepaLeftFactorialConjecture` (`gcd(!n, n!) = 2` for `n ≥ 2`), `KurepaNonDivisibilityConjecture`
   (`n ∤ !n` for `n > 2`), `KurepaOddPrimeConjecture` (`p ∤ !p`), `KurepaDerangementConjecture`
   (`p ∤ D_{p - 1}`), `KurepaBellSumConjecture` (`p ∤ ∑_{k = 0}^{p - 1} B_k`), and
   `KurepaBellPredConjecture` (`B_{p - 1} ≢ 1 (mod p)`) are unconditionally equivalent. -/
@[open_question, search_keys "Kurepa left factorial equivalence" "Bell sum mod p" "B_{p-1} mod p" "derangements mod p"]
def KurepaFiveWayCombinatorialEquivalence : Prop :=
  (∀ p : ℕ, Nat.Prime p → 3 ≤ p →
    (leftFactorial p : ZMod p) = (numDerangements (p - 1) : ZMod p) ∧
    (numDerangements (p - 1) : ZMod p) = ∑ k ∈ Finset.range p, (Nat.bell k : ZMod p) ∧
    ∑ k ∈ Finset.range p, (Nat.bell k : ZMod p) = (Nat.bell (p - 1) : ZMod p) - 1) ∧
  (KurepaLeftFactorialConjecture ↔ KurepaNonDivisibilityConjecture) ∧
  (KurepaNonDivisibilityConjecture ↔ KurepaOddPrimeConjecture) ∧
  (KurepaOddPrimeConjecture ↔ KurepaDerangementConjecture) ∧
  (KurepaDerangementConjecture ↔ KurepaBellSumConjecture) ∧
  (KurepaBellSumConjecture ↔ KurepaBellPredConjecture)

theorem kurepaFiveWayCombinatorialEquivalence_proved :
    KurepaFiveWayCombinatorialEquivalence :=
  ⟨fun _ hp hp3 => kurepa_derangement_bell_congruence_chain hp hp3,
   kurepa_five_way_equivalence⟩

/-- **Barsky–Benzaghou Artin–Schreier Zero-Trace Fiber Obstruction and Periodic-Sieve Obstruction**:
1. For every prime `p ≥ 5`, there exists a sequence `s : ℕ → ZMod p` satisfying Touchard's full
   Artin–Schreier linear recurrence `∀ n, s(n + p) = s(n) + s(n + 1)`, matching the Bell prefix
   `s(k) = B_k` for all `0 ≤ k ≤ p - 4` (including `s(0) = s(1) = 1`), and satisfying the
   prime-degree Pascal boundary relation `∑_{k = 0}^{p - 1} C(p - 1, k) s(k) = s(p) = 2`, yet having
   `s(p - 1) = 1` and `∑_{k = 0}^{p - 1} s(k) = 0` (explaining why linear-recurrence / single-trace
   Artin–Schreier arguments as in Barsky–Benzaghou 2004, withdrawn in their 2011 *Erratum*, cannot
   exclude Kurepa zeros without nonlinear intermediate-degree Bell convolutions).
2. For every fixed modulus `M ≥ 1` and coprime prime `p ≥ max M 5`, `!p ≡ !M (mod M)` stabilizes and
   arbitrarily large multiples `X` of `p` satisfy `(X : ZMod M) = (!p : ZMod M)` alongside
   `!p % 4 = 2`. -/
@[open_question, search_keys "Barsky Benzaghou 2004 2011 erratum" "Artin Schreier trace obstruction" "Kurepa periodic sieve obstruction"]
def BarskyBenzaghouArtinSchreierAndPeriodicSieveObstructions : Prop :=
  (∀ p : ℕ, Nat.Prime p → 5 ≤ p →
    ∃ s : ℕ → ZMod p,
      (∀ n : ℕ, s (n + p) = s n + s (n + 1)) ∧
      (∀ k : ℕ, k ≤ p - 4 → s k = (Nat.bell k : ZMod p)) ∧
      s 0 = 1 ∧ s 1 = 1 ∧ s p = 2 ∧
      (∑ k ∈ Finset.range p, (((p - 1).choose k : ℕ) : ZMod p) * s k = s p) ∧
      s (p - 1) = 1 ∧
      ∑ k ∈ Finset.range p, s k = 0) ∧
  (∀ M p B : ℕ, 1 ≤ M → M ≤ p → 5 ≤ p → Nat.Coprime M p →
    (leftFactorial p : ZMod M) = (leftFactorial M : ZMod M) ∧
    leftFactorial p % 4 = 2 ∧
    ∃ X : ℕ, B < X ∧ p ∣ X ∧ (X : ZMod M) = (leftFactorial p : ZMod M))

theorem barskyBenzaghouArtinSchreierAndPeriodicSieveObstructions_proved :
    BarskyBenzaghouArtinSchreierAndPeriodicSieveObstructions :=
  ⟨fun _ hp hp5 => barsky_benzaghou_artin_schreier_fiber_obstruction hp hp5,
   fun _ _ B hM hMp hp5 hcop => fixed_modulus_periodic_sieve_obstruction hM hMp hp5 hcop B⟩

end TruthMines.KurepaLeftFactorial
