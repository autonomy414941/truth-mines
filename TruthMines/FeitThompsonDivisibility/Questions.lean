import TruthMines.Frontier
import TruthMines.FeitThompsonDivisibility.CyclotomicReciprocityAndObstructions

/-!
# Named Questions and Frontier for the Feit–Thompson Divisibility Conjecture (1962)

This module registers the **Feit–Thompson Divisibility Conjecture** (Walter Feit and John G.
Thompson, *Proc. Nat. Acad. Sci. U.S.A.* **48** (1962), 968–970; *Pacific J. Math.* **13** (1963),
775–1029) in the Truth Mines frontier together with its non-weakening one-quadrant reduction,
diagonal Goormaghtigh exclusion, `2 p q` cyclotomic prime-divisor law, Motose's quadratic-reciprocity
exclusion (`q ≡ 3 (mod 4)`, `p ≡ 1 (mod 4)`), `q = 3` primality/`p ≡ 11 (mod 12)` narrowing, and
machine-checked refutations of Stephens's strong coprimality conjecture and Le's 2012 cubic-residue
coprime-representation lemma.
-/

set_option autoImplicit false

namespace TruthMines.FeitThompsonDivisibility

/-! ## Open Frontier Question -/

/-- **The Feit–Thompson Divisibility Conjecture (Feit & Thompson, 1962)**:
For all distinct primes `p ≠ q`, `(p^q - 1) / (p - 1)` does not divide `(q^p - 1) / (q - 1)`. -/
@[open_question, search_keys "Feit-Thompson conjecture" "Feit Thompson 1962" "(p^q - 1)/(p - 1)" "Odd Order Theorem" "cyclotomic divisibility"]
def FeitThompsonDivisibilityConjecture : Prop :=
  FeitThompsonConjecture

/-! ## Settled Frontier Reductions, Infinite-Family Exclusions, and Literature Obstructions -/

/-- **Exponential Dominance, Diagonal Goormaghtigh Exclusion, and One-Quadrant Equivalence**:
1. For all integers `3 ≤ a < b`, `b^a < a^b` and `(b^a - 1) / (b - 1) < (a^b - 1) / (a - 1)`.
2. For all distinct primes `p ≠ q`, `(p^q - 1) / (p - 1) ≠ (q^p - 1) / (q - 1)`.
3. The full two-sided `FeitThompsonDivisibilityConjecture` is unconditionally equivalent to the
   single-quadrant odd-prime conjecture `OrderedOddFeitThompsonConjecture` (`3 ≤ q < p`). -/
@[open_question, search_keys "Feit-Thompson conjecture" "exponential dominance" "Goormaghtigh diagonal primes" "one-quadrant reduction"]
def FeitThompsonOneQuadrantAndDiagonalReduction : Prop :=
  (∀ a b : ℕ, 3 ≤ a → a < b →
    b ^ a < a ^ b ∧ feitThompsonQuotient b a < feitThompsonQuotient a b) ∧
  (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q →
    feitThompsonQuotient p q ≠ feitThompsonQuotient q p) ∧
  (FeitThompsonDivisibilityConjecture ↔ OrderedOddFeitThompsonConjecture)

theorem feitThompsonOneQuadrantAndDiagonalReduction_proved :
    FeitThompsonOneQuadrantAndDiagonalReduction :=
  ⟨fun _ _ ha hab => ⟨pow_lt_pow_of_three_le_lt ha hab,
     feitThompsonQuotient_lt_of_three_le_lt ha hab⟩,
   fun _ _ hp hq hne => feitThompsonQuotient_ne_of_prime_ne hp hq hne,
   feit_thompson_iff_ordered_odd_primes⟩

/-- **Cyclotomic `2 p q` Order Law, Motose's Quadratic-Reciprocity Exclusion, and `q = 3` Narrowing**:
1. Whenever `3 ≤ q < p` are primes with `Φ_q(p) ∣ Φ_p(q)`, `p % q ≠ 1`, every prime divisor `ℓ` of
   `Φ_q(p)` satisfies `2 p q ∣ (ℓ - 1)`, and `2 p q ∣ (Φ_q(p) - 1)`.
2. For all primes `3 ≤ q < p` with `q % 4 = 3` and `p % 4 = 1` (including all twin-prime pairs
   `(q, q + 2)` with `q % 4 = 3`), `Φ_q(p) ∤ Φ_p(q)` holds unconditionally.
3. For `q = 3 < p`, any hypothetical counterexample prime `p` must have `p^2 + p + 1` prime and
   `p % 12 = 11`. -/
@[open_question, search_keys "Feit-Thompson conjecture" "Motose quadratic reciprocity" "2pq cyclotomic divisor" "q = 3 primality mod 12"]
def FeitThompsonCyclotomicReciprocityAndQThreeReduction : Prop :=
  (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 3 ≤ q → q < p →
    feitThompsonQuotient p q ∣ feitThompsonQuotient q p →
      p % q ≠ 1 ∧
      2 * p * q ∣ feitThompsonQuotient p q - 1 ∧
      ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ feitThompsonQuotient p q → 2 * p * q ∣ ℓ - 1) ∧
  (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 3 ≤ q → q < p →
    q % 4 = 3 → p % 4 = 1 → ¬ (feitThompsonQuotient p q ∣ feitThompsonQuotient q p)) ∧
  (∀ p : ℕ, Nat.Prime p → 3 < p →
    feitThompsonQuotient p 3 ∣ feitThompsonQuotient 3 p →
      Nat.Prime (p ^ 2 + p + 1) ∧ p % 12 = 11)

theorem feitThompsonCyclotomicReciprocityAndQThreeReduction_proved :
    FeitThompsonCyclotomicReciprocityAndQThreeReduction :=
  ⟨fun _ _ hp hq hq3 hqp hdvd =>
     ⟨mod_ne_one_of_feitThompson_dvd (by omega) (by omega) hdvd,
      two_mul_mul_dvd_feitThompsonQuotient_sub_one hp hq hq3 hqp hdvd,
      fun _ hℓ hℓ_dvd =>
        two_mul_mul_dvd_pred_prime_of_feitThompson_dvd hp hq hq3 hqp hdvd hℓ hℓ_dvd⟩,
   fun _ _ hp hq hq3 hqp hq4 hp4 =>
     not_feitThompson_dvd_of_mod_four hp hq hq3 hqp hq4 hp4,
   fun _ hp hp3 hdvd => feit_thompson_q_eq_three_reduction hp hp3 hdvd⟩

/-- **Stephens (1971) Strong-Coprimality Counterexample and Le (2012) Cubic-Residue Lemma Obstruction**:
1. Pure-kernel verification of Stephens's counterexample `(p, q) = (17, 3313)` with common prime
   factor `2 · 17 · 3313 + 1 = 112643 ∣ gcd(Φ_{3313}(17), Φ_{17}(3313))`, refuting the Strong
   Feit–Thompson Coprimality Conjecture (`gcd(Φ_q(p), Φ_p(q)) = 1`).
2. Pure-kernel refutation at prime `ℓ = 307 ≡ 1 (mod 3)` (`192^3 ≡ 3 (mod 307)`,
   `4 · 307 = 16^2 + 243 · 2^2`, with zero coprime solutions `(a, b) ∈ ℤ^2` to
   `a^2 + 243 b^2 = 4 · 307`) of the cubic-residue coprime-representation lemma underlying M. H.
   Le's claimed `q = 3` proof (2012). -/
@[open_question, search_keys "Stephens 1971 17 3313 112643" "Strong Feit-Thompson conjecture" "Mao-Hua Le 2012 cubic residue obstruction"]
def FeitThompsonStrongCoprimalityAndCubicLemmaObstructions : Prop :=
  (Nat.Prime 17 ∧ Nat.Prime 3313 ∧ Nat.Prime 112643 ∧
    112643 = 2 * 17 * 3313 + 1 ∧
    112643 ∣ Nat.gcd (feitThompsonQuotient 17 3313) (feitThompsonQuotient 3313 17) ∧
    Nat.gcd (feitThompsonQuotient 17 3313) (feitThompsonQuotient 3313 17) ≠ 1) ∧
  (Nat.Prime 307 ∧ 307 % 3 = 1 ∧ (∃ x : ZMod 307, x ^ 3 = 3) ∧
    16 ^ 2 + 243 * 2 ^ 2 = 4 * 307 ∧
    ¬ ∃ a b : ℤ, a ^ 2 + 243 * b ^ 2 = 4 * 307 ∧ IsCoprime a b)

theorem feitThompsonStrongCoprimalityAndCubicLemmaObstructions_proved :
    FeitThompsonStrongCoprimalityAndCubicLemmaObstructions := by
  rcases le_2012_cubic_residue_coprime_lemma_obstruction with
    ⟨h307, hm3, hcube, hrep, _, hnocop⟩
  exact ⟨stephens_1971_strong_coprimality_obstruction,
    ⟨h307, hm3, hcube, hrep, hnocop⟩⟩

end TruthMines.FeitThompsonDivisibility
