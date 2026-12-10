import TruthMines.Frontier
import TruthMines.PrimitiveWeirdPrimePowers.LargestPrimeSquareWitnesses
import TruthMines.PrimitiveWeirdPrimePowers.HaslerPrimitivityCriterion
import TruthMines.PrimitiveWeirdPrimePowers.OddWeirdFactorBounds

/-!
# Named Questions and Frontier for Primitive Weird Prime Powers and Odd Weird Numbers

This module registers the settled theorems and remaining open problems around primitive weird
numbers (OEIS `A002975`, `A006037`, `A273815`) and odd weird numbers (Erdős Problem #470;
Benkoski and Erdős, *Mathematics of Computation* 28 (1974), 617–623), centered on the open
questions in Section 6 of Gianluca Amato, Maximilian F. Hasler, Giuseppe Melfi, and Maurizio Parton,
*"Primitive abundant and weird numbers with many prime factors"* (*Journal of Number Theory* 201
(2019), 436–459, `arXiv:1802.07178`), Hasler's OEIS `A002975` primitivity conjecture (2014/2020),
and Giuseppe Melfi's MathOverflow question #506281 (December 2025).
-/

set_option autoImplicit false

namespace TruthMines.PrimitiveWeirdPrimePowers

/-! ## Settled questions -/

/-- **Affirmative Settlement of Open Question 6.3 (`arXiv:1802.07178` §6) and Sharp `2^k * p * q^e`
Threshold**:
There exist primitive weird numbers whose largest prime factor appears to an exponent `≥ 2`
(specifically `70385835920384 = 2^10 * 4091 * 4099^2` at `Ω = 13`,
`84590253781250048 = 2^11 * 4273 * 98327^2` at `Ω = 14`, and
`97283687501910016 = 2^12 * 9829 * 49157^2` at `Ω = 15`), while inside the two-odd-prime family
`2^k * p * q^e` (`k ≥ 1`, `3 ≤ p < q` primes, `e ≥ 2`) every primitive weird member satisfies
`e = 2`, `13 ≤ Ω`, and `70385835920384 ≤ 2^k * p * q^e`. -/
@[open_question, search_keys "1802.07178" "A002975" "primitive weird number largest prime factor squared"]
def PrimitiveWeirdLargestPrimeSquaredSettlement : Prop :=
  (∃ n : ℕ, IsPrimitiveWeird n ∧ (maxPrimeFactor n) ^ 2 ∣ n) ∧
  IsPrimitiveWeird 70385835920384 ∧
  (maxPrimeFactor 70385835920384) ^ 2 ∣ 70385835920384 ∧
  (∀ k p q e : ℕ, 1 ≤ k → Nat.Prime p → Nat.Prime q → 3 ≤ p → p < q → 2 ≤ e →
    IsPrimitiveWeird (2 ^ k * p * q ^ e) →
      e = 2 ∧ 13 ≤ omegaCount (2 ^ k * p * q ^ e) ∧ 70385835920384 ≤ 2 ^ k * p * q ^ e)

theorem primitiveWeirdLargestPrimeSquaredSettlement_proved :
    PrimitiveWeirdLargestPrimeSquaredSettlement := by
  rcases witness_70385835920384_primitiveWeird with ⟨hpw, hmax, hsq, _⟩
  refine ⟨⟨70385835920384, hpw, by rwa [hmax]⟩, hpw, by rwa [hmax], ?_⟩
  intro k p q e hk hp hq hp3 hpq he hpw'
  rcases sharp_threshold_two_pow_prime_prime_pow hk hp hq hp3 hpq he hpw' with
    ⟨he2, _, hom, hmin⟩
  exact ⟨he2, hom, hmin⟩

/-- **Universal Higher-Power Obstruction in `2^k * p * q^e` (`e ≥ 3`)**
(blocking `e ≥ 3` in Open Question 6.3 and ruling out the entire two-odd-prime family `2^k * p * q^e`
for Open Question 6.2 / Melfi MathOverflow #506281):
For all `k ≥ 1`, all odd primes `3 ≤ p < q`, and all `e ≥ 3`, `2^k * p * q^e` is never primitive
abundant (and never primitive weird). -/
@[open_question, search_keys "1802.07178" "506281" "primitive abundant primitive weird cubic odd prime"]
def TwoPowPrimePrimeCubeObstruction : Prop :=
  ∀ k p q e : ℕ, 1 ≤ k → Nat.Prime p → Nat.Prime q → 3 ≤ p → p < q → 3 ≤ e →
    ¬ IsPrimitiveAbundant (2 ^ k * p * q ^ e) ∧ ¬ IsPrimitiveWeird (2 ^ k * p * q ^ e)

theorem twoPowPrimePrimeCubeObstruction_proved :
    TwoPowPrimePrimeCubeObstruction :=
  fun _ _ _ _ hk hp hq hp3 hpq he =>
    ⟨not_isPrimitiveAbundant_two_pow_prime_prime_pow hk hp hq hp3 hpq he,
     not_isPrimitiveWeird_two_pow_prime_prime_pow hk hp hq hp3 hpq he⟩

/-- **Repeated-Odd-Prime Jump Obstruction and Arbitrary-`ω` / Three-Prime Settlement for Hasler's
Primitivity Conjecture** (OEIS `A002975`; Open Question 6.4 of `arXiv:1802.07178`):
1. Any non-primitive weird number `w` with `¬ IsWeird (w / maxPrimeFactor w)` must have an odd prime
   `3 ≤ r < maxPrimeFactor w` with `r^2 ∣ w` and
   `maxPrimeFactor w * σ((maxPrimeFactor w)^(v_q(w) - 1)) < r * σ(r^(v_r(w) - 1))`.
2. Hence Hasler's conjecture `IsPrimitiveWeird w ↔ ¬ IsWeird (w / maxPrimeFactor w)` holds for every
   weird number `w` having no odd prime square strictly below `maxPrimeFactor w`, and also holds
   unconditionally for every three-prime weird number `w = 2^k * p^b * q^c` (`k ≥ 1`, `1 ≤ b ≤ 2`,
   `c ≥ 1`, `3 ≤ p < q` primes). -/
@[open_question, search_keys "1802.07178" "A002975" "weird number primitive divided by largest prime factor"]
def HaslerWeirdPrimitivityReductionAndThreePrimeSettlement : Prop :=
  (∀ w : ℕ, IsWeird w →
    (∀ r : ℕ, Nat.Prime r → 3 ≤ r → r < maxPrimeFactor w → ¬ r ^ 2 ∣ w) →
      (IsPrimitiveWeird w ↔ ¬ IsWeird (w / maxPrimeFactor w))) ∧
  (∀ k p q b c : ℕ, 1 ≤ k → 1 ≤ b → b ≤ 2 → 1 ≤ c →
    Nat.Prime p → Nat.Prime q → 3 ≤ p → p < q →
    IsWeird (2 ^ k * p ^ b * q ^ c) →
      (IsPrimitiveWeird (2 ^ k * p ^ b * q ^ c) ↔
        ¬ IsWeird (2 ^ k * p ^ b * q ^ c / maxPrimeFactor (2 ^ k * p ^ b * q ^ c))))

theorem haslerWeirdPrimitivityReductionAndThreePrimeSettlement_proved :
    HaslerWeirdPrimitivityReductionAndThreePrimeSettlement := by
  refine ⟨fun _ hw hno => hasler_primitivity_iff_of_no_odd_prime_sq_lt_max hw hno, ?_⟩
  intro k p q b c hk hb1 hb2 hc1 hp hq hp3 hpq hw
  rcases hasler_primitivity_iff_two_pow_prime_le_sq_prime_pow hk hb1 hb2 hc1 hp hq hp3 hpq hw with
    ⟨hmax, hiff⟩
  rwa [hmax]

/-- **Unconditional Prime-Factor and Squarefree Bounds for Odd Weird Numbers**
(Erdős Problem #470; Open Question 6.6 of `arXiv:1802.07178`; OEIS `A287728`):
Every odd weird number satisfies `6 ≤ Ω(n)`, every odd squarefree weird number has at least `5`
distinct prime factors, and every odd squarefree weird number not divisible by `3` has at least `8`
distinct prime factors. -/
@[open_question, search_keys "erdos 470" "1802.07178" "odd weird number prime factors"]
def OddWeirdPrimeFactorBounds : Prop :=
  (∀ n : ℕ, Odd n → IsWeird n → 6 ≤ omegaCount n) ∧
  (∀ n : ℕ, Odd n → Squarefree n → IsWeird n → 5 ≤ n.primeFactors.card) ∧
  (∀ n : ℕ, Odd n → Squarefree n → ¬ 3 ∣ n → IsWeird n → 8 ≤ n.primeFactors.card)

theorem oddWeirdPrimeFactorBounds_proved :
    OddWeirdPrimeFactorBounds :=
  ⟨fun _ hodd hw => six_le_omegaCount_of_odd_isWeird hodd hw,
   fun _ hodd hsf hw => five_le_card_primeFactors_of_odd_squarefree_isWeird hodd hsf hw,
   fun _ hodd hsf hnot3 hw =>
     eight_le_card_primeFactors_of_odd_squarefree_not_three_dvd hw.1.1 hodd hsf hnot3 (le_of_lt hw.1.2)⟩

/-! ## Open next questions in the vein -/

/-- **Erdős Problem #470 — Nonexistence of Odd Weird Numbers**
(Benkoski and Erdős, *Math. Comp.* 28 (1974), 617–623; Open Question 6.6 of `arXiv:1802.07178`;
OEIS `A006037`):
Are all weird numbers even (equivalently, does no odd weird number exist)? -/
@[open_question, search_keys "erdos 470" "A006037" "odd weird number"]
def NoOddWeirdNumberConjecture : Prop :=
  ∀ n : ℕ, Odd n → ¬ IsWeird n

/-- **Open Question 6.2 (`arXiv:1802.07178` §6; Giuseppe Melfi, MathOverflow #506281, Dec 2025)**:
Does there exist a primitive weird number divisible by the cube `p^3` of an odd prime `p`? -/
@[open_question, search_keys "1802.07178" "506281" "primitive weird number cube of an odd prime"]
def OddPrimeCubePrimitiveWeirdExistence : Prop :=
  ∃ n p : ℕ, IsPrimitiveWeird n ∧ Nat.Prime p ∧ 3 ≤ p ∧ p ^ 3 ∣ n

/-- **Open Question 6.4 — General Hasler Weird Primitivity Conjecture**
(M. F. Hasler, OEIS `A002975`, 2014/2020; Amato–Hasler–Melfi–Parton, *J. Number Theory* 201 (2019),
Open Question 6.4):
Is every weird number `w` primitive weird if and only if `w / maxPrimeFactor w` is not weird? -/
@[open_question, search_keys "1802.07178" "A002975" "Hasler weird number primitive largest prime factor"]
def HaslerGeneralWeirdPrimitivityConjecture : Prop :=
  ∀ w : ℕ, IsWeird w → (IsPrimitiveWeird w ↔ ¬ IsWeird (w / maxPrimeFactor w))

end TruthMines.PrimitiveWeirdPrimePowers
