import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Bounds.Defs
import TruthMines.AdjacentDivisors.LeastPreimages

/-!
# Named questions and frontier for OEIS A251758 (`adjacentDivisorRatio`)

This module registers the settled least-preimage statements (including the verbatim Mathlib
primorial-quotient form of `OeisA251758.conjecture` from `FormalConjectures/OEIS/251758.lean`)
together with the next open questions in the same vein using `@[open_question]`.
-/

set_option autoImplicit false

namespace TruthMines.AdjacentDivisors

/-- Product of the first `k` primes (0-indexed: `kthPrimorial 4 = 2 * 3 * 5 * 7`).
Matches `Nat.kthPrimorial` in `FormalConjecturesForMathlib/Data/Nat/Prime/Nth.lean`. -/
noncomputable def kthPrimorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

private theorem nth_prime_eq {k p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

private theorem primeCounting'_8 : Nat.primeCounting' 8 = 4 := by
  rw [Nat.primeCounting', Nat.count_eq_card_filter_range]
  decide

private theorem nth_prime_0 : Nat.nth Nat.Prime 0 = 2 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_1 : Nat.nth Nat.Prime 1 = 3 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_2 : Nat.nth Nat.Prime 2 = 5 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_3 : Nat.nth Nat.Prime 3 = 7 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_4 : Nat.nth Nat.Prime 4 = 11 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_5 : Nat.nth Nat.Prime 5 = 13 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_6 : Nat.nth Nat.Prime 6 = 17 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_7 : Nat.nth Nat.Prime 7 = 19 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_8 : Nat.nth Nat.Prime 8 = 23 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_9 : Nat.nth Nat.Prime 9 = 29 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_10 : Nat.nth Nat.Prime 10 = 31 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
private theorem nth_prime_11 : Nat.nth Nat.Prime 11 = 37 :=
  nth_prime_eq (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)

/-- Evaluates the upstream `FormalConjectures/OEIS/251758.lean` primorial quotient. -/
theorem kthPrimorial_12_div_primeCounting'_8 :
    kthPrimorial 12 / kthPrimorial (Nat.primeCounting' 8) = 35336848261 := by
  rw [primeCounting'_8, kthPrimorial, kthPrimorial]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero,
    nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_5,
    nth_prime_6, nth_prime_7, nth_prime_8, nth_prime_9, nth_prime_10, nth_prime_11]
  decide

/-! ## Settled questions -/

/-- Exact Mathlib/FormalConjectures statement of `OeisA251758.conjecture`:
the least `x ≥ 2` with `a(x) = 8` is `kthPrimorial 12 / kthPrimorial (primeCounting' 8)`. -/
def LeastPreimageEightPrimorialQuotient : Prop :=
  IsLeast {x : ℕ | 2 ≤ x ∧ adjacentDivisorRatio x = 8}
    (kthPrimorial 12 / kthPrimorial (Nat.primeCounting' 8))

theorem leastPreimageEightPrimorialQuotient_proved : LeastPreimageEightPrimorialQuotient := by
  rw [LeastPreimageEightPrimorialQuotient, kthPrimorial_12_div_primeCounting'_8]
  exact ⟨least_preimage_8.1, fun x hx => least_preimage_8.2 x hx⟩

/-- Concrete numerical form of `OeisA251758.conjecture`: least `x ≥ 2` with `a(x) = 8` is
`35336848261 = 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37`. -/
def LeastPreimageEight : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 8) 35336848261

theorem leastPreimage8_proved : LeastPreimageEight :=
  least_preimage_8

/-- Every prime `p` is the least `x ≥ 2` with `adjacentDivisorRatio x = p`. -/
def LeastPreimagePrime : Prop :=
  ∀ p, IsPrime p → IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = p) p

theorem leastPreimagePrime_proved : LeastPreimagePrime :=
  fun _ hp => least_preimage_prime hp

/-- For every prime `p ≥ 5`, `p ^ 2` is the least `x ≥ 2` with `adjacentDivisorRatio x = p - 1`. -/
def LeastPreimagePrimePred : Prop :=
  ∀ p, IsPrime p → 5 ≤ p → IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = p - 1) (p ^ 2)

theorem leastPreimagePrimePred_proved : LeastPreimagePrimePred :=
  fun _ hp hp5 => least_preimage_prime_pred hp hp5

def LeastPreimageNine : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 9) 2431

theorem leastPreimage9_proved : LeastPreimageNine :=
  least_preimage_9

def LeastPreimageFourteen : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 14) 6678671

theorem leastPreimage14_proved : LeastPreimageFourteen :=
  least_preimage_14

def LeastPreimageFifteen : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 15) 7429

theorem leastPreimage15_proved : LeastPreimageFifteen :=
  least_preimage_15

def LeastPreimageTwenty : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 20) 31367009

theorem leastPreimage20_proved : LeastPreimageTwenty :=
  least_preimage_20

def LeastPreimageTwentyOne : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 21) 20677

theorem leastPreimage21_proved : LeastPreimageTwentyOne :=
  least_preimage_21

def LeastPreimageTwentyFive : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 25) 146078888479

theorem leastPreimage25_proved : LeastPreimageTwentyFive :=
  least_preimage_25

def LeastPreimageTwentySix : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 26) 1363783

theorem leastPreimage26_proved : LeastPreimageTwentySix :=
  least_preimage_26

def LeastPreimageTwentySeven : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 27) 33263

theorem leastPreimage27_proved : LeastPreimageTwentySeven :=
  least_preimage_27

def LeastPreimageTwentyFour : Prop :=
  IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = 24) 14422893781144475428099

theorem leastPreimage24_proved : LeastPreimageTwentyFour :=
  least_preimage_24

/-- `m = 24` is attained by `14422893781144475428099 = 29 * 31 * ... * 79` (settling the earlier
open question and completing every `m ∈ {1..29}`). -/
def TwentyFourAttained : Prop :=
  ∃ x, 2 ≤ x ∧ adjacentDivisorRatio x = 24

theorem value24Attained_proved : TwentyFourAttained :=
  ⟨14422893781144475428099, least_preimage_24.1⟩

/-! ## Open next questions in the vein -/

/-- Every positive integer is attained by `adjacentDivisorRatio` on `x ≥ 2`. -/
def AdjacentDivisorRatioSurjective : Prop :=
  ∀ m, 1 ≤ m → ∃ x, 2 ≤ x ∧ adjacentDivisorRatio x = m

/-- Outside `m = 1` (`4 = 2^2`) and `m = p - 1` for primes `p ≥ 5` (`p^2`), is every least
preimage under `adjacentDivisorRatio` squarefree? -/
def SquarefreeLeastPreimageAwayFromPrimePred : Prop :=
  ∀ m n, m ≠ 1 → ¬ IsPrime (m + 1) →
    IsLeastNat (fun x => 2 ≤ x ∧ adjacentDivisorRatio x = m) n →
    ∀ p, IsPrime p → ¬ (p ^ 2 ∣ n)

end TruthMines.AdjacentDivisors
