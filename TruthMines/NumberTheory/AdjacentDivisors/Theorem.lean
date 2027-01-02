module

public import TruthMines.NumberTheory.AdjacentDivisors.Statement
import TruthMines.NumberTheory.AdjacentDivisors.Proof.LeastPreimages

/-!
# Proofs for Least Preimages of OEIS A251758 (`adjacentDivisorRatio`)
-/

set_option autoImplicit false

namespace TruthMines.NumberTheory.AdjacentDivisors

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

private theorem kthPrimorial_12_div_primeCounting'_8 :
    kthPrimorial 12 / kthPrimorial (Nat.primeCounting' 8) = 35336848261 := by
  rw [primeCounting'_8, kthPrimorial, kthPrimorial]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero,
    nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_5,
    nth_prime_6, nth_prime_7, nth_prime_8, nth_prime_9, nth_prime_10, nth_prime_11]
  decide

public theorem leastPreimageEightPrimorialQuotient_proved :
    Claim.leastPreimageEightPrimorialQuotient_proved := by
  rw [Claim.leastPreimageEightPrimorialQuotient_proved, LeastPreimageEightPrimorialQuotient,
    kthPrimorial_12_div_primeCounting'_8]
  exact ⟨least_preimage_8.1, fun x hx => least_preimage_8.2 x hx⟩

public theorem leastPreimage8_proved : Claim.leastPreimage8_proved :=
  least_preimage_8

public theorem leastPreimagePrime_proved : Claim.leastPreimagePrime_proved :=
  fun _ hp => least_preimage_prime hp

public theorem leastPreimagePrimePred_proved : Claim.leastPreimagePrimePred_proved :=
  fun _ hp hp5 => least_preimage_prime_pred hp hp5

public theorem leastPreimage9_proved : Claim.leastPreimage9_proved :=
  least_preimage_9

public theorem leastPreimage14_proved : Claim.leastPreimage14_proved :=
  least_preimage_14

public theorem leastPreimage15_proved : Claim.leastPreimage15_proved :=
  least_preimage_15

public theorem leastPreimage20_proved : Claim.leastPreimage20_proved :=
  least_preimage_20

public theorem leastPreimage21_proved : Claim.leastPreimage21_proved :=
  least_preimage_21

public theorem leastPreimage25_proved : Claim.leastPreimage25_proved :=
  least_preimage_25

public theorem leastPreimage26_proved : Claim.leastPreimage26_proved :=
  least_preimage_26

public theorem leastPreimage27_proved : Claim.leastPreimage27_proved :=
  least_preimage_27

public theorem leastPreimage24_proved : Claim.leastPreimage24_proved :=
  least_preimage_24

public theorem value24Attained_proved : Claim.value24Attained_proved :=
  ⟨14422893781144475428099, least_preimage_24.1⟩

end TruthMines.NumberTheory.AdjacentDivisors
