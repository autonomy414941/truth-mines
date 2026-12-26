module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.Thresholds

/-!
# Three extra factors of two at every size from eleven onwards

At sizes eleven and twelve, discrepancies modulo eight are multiples of four.
The discrepancy on a pair of classes two apart is a multiple of eight.
Consequently any failure of matching modulo eight already forces a divisor
of 2^12 by translating the products.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

open Finset Function fwdDiff

variable {n k : ℕ} {a b : Fin n → ℤ}

/-- A correlation between discrepancies two classes apart. -/
theorem Moments.paired_gap (hm : Moments a b) (hb : Balanced a b 4) (hn : 10 < n) (r : ℤ) :
    (8 : ℤ) ∣ gap a b (hit 8 r) + gap a b (hit 8 (r+2)) := by
  have he := gap_pairTest_hit a b 1 8 r
  norm_num only [pow_one, Nat.cast_ofNat] at he
  rw [← he]
  apply hm.dvd_gap hb (by decide) hn
  exact pair_difference (s := 1) (hit_periodic _ r)

private lemma paired_product (a : Fin n → ℤ) (r : ℤ)
    (hr : 4 ≤ count a 4 r) (hs : 4 ≤ count a 4 (r+2)) :
    (2 : ℤ) ^ 12 ∣ ∏ i, (a i - r) := by
  have he : (2 : ℤ)^12 ∣ (4 : ℤ) ^ count a 4 r * 2 ^ count a 4 (r+2) :=
    mul_dvd_mul (pow_dvd_pow (4 : ℤ) hr) (pow_dvd_pow (2 : ℤ) hs)
  apply he.trans
  unfold count
  rw [← prod_const, ← prod_const, prod_filter, prod_filter, ← prod_mul_distrib]
  apply prod_dvd_prod_of_dvd
  intro i _
  split_ifs <;> omega

/-- Mismatch modulo eight forces more divisibility than is needed at size eleven. -/
theorem Moments.mismatch_8 (hm : Moments a b) (hb : Balanced a b 4)
    (hn : 10 < n) (r : ℤ) (hr : gap a b (hit 8 r) ≠ 0) :
    (2 : ℤ)^12 ∣ constant a b := by
  have hd (x : ℤ) : (4 : ℤ) ∣ gap a b (hit 8 x) :=
    hm.prime_power_gap (s := 2) (m := 2) Nat.prime_two hb (by norm_num; omega)
      (hit_periodic _ x)
  by_cases he : (8 : ℤ) ∣ gap a b (hit 8 r)
  · have hc : 8 ≤ count a 4 r := hb.count_of_gap (by decide) he hr
    exact (show (2 : ℤ)^12 ∣ (4 : ℤ)^8 by decide).trans (hm.concentration (by omega) hb hc)
  have hs : gap a b (hit 8 (r+2)) ≠ 0 := by
    intro hz
    have ht := hm.paired_gap hb hn r
    rw [hz, add_zero] at ht
    exact he ht
  have h₁ : 4 ≤ count a 4 r := hb.count_of_gap (by decide) (hd r) hr
  have h₂ : 4 ≤ count a 4 (r+2) := hb.count_of_gap (by decide) (hd _) hs
  rw [← hm.translate (by omega) r, constant]
  exact dvd_sub (paired_product a r h₁ h₂)
    (paired_product b r (by rwa [← hb.count_eq]) (by rwa [← hb.count_eq]))

/-- All integer lists of size k+1 with equal moments through k, with no
symmetry or distinctness condition. -/
theorem Moments.mul_8_factorial_dvd {a b : Fin (k+1) → ℤ} (hm : Moments a b) (hk : 10 ≤ k) :
    (8 : ℤ) * k.factorial ∣ constant a b := by
  exact hm.threshold_factorial (t := 3) Nat.prime_two hk

end TruthMines.Results.ProuhetTarryEscottDivisibility
