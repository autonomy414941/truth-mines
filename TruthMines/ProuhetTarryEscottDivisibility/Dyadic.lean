module

public import TruthMines.ProuhetTarryEscottDivisibility.Thresholds

/-!
# Three extra factors of two at every size from eleven onwards

At sizes eleven and twelve, discrepancies modulo eight are multiples of four.
The discrepancy on a pair of classes two apart is a multiple of eight.
Consequently any failure of matching modulo eight already forces a divisor
of 2^12 by translating the products. Larger sizes use single classes.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscottDivisibility

open Finset Function fwdDiff

variable {n k : ℕ} {a b : Fin n → ℤ}

private def pair (r x : ℤ) : ℤ := hit 8 r x + hit 8 r (x - 2)

private lemma pair_periodic (r : ℤ) : Periodic (pair r) 8 := by
  intro x
  have h : Periodic (hit 8 r) 8 := hit_periodic 8 r
  simp only [pair, h x, add_sub_right_comm x 8 2, h (x - 2)]

private lemma pair_even (r x : ℤ) : (2 : ℤ) ∣ mixed 4 2 (pair r) x := by
  have hp : hit 8 r (x + 6) = hit 8 r (x - 2) := by
    rw [show x + 6 = x - 2 + ↑(8 : ℕ) by omega]
    exact hit_periodic 8 r (x - 2)
  refine ⟨hit 8 r (x+4) - hit 8 r x - (pair r (x+5) - pair r (x+1)), ?_⟩
  simp only [mixed, iterate_succ_apply', iterate_zero_apply, fwdDiff, pair]
  ring_nf at hp ⊢
  rw [hp]
  ring

/-- A correlation between discrepancies two classes apart. -/
theorem Moments.paired_gap (hm : Moments a b) (hb : Balanced a b 4) (hn : 10 < n) (r : ℤ) :
    (8 : ℤ) ∣ gap a b (hit 8 r) + gap a b (hit 8 (r+2)) := by
  have he : gap a b (hit 8 r) + gap a b (hit 8 (r+2)) = gap a b (pair r) := by
    have hs (x : ℤ) : hit 8 (r+2) x = hit 8 r (x-2) := by
      simp only [hit, show x - (r+2) = x - 2 - r by ring]
    simp only [gap, pair, sum_add_distrib, hs]
    ring
  rw [he]
  apply hm.dvd_gap hb (by decide) hn
  intro x
  obtain ⟨g, hg, he⟩ := peel_period (p := 2) (pair_periodic r) (pair_even r) 8
  rw [show 10 = 8 + 2 by decide, he, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  exact mul_dvd_mul_left (2 : ℤ) (prime_power_difference Nat.prime_two 2 2 g hg x)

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
theorem Moments.mismatch_eight (hm : Moments a b) (hb : Balanced a b 4)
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
theorem Moments.eight_factorial {a b : Fin (k+1) → ℤ} (hm : Moments a b) (hk : 10 ≤ k) :
    (8 : ℤ) * k.factorial ∣ constant a b := by
  by_cases hl : 12 ≤ k
  · exact hm.prime_power_threshold (s := 2) Nat.prime_two (by omega) (by decide)
      (by norm_num; omega)
  have hb : Balanced a b 4 :=
    hm.balanced_pow (s := 1) (m := 5) Nat.prime_two (by norm_num; omega)
      (by norm_num; omega)
  by_cases he : ∀ r, gap a b (hit 8 r) = 0
  · exact hm.factorial_mul_dvd (balanced_of_gap_hit (by decide) he) (by decide)
  obtain ⟨r, hr⟩ := not_forall.mp he
  have hd := hm.mismatch_eight hb (by omega) r hr
  rw [show (8 : ℤ) = (↑(2 : ℕ) : ℤ) * ↑(4 : ℕ) by decide, mul_assoc]
  apply raise_divisor Nat.prime_two (hm.factorial_mul_dvd hb (by decide)) _ hd
  interval_cases k <;> decide +kernel

end TruthMines.ProuhetTarryEscottDivisibility
