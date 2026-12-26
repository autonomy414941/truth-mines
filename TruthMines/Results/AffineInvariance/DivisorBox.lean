module

public import TruthMines.Results.AffineInvariance.Weights
public import Mathlib.NumberTheory.Divisors

/-! # The multiplicative part of the construction

Use all divisors of lcm(1,…,K)^t. The fraction not divisible by a is
subadditive under multiplication of a. A prime q costs at most the reciprocal
of the length of the q-coordinate, which is at most 2 log q / (t log K).
-/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset Real

variable {Q K t q : ℕ}

def missing (Q a : ℕ) := Q.divisors.filter fun m => ¬a ∣ m

lemma missing_mul (Q a b : ℕ) :
    (missing Q (a * b)).card ≤ (missing Q a).card + (missing Q b).card := by
  have he : missing Q (a * b) ⊆ missing Q a ∪ (missing Q b).image (a * ·) := by
    intro m hm
    obtain ⟨hm, hn⟩ := mem_filter.mp hm
    by_cases h : a ∣ m
    · obtain ⟨r, rfl⟩ := h
      refine mem_union_right _ (mem_image.mpr ⟨r, mem_filter.mpr ⟨?_, ?_⟩, rfl⟩)
      · exact Nat.mem_divisors.mpr ⟨(dvd_mul_left r a).trans (Nat.dvd_of_mem_divisors hm),
          Nat.ne_zero_of_mem_divisors hm⟩
      · exact fun hb => hn (mul_dvd_mul_left a hb)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, h⟩)
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- Each divisor missing q has an entire column of distinct divisors above
it. Different columns have no overlap. -/
lemma missing_prime (hq : q.Prime) (hd : q ^ t ∣ Q) :
    t * (missing Q q).card ≤ Q.divisors.card := by
  rw [← card_range t, ← card_product]
  apply card_le_card_of_injOn (fun z : ℕ × ℕ => q ^ z.1 * z.2)
  · rintro ⟨i,m⟩ hm
    obtain ⟨hi, h⟩ := mem_product.mp hm
    obtain ⟨hm, hn⟩ := mem_filter.mp h
    have hc := (hq.coprime_iff_not_dvd.mpr hn).pow_left i
    exact Nat.mem_divisors.mpr ⟨hc.mul_dvd_of_dvd_of_dvd
      ((pow_dvd_pow q (mem_range.mp hi).le).trans hd) (Nat.dvd_of_mem_divisors hm),
      Nat.ne_zero_of_mem_divisors hm⟩
  · have hf (i m : ℕ) (h : m ∈ missing Q q) : (q ^ i * m).factorization q = i := by
      obtain ⟨hm, hn⟩ := mem_filter.mp h
      rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (Nat.pos_of_mem_divisors hm).ne',
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, add_zero,
        hq.factorization_pow, Finsupp.single_eq_same]
    rintro ⟨i,m⟩ hm ⟨j,n⟩ hn he
    change q ^ i * m = q ^ j * n at he
    have hij := congrArg (fun z : ℕ => z.factorization q) he
    rw [hf i m (mem_product.mp hm).2, hf j n (mem_product.mp hn).2] at hij
    subst j
    rw [Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos i) he]

lemma log_le_twice (hq : q.Prime) (hk : q ≤ K) :
    log K ≤ 2 * Nat.log q K * log q := by
  have hK := hq.pos.trans_le hk
  have h := log_le_log (by exact_mod_cast hK : (0 : ℝ) < K)
    (show (K : ℝ) ≤ ((q ^ (Nat.log q K).succ : ℕ) : ℝ) by
      exact_mod_cast (Nat.lt_pow_succ_log_self hq.one_lt K).le)
  rw [Nat.cast_pow, log_pow, Nat.cast_succ] at h
  have he : (1 : ℝ) ≤ Nat.log q K := by exact_mod_cast Nat.log_pos hq.one_lt hk
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith)
    (log_nonneg (by exact_mod_cast hq.one_le)))

lemma missing_weight (K t a : ℕ) (ha : 0 < a) (hk : a ≤ K) :
    t * log K * (missing (Nat.lcmUpto K ^ t) a).card ≤
      2 * log a * ((Nat.lcmUpto K ^ t).divisors.card : ℝ) := by
  let Q := Nat.lcmUpto K ^ t
  induction a using Nat.recOnMul with
  | zero => omega
  | one => simp [missing]
  | prime q hq =>
    have hd : q ^ (t * Nat.log q K) ∣ Q := by
      rw [mul_comm, pow_mul]
      apply pow_dvd_pow_of_dvd
      obtain ⟨hl,hu⟩ := prime_power_range (Nat.mem_primesLE.mpr ⟨hk,hq⟩)
      exact dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega,hu⟩)
    have hc : (t : ℝ) * Nat.log q K * (missing Q q).card ≤ Q.divisors.card := by
      exact_mod_cast missing_prime hq hd
    have hlog := prime_log_nonneg (Nat.mem_primesLE.mpr ⟨hk,hq⟩)
    calc
      _ ≤ (t : ℝ) * (2 * Nat.log q K * log q) * (missing Q q).card :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_le_twice hq hk)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = 2 * log q * (t * Nat.log q K * ((missing Q q).card : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  | mul a b iha ihb =>
    have ha' : 0 < a := Nat.pos_of_ne_zero (fun he => by simp [he] at ha)
    have hb' : 0 < b := Nat.pos_of_ne_zero (fun he => by simp [he] at ha)
    have hlog := log_nonneg (show (1 : ℝ) ≤ K by exact_mod_cast ha.trans_le hk)
    have he : ((missing Q (a * b)).card : ℝ) ≤ (missing Q a).card + (missing Q b).card := by
      exact_mod_cast missing_mul Q a b
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_left he (show 0 ≤ (t : ℝ) * log K by positivity)).trans ?_
    rw [mul_add, mul_add, add_mul]
    exact add_le_add (iha ha' ((Nat.le_mul_of_pos_right _ hb').trans hk))
      (ihb hb' ((Nat.le_mul_of_pos_left _ ha').trans hk))

lemma missing_bound (t : ℕ) (hK : 2 ≤ K) {a : ℕ} (ha : 0 < a) (hk : a ≤ K) :
    t * (missing (Nat.lcmUpto K ^ t) a).card ≤ 2 * (Nat.lcmUpto K ^ t).divisors.card := by
  apply Nat.cast_le (α := ℝ) |>.mp
  have hl := log_pos (show (1 : ℝ) < K by exact_mod_cast hK)
  apply le_of_mul_le_mul_left _ hl
  push_cast
  have he := log_le_log (by exact_mod_cast ha : (0 : ℝ) < a) (by exact_mod_cast hk : (a : ℝ) ≤ K)
  linarith [missing_weight K t a ha hk,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (Nat.lcmUpto K ^ t).divisors.card)]

end TruthMines.Results.AffineInvariance
