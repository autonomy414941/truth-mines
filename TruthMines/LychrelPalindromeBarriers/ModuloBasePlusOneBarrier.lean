import TruthMines.LychrelPalindromeBarriers.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Modulo `(b + 1)` Alternating-Digit Invariants and Base-10 Method Barriers

Establishes the exact `(b + 1)`-modular structure of `digitReverse` and `reverseAdd`
over arbitrary bases `b ≥ 2`:
1. `fromDigitsLSB_cast_zmod`: `fromDigitsLSB b ds ≡ altSumZMod b ds (mod b + 1)`.
2. `even_palindrome_dvd_base_add_one`: every base-`b` palindrome with even digit count
   is divisible by `b + 1`.
3. `reverseAdd_even_len_dvd`: if `n` has even digit count in base `b`, then
   `(b + 1) ∣ reverseAdd b n`.
4. `reverseAdd_odd_len_dvd_iff`: if `n` has odd digit count and `Odd (b + 1)` (e.g. `b = 10`),
   then `(b + 1) ∣ reverseAdd b n ↔ (b + 1) ∣ n`.
5. `two_digit_no_carry_palindrome`: any 2-digit base-10 number without carry (`d₀ + d₁ < 10`)
   terminates in 1 step at a palindrome (multiple of `11`).
-/

namespace TruthMines.LychrelPalindromeBarriers

/-- Alternating sum `d₀ - d₁ + d₂ - d₃ + ...` in `ZMod (b + 1)`. -/
def altSumZMod (b : ℕ) : List ℕ → ZMod (b + 1)
  | [] => 0
  | d :: ds => (d : ZMod (b + 1)) - altSumZMod b ds

theorem base_cast_zmod (b : ℕ) : (b : ZMod (b + 1)) = -1 := by
  have h : ((b + 1 : ℕ) : ZMod (b + 1)) = 0 := ZMod.natCast_self (b + 1)
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

theorem fromDigitsLSB_cast_zmod (b : ℕ) (ds : List ℕ) :
    (fromDigitsLSB b ds : ZMod (b + 1)) = altSumZMod b ds := by
  induction ds with
  | nil => simp [fromDigitsLSB, altSumZMod]
  | cons d ds ih =>
      simp only [fromDigitsLSB, altSumZMod]
      push_cast
      rw [base_cast_zmod, ih]
      ring

theorem altSumZMod_append (b : ℕ) (xs ys : List ℕ) :
    altSumZMod b (xs ++ ys) =
      altSumZMod b xs + (-1 : ZMod (b + 1)) ^ xs.length * altSumZMod b ys := by
  induction xs with
  | nil => simp [altSumZMod]
  | cons x xs ih =>
      simp only [List.cons_append, altSumZMod, List.length_cons, pow_succ', ih]
      ring

theorem altSumZMod_reverse (b : ℕ) (ds : List ℕ) :
    altSumZMod b ds.reverse = (-1 : ZMod (b + 1)) ^ (ds.length - 1) * altSumZMod b ds := by
  induction ds with
  | nil => simp [altSumZMod]
  | cons d ds ih =>
      cases ds with
      | nil => simp [altSumZMod]
      | cons d2 ds2 =>
          rw [List.reverse_cons, altSumZMod_append, List.length_reverse, ih]
          simp only [List.length_cons, Nat.add_sub_cancel, altSumZMod, sub_zero]
          rw [pow_succ']
          ring_nf

theorem dvd_base_add_one_iff_zmod (b n : ℕ) :
    b + 1 ∣ n ↔ (n : ZMod (b + 1)) = 0 :=
  (ZMod.natCast_eq_zero_iff n (b + 1)).symm

private theorem list_eq_take_append_reverse_of_pal {α : Type*} (ds : List α)
    (hpal : ds.reverse = ds) (m : ℕ) (hlen : ds.length = 2 * m) :
    ds = ds.take m ++ (ds.take m).reverse := by
  have hdrop : ds.drop m = (ds.take m).reverse := by
    have h1 : (ds.take m).reverse = ds.reverse.drop (ds.length - m) := by
      rw [List.reverse_take]
    rw [hpal, show ds.length - m = m by omega] at h1
    exact h1.symm
  conv_lhs => rw [← List.take_append_drop m ds, hdrop]

/-- Every base-`b` palindrome with even digit count is divisible by `b + 1`. -/
theorem even_palindrome_dvd_base_add_one (b n : ℕ)
    (hpal : IsPalindrome b n) (heven : Even (Nat.digits b n).length) :
    b + 1 ∣ n := by
  rw [dvd_base_add_one_iff_zmod]
  have h1 : (n : ZMod (b + 1)) = altSumZMod b (Nat.digits b n) := by
    conv_lhs => rw [← Nat.ofDigits_digits b n, ← fromDigitsLSB_eq_ofDigits]
    exact fromDigitsLSB_cast_zmod b (Nat.digits b n)
  rw [h1]
  rcases heven with ⟨m, hm⟩
  have hm2 : (Nat.digits b n).length = 2 * m := by omega
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hnil : Nat.digits b n = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, altSumZMod]
  · have hsplit := list_eq_take_append_reverse_of_pal (Nat.digits b n) hpal m hm2
    have htake_len : ((Nat.digits b n).take m).length = m :=
      List.length_take_of_le (by omega)
    conv_lhs => rw [hsplit]
    rw [altSumZMod_append, altSumZMod_reverse, htake_len]
    have hexp : (-1 : ZMod (b + 1)) ^ m * (-1 : ZMod (b + 1)) ^ (m - 1) = -1 := by
      rw [← pow_add]
      have hodd : m + (m - 1) = 2 * (m - 1) + 1 := by omega
      rw [hodd, pow_succ, pow_mul]
      norm_num
    rw [← mul_assoc, hexp]
    ring

theorem digitReverse_cast_zmod (b n : ℕ) :
    (digitReverse b n : ZMod (b + 1)) =
      (-1 : ZMod (b + 1)) ^ ((Nat.digits b n).length - 1) * (n : ZMod (b + 1)) := by
  have h1 : (n : ZMod (b + 1)) = altSumZMod b (Nat.digits b n) := by
    conv_lhs => rw [← Nat.ofDigits_digits b n, ← fromDigitsLSB_eq_ofDigits]
    exact fromDigitsLSB_cast_zmod b (Nat.digits b n)
  unfold digitReverse
  rw [← fromDigitsLSB_eq_ofDigits, fromDigitsLSB_cast_zmod, altSumZMod_reverse, ← h1]

/-- If `n` has even digit count in base `b`, then `(b + 1) ∣ reverseAdd b n`. -/
theorem reverseAdd_even_len_dvd (b n : ℕ) (heven : Even (Nat.digits b n).length) :
    b + 1 ∣ reverseAdd b n := by
  rw [dvd_base_add_one_iff_zmod, reverseAdd]
  push_cast
  rw [digitReverse_cast_zmod]
  rcases heven with ⟨m, hm⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hnil : Nat.digits b n = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hn0 : n = 0 := by
      rw [← Nat.ofDigits_digits b n, hnil]; rfl
    simp [hn0]
  · have hodd : (Nat.digits b n).length - 1 = 2 * (m - 1) + 1 := by omega
    rw [hodd, pow_succ, pow_mul]
    norm_num

/-- If `n` has odd digit count and `Odd (b + 1)` (e.g. `b = 10`), then
`(b + 1) ∣ reverseAdd b n ↔ (b + 1) ∣ n`. -/
theorem reverseAdd_odd_len_dvd_iff (b n : ℕ)
    (hodd_len : Odd (Nat.digits b n).length) (hodd_mod : Odd (b + 1)) :
    b + 1 ∣ reverseAdd b n ↔ b + 1 ∣ n := by
  rw [dvd_base_add_one_iff_zmod, dvd_base_add_one_iff_zmod, reverseAdd]
  push_cast
  rw [digitReverse_cast_zmod]
  rcases hodd_len with ⟨m, hm⟩
  have heven_sub : (Nat.digits b n).length - 1 = 2 * m := by omega
  rw [heven_sub, pow_mul]
  norm_num
  constructor
  · intro hsum
    have h2n : b + 1 ∣ 2 * n := by
      rw [dvd_base_add_one_iff_zmod]
      push_cast
      rw [two_mul]
      exact hsum
    exact (dvd_base_add_one_iff_zmod b n).mp
      (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp (Nat.coprime_two_left.mpr hodd_mod)) h2n)
  · intro hn
    rw [hn]
    ring

/-- Any 2-digit base-10 number without carry (`n / 10 + n % 10 < 10`) yields a
2-digit palindrome (multiple of `11`) in 1 reverse-and-add step. -/
theorem two_digit_no_carry_palindrome (n : ℕ) (hlo : 10 ≤ n) (hhi : n < 100)
    (hnocarry : n / 10 + n % 10 < 10) :
    IsPalindrome 10 (reverseAdd 10 n) := by
  have hrev : digitReverse 10 n = 10 * (n % 10) + n / 10 := by
    unfold digitReverse
    have hdig : Nat.digits 10 n = [n % 10, n / 10] := by
      rw [Nat.digits_def' (by omega) (by omega)]
      simp only [List.cons.injEq, true_and]
      rw [Nat.digits_of_lt 10 (n / 10) (by omega) (by omega)]
    rw [hdig]
    simp [Nat.ofDigits]
    ring
  have hval : reverseAdd 10 n = 11 * (n / 10 + n % 10) := by
    unfold reverseAdd
    rw [hrev]
    omega
  rw [hval]
  set d := n / 10 + n % 10
  have hd_pos : d ≠ 0 := by omega
  have hd_lt : d < 10 := hnocarry
  unfold IsPalindrome
  have hdig2 : Nat.digits 10 (11 * d) = [d, d] := by
    rw [Nat.digits_def' (by omega) (by omega)]
    have hmod : (11 * d) % 10 = d := by omega
    have hdiv : (11 * d) / 10 = d := by omega
    rw [hmod, hdiv, Nat.digits_of_lt 10 d hd_pos hd_lt]
  rw [hdig2]
  rfl

end TruthMines.LychrelPalindromeBarriers
