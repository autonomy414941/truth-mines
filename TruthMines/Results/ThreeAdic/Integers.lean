module

public import TruthMines.Results.ThreeAdic.Certificates
public import TruthMines.Results.ThreeAdic.Units

/-!
# An integral height bound strictly above (log 3)/4

Use the first certificate unless its residual polynomial vanishes.
The second then applies, by the parity identity. The factors shared by
both certificates give just the elementary exceptional cases.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ThreeAdic

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Real TruthMines.Results.ThreeAdic.Dense

private lemma lower_from_test {s : List ℤ} {x : A} (hp : x ∈ totallyPadic three)
    (hi : IsIntegral ℤ x) (hn : atPoint (x^2) s ≠ 0) {m d : ℕ}
    (ht : test s m d)
    (hs : s.length = d+1 ∧ 0 < mass s ∧ 3^(2*d+1) * mass s ^ 4 ≤ 3^(4*m))
    (hd : d ≤ 200) : 401 * log 3 / 1600 ≤ height x := by
  have h := height_lower hi hs.2.1 d hs.1 m hn fun σ ↦ by
    obtain ⟨z,hz⟩ := integral_image hp hi σ
    rw [map_atPoint, map_pow, ← hz, ← map_pow, ← map_atPoint, norm_includeInt]
    exact disk ht hs.1 z
  have hm := hs.2.1
  have hc : (3:ℝ)^(2*d+1) * (mass s:ℝ)^4 ≤ 3^(4*m) := by exact_mod_cast hs.2.2
  have hl := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hl
  push_cast at hl
  have hp3 : 0 < log 3 := log_pos (by norm_num)
  have he : log 3 ≤ d * (8 * height x - 2 * log 3) := by linarith
  have hu : 0 ≤ 8 * height x - 2 * log 3 :=
    nonneg_of_mul_nonneg_right (hp3.le.trans he) (by
      by_contra! h
      have hh : (d:ℝ) = 0 := le_antisymm h (by positivity)
      rw [hh,zero_mul] at he
      linarith)
  have hv := he.trans (mul_le_mul_of_nonneg_right
    (show (d:ℝ) ≤ 200 by exact_mod_cast hd) hu)
  linarith

private lemma auxiliary_ne {x : A} (hi : IsIntegral ℤ x) (hnt : Nontorsion x)
    (he : x^2 ≠ -2) {s : List ℤ} (hs : atPoint (x^2) s ≠ 0) (a b c d : ℕ) :
    atPoint (x^2) (auxiliary a b c d s) ≠ 0 := by
  have h1 : (1:A) + x^2 * -1 ≠ 0 := by
    rw [mul_neg_one, ← sub_eq_add_neg, ne_eq, sub_eq_zero]
    exact (hnt.2 2 (by decide)).symm
  have h2 : (1:A) + x^2 * 2 ≠ 0 := by rw [mul_comm]; exact not_half hi
  have h3 : (2:A) + x^2 ≠ 0 := by
    rw [add_comm]
    exact fun h ↦ he (eq_neg_of_add_eq_zero_left h)
  rw [auxiliary, atPoint_times, atPoint_factors, atPoint_factors, atPoint_factors,
    atPoint_factors]
  simp only [factors, atPoint, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
    mul_zero, add_zero, zero_add, mul_one]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hnt.1))
    (mul_ne_zero (pow_ne_zero _ h1) (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)))) hs

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 800 in
theorem integral_lower {x : A} (hp : x ∈ totallyPadic three) (hi : IsIntegral ℤ x)
    (hnt : Nontorsion x) : 401 * log 3 / 1600 ≤ height x := by
  by_cases he : x^2 = -2
  · rw [neg_two_height he]
    have h := log_le_log (by norm_num : (0:ℝ) < 3^3)
      (by norm_num : (3:ℝ)^3 ≤ 2^5)
    rw [log_pow, log_pow] at h
    norm_num at h
    linarith [log_pos (by norm_num : (1:ℝ) < 2)]
  rcases residual_ne (hi.pow 2) with h | h
  · exact lower_from_test (s := cert1) (m := 91) (d := 109) hp hi
      (auxiliary_ne hi hnt he h 32 23 7 6) cert1_test cert1_size (by decide)
  · exact lower_from_test (s := cert2) (m := 157) (d := 186) hp hi
      (auxiliary_ne hi hnt he h 47 38 9 9) cert2_test cert2_size (by decide)

end TruthMines.Results.ThreeAdic
