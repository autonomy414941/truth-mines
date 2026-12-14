import TruthMines.PolynomialPowerFree.Periodic

/-!
# Comparing two prefixes of a single fibre

For a short period, charge the root count to actual observations in the
longer interval, including the possible polynomial zeros. For a long
period, charge the two counts directly to the longer count.
-/

open Finset Polynomial Real
noncomputable section
namespace PolynomialPowerFree

variable {F : ℤ[X]} {N H m : ℕ}

lemma prefix_monotone (F : ℤ[X]) (h : N ≤ H) (m : ℕ) :
    actual F 2 N m ≤ actual F 2 H m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => hit_nonneg ..

lemma prefix_short (hf : F ≠ 0) (hn : N ≤ H) (hh : 0 < H) (hm : 0 < m)
    (h : (m : ℝ) ≤ √H) :
    √H * |actual F 2 N m - (N / (H : ℝ)) * actual F 2 H m| ≤
      4 * (m : ℝ) * actual F 2 H m + 6 * √H * F.natDegree := by
  have hh' : (0 : ℝ) < H := by exact_mod_cast hh
  have hq : m ^ 2 ≤ H := by
    have := (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans_eq (sq_sqrt hh'.le)
    exact_mod_cast this
  have hr : (N : ℝ) / H ≤ 1 := (div_le_one hh').mpr (by exact_mod_cast hn)
  have he : |actual F 2 N m - (N / (H : ℝ)) * actual F 2 H m| ≤
      2 * (rho F (m^2) + F.natDegree) := by
    refine (abs_sub_le _ (N * frequency F 2 m) _).trans ?_
    have heq : (N : ℝ) * frequency F 2 m - (N / (H : ℝ)) * actual F 2 H m =
        (N / (H : ℝ)) * ((H : ℝ) * frequency F 2 m - actual F 2 H m) := by field_simp
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)/H), abs_sub_comm
      ((H : ℝ) * frequency F 2 m), two_mul]
    exact add_le_add (small_error hf 2 N hm) ((mul_le_of_le_one_left
      (abs_nonneg _) hr).trans (small_error hf 2 H hm))
  have hs : √H * rho F (m^2) ≤ 2 * (m : ℝ) * (actual F 2 H m + F.natDegree) := by
    apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos hh')
    rw [← mul_assoc, mul_self_sqrt hh'.le]
    apply (relative F (pow_pos hm 2) hq).trans
    rw [Nat.cast_pow]
    calc
      _ ≤ 2 * (m : ℝ)^2 * (actual F 2 H m + F.natDegree) :=
        mul_le_mul_of_nonneg_left (raw_compare hf 2 H m).2 (by positivity)
      _ = (m : ℝ) * (2 * m * (actual F 2 H m + F.natDegree)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by have := actual_nonneg F 2 H m; positivity)
  linarith only [mul_le_mul_of_nonneg_left he (sqrt_nonneg (H : ℝ)), hs,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) F.natDegree)]

theorem prefix_error (hf : F ≠ 0) (hn : N ≤ H) (hh : 0 < H) (hm : 0 < m) :
    √H * |actual F 2 N m - (N / (H : ℝ)) * actual F 2 H m| ≤
      4 * (min (m : ℝ) (H : ℝ) * actual F 2 H m) +
        if (m : ℝ) ≤ √H then 6 * √H * F.natDegree else 0 := by
  have hB : √H ≤ (H : ℝ) := sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hh))
  by_cases h : (m : ℝ) ≤ √H
  · rw [ite_eq_left h, min_eq_left (h.trans hB), ← mul_assoc]
    exact prefix_short hf hn hh hm h
  rw [ite_eq_right h, add_zero]
  have hr : (N : ℝ) / H ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
  have ha := actual_nonneg F 2 H m
  have he := abs_sub_le_of_le_of_le (actual_nonneg F 2 N m) (prefix_monotone F hn m)
    (show 0 ≤ (N / (H : ℝ)) * actual F 2 H m by positivity)
    (mul_le_of_le_one_left ha hr)
  rw [sub_zero] at he
  refine (mul_le_mul (le_min (le_of_not_ge h) hB) he (abs_nonneg _) (by positivity)).trans ?_
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end PolynomialPowerFree
