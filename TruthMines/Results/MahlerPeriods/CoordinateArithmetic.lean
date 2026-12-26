module

public import TruthMines.Results.MahlerPeriods.Coordinates
import Mathlib.Tactic.Linarith

/-!
# Arithmetic on rational coordinates of exponential height
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Controlled

open Filter

variable {u v : ℕ → ℚ}

theorem of_int {p : ℕ → ℤ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ᶠ n in atTop, ‖p n‖ ≤ scale B n) : Controlled fun n => (p n : ℚ) := by
  refine ⟨B, hB, p, fun _ => 1, ?_⟩
  filter_upwards [hp] with n hn
  simpa [hn] using scale_mono hB n

theorem const (a : ℚ) : Controlled fun _ => a := by
  refine ⟨1, zero_le_one, fun _ => a.num, fun _ => a.den, ?_⟩
  filter_upwards [eventually_le_scale zero_lt_one ‖a.num‖,
    eventually_le_scale zero_lt_one ‖(a.den : ℤ)‖] with n hp hd
  refine ⟨by exact_mod_cast a.den_ne_zero, ?_, hp, hd⟩
  rw [Int.cast_natCast, Rat.den_mul_eq_num]

theorem neg (hu : Controlled u) : Controlled fun n => -u n := by
  obtain ⟨B, hB, p, d, h⟩ := hu
  refine ⟨B, hB, fun n => -p n, d, ?_⟩
  filter_upwards [h] with n hn
  simpa using hn

theorem inv (hu : Controlled u) : Controlled fun n => (u n)⁻¹ := by
  obtain ⟨B, hB, p, d, h⟩ := hu
  refine ⟨B, hB, fun n => if p n = 0 then 0 else d n,
    fun n => if p n = 0 then d n else p n, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨hd, he, hp, hg⟩ := hn
  by_cases h₀ : p n = 0
  · have hv : u n = 0 := (mul_eq_zero.mp (he.symm.trans (by simp [h₀]))).resolve_left
      (by exact_mod_cast hd)
    simp only [h₀, ite_true, hv, inv_zero, Int.cast_zero, mul_zero]
    exact ⟨hd, trivial, by simpa [h₀] using hp, hg⟩
  have hv : u n ≠ 0 := fun h => h₀ (by simpa [h] using he)
  simp only [ite_eq_right h₀]
  exact ⟨h₀, by rw [he, mul_inv_cancel_right₀ hv], hg, hp⟩

theorem mul (hu : Controlled u) (hv : Controlled v) : Controlled fun n => u n * v n := by
  obtain ⟨B, hB, p, d, h⟩ := hu
  obtain ⟨C, hC, q, e, g⟩ := hv
  refine ⟨B+C, add_nonneg hB hC, fun n => p n*q n, fun n => d n*e n, ?_⟩
  filter_upwards [h, g] with n hn gn
  obtain ⟨hd, he, hp, hg⟩ := hn
  obtain ⟨hf, hi, hq, hj⟩ := gn
  rw [Int.cast_mul, Int.cast_mul, he, hi, norm_mul, norm_mul, scale_add]
  exact ⟨mul_ne_zero hd hf, by ring, mul_le_mul hp hq (norm_nonneg _) (scale_pos ..).le,
    mul_le_mul hg hj (norm_nonneg _) (scale_pos ..).le⟩

theorem add (hu : Controlled u) (hv : Controlled v) : Controlled fun n => u n + v n := by
  obtain ⟨B, hB, p, d, h⟩ := hu
  obtain ⟨C, hC, q, e, g⟩ := hv
  refine ⟨B+C+1, by positivity, fun n => p n*e n+d n*q n, fun n => d n*e n, ?_⟩
  filter_upwards [h, g, absorb (lt_add_one (B+C)) 2] with n hn gn hs
  obtain ⟨hd, he, hp, hg⟩ := hn
  obtain ⟨hf, hi, hq, hj⟩ := gn
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, he, hi, norm_mul]
  refine ⟨mul_ne_zero hd hf, by ring, (norm_add_le ..).trans ?_, ?_⟩
  · rw [norm_mul, norm_mul]
    rw [scale_add, two_mul] at hs
    exact (add_le_add (mul_le_mul hp hj (norm_nonneg _) (scale_pos ..).le)
      (mul_le_mul hg hq (norm_nonneg _) (scale_pos ..).le)).trans hs
  · apply le_trans _ (scale_mono (le_add_of_nonneg_right zero_le_one) n)
    rw [scale_add]
    exact mul_le_mul hg hj (norm_nonneg _) (scale_pos ..).le

theorem sub (hu : Controlled u) (hv : Controlled v) : Controlled fun n => u n - v n := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem div (hu : Controlled u) (hv : Controlled v) : Controlled fun n => u n / v n := by
  simpa only [div_eq_mul_inv] using hu.mul hv.inv

theorem square (hu : Controlled u) : Controlled fun n => (u n)^2 := by
  simpa only [sq] using hu.mul hu

end TruthMines.MahlerPeriods.Controlled
