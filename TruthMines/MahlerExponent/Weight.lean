module

public import TruthMines.MahlerCount.First

/-!
# Harmonic weights and multiplication by a contractive series
-/

@[expose] public section

noncomputable section
namespace TruthMines.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries TruthMines.MahlerCount


def mass (n : ℕ) (u : Series) : ℝ := ∑ k ∈ range (n+1), ‖coeff k u‖^2 / (k+1:ℝ)

theorem mass_nonneg (n : ℕ) (u : Series) : 0 ≤ mass n u :=
  sum_nonneg fun _ _ => by positivity

theorem mass_succ (n : ℕ) (u : Series) :
    mass (n+1) u = mass n u + ‖coeff (n+1) u‖^2 / ((n+1:ℕ)+1:ℝ) :=
  sum_range_succ _ _

theorem mass_mono {n d : ℕ} (h : n ≤ d) (u : Series) : mass n u ≤ mass d u :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) fun _ _ _ => by positivity

theorem energy_le (n : ℕ) (u : Series) : energy n u ≤ ((n : ℝ)+1) * mass n u := by
  rw [mass, mul_sum, energy]
  refine sum_le_sum fun k hk => ?_
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  gcongr

theorem mass_mul {b : Series} (hb : Contractive b) (d : ℕ) (v : Series) :
    mass d (b*v) ≤ mass d v := by
  suffices mass d (b*v) - energy d (b*v) / (d+1:ℝ) ≤
      mass d v - energy d v / (d+1:ℝ) by
    linarith [div_le_div_of_nonneg_right (hb d v) (show (0:ℝ) ≤ d+1 by positivity)]
  induction d with
  | zero => simp [energy, mass]
  | succ d ih =>
    rw [mass_succ, mass_succ, show energy (d+1) (b*v) =
        energy d (b*v) + ‖coeff (d+1) (b*v)‖^2 from sum_range_succ _ _,
      show energy (d+1) v = energy d v + ‖coeff (d+1) v‖^2 from sum_range_succ _ _,
      add_div, add_div]
    have h := mul_le_mul_of_nonneg_right (hb d v)
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity : (0:ℝ)<d+1)
        (show (d:ℝ)+1 ≤ ↑(d+1:ℕ)+1 by push_cast; linarith)))
    simp only [mul_sub, ← mul_div_assoc, mul_one] at h
    linarith

theorem mass_sub (d : ℕ) (u v : Series) :
    mass d (u-v) ≤ 2 * mass d u + 2 * mass d v := by
  unfold mass
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_sub, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    (norm_sub_le (coeff k u) (coeff k v))
  nlinarith [sq_nonneg (‖coeff k u‖ - ‖coeff k v‖)]

theorem mass_euler {b : Series} (hb : Contractive b) (d : ℕ) :
    mass d (euler b) ≤ d := by
  calc
    _ ≤ energy d b * d := by
      rw [energy, sum_mul]
      refine sum_le_sum fun k hk => ?_
      rw [coeff_euler, norm_mul, Complex.norm_natCast, mul_pow, mul_div_assoc]
      have h : (k : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (hb.energy_le _)

theorem mass_C_mul (n : ℕ) (z : ℂ) (u : Series) :
    mass n (C z * u) = ‖z‖^2 * mass n u := by
  simp only [mass, coeff_C_mul, norm_mul, mul_pow, mul_sum, mul_div_assoc]

theorem energy_C_mul (n : ℕ) (z : ℂ) (u : Series) :
    energy n (C z * u) = ‖z‖^2 * energy n u := by
  simp only [energy, coeff_C_mul, norm_mul, mul_pow, mul_sum]

end TruthMines.MahlerExponent
