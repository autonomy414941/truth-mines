module

public import TruthMines.Results.MahlerExponent.Potential
public import TruthMines.Results.MahlerExponent.Weight

/-!
# From logarithmic energy to the reflected power sums
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


open Real Core.NumberTheory.MahlerMeasure

variable {d : ℕ} (z : Fin d → ℂ)

theorem smooth_eq (i : Fin d) : smooth z i = (exp (-time d):ℂ) * folded z 1 i := by
  have hd : 0 < d := Fin.pos i
  simp only [smooth, LogKernel.point, LogKernel.denom, LogKernel.size,
    exp_neg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, folded]
  split_ifs with h
  · have hh := large_gt z (by decide : 1 ≤ 1) h
    have hc := norm_pos_iff.mp (zero_lt_one.trans hh)
    have hne := Complex.ofReal_ne_zero.mpr (exp_pos (time d)).ne'
    rw [max_eq_right hh.le, ← Complex.mul_conj', map_inv₀]
    have hn : conj (z i) ≠ 0 := by simpa
    field_simp
  · have hh : ‖z i‖ ≤ 1 := by
      by_contra! h'
      exact h (mem_filter.mpr ⟨mem_univ _, by simpa using one_lt_pow₀ h' hd.ne'⟩)
    simp [max_eq_left hh, div_eq_mul_inv, mul_comm]

theorem potential_series :
    HasSum (fun n : ℕ => ‖LogKernel.moment univ (smooth z) n‖^2 / (n:ℝ))
      (potential z) := by
  have h (i : Fin d) (_ : i ∈ univ) : ‖smooth z i‖ < 1 :=
    LogKernel.point_inside (time_pos d) _
  simpa only [potential, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
    LogKernel.energy_series h h

theorem damp_le {n : ℕ} (hn : n ≤ d) :
    ‖coeff n (powers (folded z 1))‖^2 / (n+1:ℝ) ≤
      exp 2 * (‖LogKernel.moment univ (smooth z) n‖^2 / (n:ℝ)) := by
  by_cases hn0 : n = 0
  · simp [hn0, powers, map_sum]
  have hne : (0:ℝ) < n := by positivity
  have he : LogKernel.moment univ (smooth z) n =
      (exp (-time d):ℂ)^n * coeff n (powers (folded z 1)) := by
    simp only [LogKernel.moment, smooth_eq, mul_pow, powers, map_sum, coeff_moment,
      ite_eq_right hn0, mul_sum]
  have h : 1 ≤ exp 2 * (exp (-time d)^n)^2 := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, one_le_exp_iff]
    have hn' : (n:ℝ) ≤ d := by exact_mod_cast hn
    have hh : (n:ℝ)*time d ≤ 1 := by
      rw [time, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith
    push_cast
    linarith
  rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    mul_pow, ← mul_div_assoc, ← mul_assoc]
  apply div_le_div₀ (by positivity) _ hne (by linarith)
  exact le_mul_of_one_le_left (sq_nonneg _) h

theorem reflected_mass : mass d (powers (folded z 1)) ≤ exp 2 * potential z := by
  have hh := potential_series z
  have h := hh.summable.sum_le_tsum (range (d+1)) (fun k _ => by positivity)
  rw [hh.tsum_eq] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun k hk => damp_le z (Nat.le_of_lt_succ (mem_range.mp hk))

theorem response_mass :
    mass d (mask z 1 * powers z) ≤ 2*(exp 2 * potential z) + 2*d := by
  have hb := mask_contractive z (by decide : 1 ≤ 1)
  rw [show mask z 1 * powers z =
      mask z 1 * powers (folded z 1) - euler (mask z 1) by
        linear_combination mask_log z (by decide : 1 ≤ 1)]
  refine (mass_sub ..).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((mass_mul hb d _).trans (reflected_mass z)) (by norm_num))
      (mul_le_mul_of_nonneg_left (mass_euler hb d) (by norm_num))

end TruthMines.Results.MahlerExponent
