module

public import TruthMines.SixTermProgressions.Scales
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the polynomial and rounding the scale

The n-th power costs at most 47.6 n bits. The overhead of degree six
costs at most 0.001 n bits for large n. Rounding up the cube root divided
by 9.524 then gives the claimed coefficient 4.999.
-/

@[expose] public section

open Filter

namespace TruthMines.SixTermProgressions

private theorem overhead_bound (n : ℕ) (hn : 1 ≤ n) :
    (overhead n : ℝ) ≤ (overhead 1 : ℝ) * (n : ℝ)^6 := by
  have hn' : 1 ≤ (n : ℤ) := by omega
  have mono (k : ℕ) (hk : k ≤ 6) : (n : ℤ)^k ≤ (n : ℤ)^6 := pow_le_pow_right₀ hn' hk
  have h : overhead n ≤ overhead 1 * (n : ℤ)^6 := by
    unfold overhead fee quadFee colors precision
    push_cast
    linarith only [mono 0 (by decide), mono 1 (by decide), mono 2 (by decide),
      mono 3 (by decide), mono 4 (by decide), mono 5 (by decide)]
  exact_mod_cast h

private theorem overhead_eventually :
    ∀ᶠ n : ℕ in atTop, (overhead n : ℝ) ≤ (2 : ℝ)^((1/1000 : ℝ)*(n : ℝ)) := by
  let r := (2 : ℝ) ^ (1/1000 : ℝ)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 6 hr).const_mul (overhead 1 : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop 1] with n hh hn
  change (overhead 1 : ℝ) * ((n : ℝ)^6 / r^n) < 1 at hh
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hh
  rw [Real.rpow_mul_natCast (by norm_num)]
  exact (overhead_bound n hn).trans hh.le

private theorem price_real :
    (numerator : ℝ) ≤ (2 : ℝ)^(238/5 : ℝ) * (denominator : ℝ) := by
  have h : (numerator : ℝ)^5 ≤ 2^238 * (denominator : ℝ)^5 := by exact_mod_cast price
  have hN : 0 < (numerator : ℝ) := by exact_mod_cast (show 0 < numerator by decide +kernel)
  have hD : 0 < (denominator : ℝ) := by exact_mod_cast (show 0 < denominator by decide +kernel)
  apply (pow_le_pow_iff_left₀ hN.le (by positivity) (show (5 : ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num),
    show (238/5 : ℝ)*((5 : ℕ) : ℝ) = ((238 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  exact h

theorem cost_eventually :
    ∀ᶠ n : ℕ in atTop, (numerator : ℝ)^n * overhead n ≤
      (denominator : ℝ)^n * (2 : ℝ)^((47601/1000 : ℝ)*(n : ℝ)) := by
  filter_upwards [overhead_eventually] with n h
  have hN : 0 < (numerator : ℝ) := by exact_mod_cast (show 0 < numerator by decide +kernel)
  have hD : 0 < (denominator : ℝ) := by exact_mod_cast (show 0 < denominator by decide +kernel)
  have hH : 0 < (overhead n : ℝ) := by exact_mod_cast overhead_pos n
  apply (mul_le_mul (pow_le_pow_left₀ hN.le price_real n) h hH.le (by positivity)).trans_eq
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num),
    show (47601/1000 : ℝ)*n = (238/5 : ℝ)*n + (1/1000 : ℝ)*n by ring,
    Real.rpow_add (by norm_num)]
  ring

noncomputable def root (N : ℕ) : ℝ := (Real.logb 2 N) ^ (1/3 : ℝ)

noncomputable def size (N : ℕ) : ℕ := ⌊root N / (2381/250 : ℝ)⌋₊ + 1

theorem root_limit : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)

theorem size_limit : Tendsto size atTop atTop :=
  (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp
    (root_limit.atTop_div_const (by norm_num : (0 : ℝ) < 2381/250)))

theorem size_upper {N : ℕ} (hN : 0 < N) : (N : ℤ) ≤ 2^(864*(size N)^3) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn
  have hh : root N ^ 3 = Real.logb 2 N := by
    unfold root
    rw [← Real.rpow_mul_natCast hl, show (1/3 : ℝ)*((3 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hi : root N ≤ (2381/250 : ℝ)*(size N : ℝ) := by
    have h := Nat.lt_floor_add_one (root N / (2381/250 : ℝ))
    unfold size
    push_cast
    linarith
  have hx : 0 ≤ root N := Real.rpow_nonneg hl _
  have hu : Real.logb 2 N ≤ ((864*(size N)^3 : ℕ) : ℝ) := by
    rw [← hh]
    push_cast
    exact (pow_le_pow_left₀ hx hi 3).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hu
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h
  exact_mod_cast h

theorem exponent_eventually : ∀ᶠ N : ℕ in atTop,
    (47601/1000 : ℝ)*(size N : ℝ) ≤ (4999/1000 : ℝ) * root N := by
  filter_upwards [root_limit.eventually (eventually_ge_atTop 500000)] with N hN
  have h := Nat.floor_le (show 0 ≤ root N / (2381/250 : ℝ) by linarith)
  unfold size
  push_cast
  linarith

end TruthMines.SixTermProgressions
