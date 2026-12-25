module

public import TruthMines.Results.DiffusionSingularity.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Real

def finish : ℝ := 1/16
lemma finish_pos : 0 < finish := by norm_num [finish]

def remaining (t : ℝ) : ℝ := finish - t
def radius (t x : ℝ) := remaining t + (1 - cos x)
def power (n : ℕ) (t x : ℝ) := (radius t x) ^ exponent n
def amplitude (n : ℕ) (t x : ℝ) := (power n t x)⁻¹
def point (n : ℕ) (t x : ℝ) : Coord :=
  ⟨n, remaining t / radius t x, radius t x, power n t x⟩

def lifted (p : Form) (n : ℕ) (t x : ℝ) := amplitude n t x * p.val (point n t x)

variable (n : ℕ) {t : ℝ} (x : ℝ)

lemma radius_pos (ht : t < finish) : 0 < radius t x :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (sub_nonneg.mpr (cos_le_one x))

lemma radius_le (ht : 0 ≤ t) : radius t x ≤ 33/16 := by
  unfold radius remaining finish
  linarith [neg_one_le_cos x]

lemma power_pos (ht : t < finish) : 0 < power n t x :=
  rpow_pos_of_pos (radius_pos x ht) _

lemma amplitude_pos (ht : t < finish) : 0 < amplitude n t x :=
  inv_pos.mpr (power_pos n x ht)

lemma power_identity (ht : t < finish) : power n t x ^ order n = radius t x :=
  rpow_inv_natCast_pow (radius_pos x ht).le (by have := order_ge n; omega)

lemma homogeneous_factor (ht : t < finish) :
    amplitude n t x ^ (order n + 1) = amplitude n t x / radius t x := by
  rw [pow_succ,amplitude,inv_pow,power_identity n x ht,div_eq_mul_inv,mul_comm]

lemma power_lt (ht : t < finish) (ht' : 0 ≤ t) : power n t x < 2 := by
  by_contra! h
  have he := calc
    (4:ℝ) = 2^2 := by norm_num
    _ ≤ 2 ^ order n := pow_le_pow_right₀ (by norm_num) (by have := order_ge n; omega)
    _ ≤ power n t x ^ order n := pow_le_pow_left₀ (by norm_num) h _
    _ ≤ 33/16 := by rw [power_identity n x ht]; exact radius_le x ht'
  norm_num at he

lemma power_lower (ht : t < finish) (ht' : 0 ≤ t) : radius t x ≤ 4 * power n t x := by
  rcases le_total (power n t x) 1 with hp|hp
  · have hh : power n t x ^ order n ≤ power n t x ^ 1 :=
      pow_le_pow_of_le_one (power_pos n x ht).le hp (by have := order_ge n; omega)
    rw [power_identity n x ht,pow_one] at hh
    linarith [power_pos n x ht]
  · linarith [radius_le x ht']

lemma z_pos (ht : t < finish) : 0 < z (point n t x) :=
  div_pos (sub_pos.mpr ht) (radius_pos x ht)

lemma z_le (ht : t < finish) : z (point n t x) ≤ 1 :=
  (div_le_one (radius_pos x ht)).mpr (le_add_of_nonneg_right (sub_nonneg.mpr (cos_le_one x)))

lemma c_on_curve (ht : t < finish) : c (point n t x) = cos x := by
  have hp := (radius_pos x ht).ne'
  change 1-radius t x * (1-remaining t / radius t x) = cos x
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hp]
  unfold radius
  ring

lemma b_on_curve (ht : t < finish) : b (point n t x) = sin x ^ 2 / radius t x := by
  have hc : 1 - h (point n t x) = cos x := c_on_curve n x ht
  change gap (point n t x)*(2-h (point n t x)) = _
  apply (eq_div_iff (radius_pos x ht).ne').mpr
  rw [mul_right_comm,mul_comm (gap _)]
  change h (point n t x)*(2-h (point n t x)) = _
  rw [show h (point n t x) = 1 - cos x by linarith]
  linarith [sin_sq_add_cos_sq x]

end TruthMines.Results.DiffusionSingularity
