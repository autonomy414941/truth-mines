module

public import TruthMines.Results.TwistDivisors.Local.Scale

/-! # The logarithm of the reciprocal sparse polynomial -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.LocalTheory

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Data

def perturb (m : ℕ) (t : ℝ) (w : ℂ) :=
  w^m - t * (w + w^(m-1))

def nonlinear (m : ℕ) (t : ℝ) (w : ℂ) :=
  -log (1 + perturb m t w) - t * w

lemma as_remainder (m : ℕ) (t : ℝ) (w : ℂ) :
    nonlinear m t w = remainder (perturb m t w) + (t * w^(m-1) - w^m) := by
  unfold nonlinear remainder perturb
  ring

variable {h : ℝ} {m : ℕ} {w : ℂ} {p : Nat.Primes} {t v : ℝ}

lemma power_bound (hw : ‖w‖ ≤ rad p) {a b : ℕ} (hab : a ≤ b) :
    ‖w ^ b‖ ≤ rad p ^ a := by
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hw b).trans
    (pow_le_pow_of_le_one (rad_pos _).le (rad_le _) hab)

lemma sum_power (hm : 8 ≤ m) (hw : ‖w‖ ≤ rad p) :
    ‖w + w ^ (m-1)‖ ≤ 2 * rad p := by
  have ha : ‖w ^ (m-1)‖ ≤ rad p ^ 1 := power_bound hw (by omega)
  rw [pow_one] at ha
  exact (norm_add_le _ _).trans (by linarith)

lemma small_perturb (hm : 8 ≤ m) (hh : h ≤ 1 / 6) (ht : Allowed h p t)
    (hw : ‖w‖ ≤ rad p) : ‖perturb m t w‖ ≤ 1/2 := by
  unfold perturb
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h₁ : rad p ^ 8 ≤ (1 / 2 : ℝ)^2 := by
    rw [show 8 = 4 * 2 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (rad_small _) _
  have h₂ := mul_le_mul (ht.small hh) ((sum_power hm hw).trans
    (show 2 * rad p ≤ 2 by linarith [rad_le p])) (norm_nonneg _) (by norm_num)
  linarith [power_bound hw hm]

lemma quad_perturb (hm : 8 ≤ m) (hh : h ≤ 1 / 6) (ht : Allowed h p t)
    (hw : ‖w‖ ≤ rad p) : ‖perturb m t w‖ ≤ 3 * rad p ^ 2 := by
  unfold perturb
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hu := mul_le_mul (ht.weak hh) (sum_power hm hw) (norm_nonneg _) (rad_pos _).le
  linarith [power_bound hw (by omega : 2 ≤ m)]

lemma nonlinear_le (hm : 8 ≤ m) (hh : h ≤ 1 / 6) (ht : Allowed h p t)
    (hw : ‖w‖ ≤ rad p) : ‖nonlinear m t w‖ ≤ 20 * rad p ^ 4 := by
  have hq := quad_perturb hm hh ht hw
  have hx := (rem_bound (small_perturb hm hh ht hw)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hq zero_le_two) hq (norm_nonneg _) (by positivity))
  have hy := mul_le_mul (ht.weak hh) (power_bound hw (by omega : 3 ≤ m-1))
    (norm_nonneg _) (rad_pos _).le
  rw [as_remainder]
  refine (norm_add_le _ _).trans ((add_le_add hx (norm_sub_le _ _)).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith [power_bound hw (by omega : 4 ≤ m)]

lemma nonlinear_lip (hm : 8 ≤ m) (hh : h ≤ 1 / 6)
    (ht : Allowed h p t) (hv : Allowed h p v) {d : ℝ} (hd : 0 ≤ d)
    (htv : |t-v| ≤ d * scale h p) (hw : ‖w‖ ≤ rad p) :
    ‖nonlinear m t w - nonlinear m v w‖ ≤ 312 * d * rad p ^ 4 := by
  have hgap : ‖(t : ℂ) - v‖ ≤ d * (24 * rad p) := by
    rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact htv.trans (mul_le_mul_of_nonneg_left (scale_le hh _) hd)
  have hq := max_le (quad_perturb hm hh ht hw) (quad_perturb hm hh hv hw)
  have hw' : ‖perturb m t w - perturb m v w‖ ≤ d * (24 * rad p) * (2 * rad p) := by
    rw [perturb, perturb, sub_sub_sub_cancel_left, ← sub_mul, norm_mul, norm_sub_rev]
    exact mul_le_mul hgap (sum_power hm hw) (norm_nonneg _) (mul_nonneg hd (by have := rad_pos p; positivity))
  have hr := (remainder_lipschitz (small_perturb hm hh ht hw)
    (small_perturb hm hh hv hw)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hq zero_le_two) hw' (norm_nonneg _) (by positivity))
  rw [as_remainder, as_remainder, add_sub_add_comm, sub_sub_sub_cancel_right, ← sub_mul]
  refine (norm_add_le _ _).trans ((add_le_add (d := d * (24 * rad p) * rad p ^ 3) hr ?_).trans_eq ?_)
  · rw [norm_mul]
    exact mul_le_mul hgap (power_bound hw (by omega : 3 ≤ m-1)) (norm_nonneg _)
      (by have := rad_pos p; positivity)
  ring

lemma log_slit (hm : 8 ≤ m) (hh : h ≤ 1 / 6) (ht : Allowed h p t)
    (hw : ‖w‖ ≤ rad p) : 1 + perturb m t w ∈ slitPlane :=
  slit ((small_perturb hm hh ht hw).trans_lt (by norm_num))

def polynomial (hm : 8 ≤ m) (hh : h ≤ 1 / 6) : Law h where
  rest _ := nonlinear m
  M := 312
  pos := by norm_num
  analytic p t ht w hw := by
    have hd : Differentiable ℂ (fun z => 1 + perturb m t z) := by unfold perturb; fun_prop
    exact ((differentiableAt_log (log_slit hm hh ht hw)).comp w (hd w)).neg.sub
      (differentiableAt_id.const_mul _)
  symm p t ht w hw := by
    have h₁ : 1 + perturb m t (conj w) = conj (1 + perturb m t w) := by simp [perturb]
    rw [nonlinear, h₁, log_conj _ (slitPlane_arg_ne_pi (log_slit hm hh ht hw)), nonlinear,
      map_sub, map_neg, map_mul, conj_ofReal]
  bound p t ht w hw := (nonlinear_le hm hh ht hw).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  lip _ _ _ ht hv _ hd ht' _ := nonlinear_lip hm hh ht hv hd ht'

lemma polynomial_eval (hm : 8 ≤ m) (hh : h ≤ 1 / 6) (ht : Allowed h p t)
    (hw : ‖w‖ ≤ rad p) :
    cexp (t * w + (polynomial hm hh).rest p t w) = (block m t w)⁻¹ := by
  have hn := slitPlane_ne_zero (log_slit hm hh ht hw)
  change cexp (t * w + (-log (1 + perturb m t w) - t * w)) = _
  rw [add_sub_cancel, exp_neg, exp_log hn]
  unfold perturb block
  congr 1
  ring

end TruthMines.Results.TwistDivisors.LocalTheory
