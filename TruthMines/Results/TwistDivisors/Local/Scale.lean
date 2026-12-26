module

public import TruthMines.Results.TwistDivisors.Kernel.Tail
public import TruthMines.Results.TwistDivisors.Local.Log
public import TruthMines.Results.TwistDivisors.Polar.Input

/-! # Trace and argument scales on the half-plane of continuation -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.LocalTheory

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Data Polar

def rad (p : Nat.Primes) : ℝ := (p : ℝ) ^ (-(7 / 24 : ℝ))

def scale (h : ℝ) (p : Nat.Primes) := Real.log p * (p : ℝ) ^ (h - 1 / 2)

def Allowed (h : ℝ) (p : Nat.Primes) (t : ℝ) : Prop := |t| ≤ 1 / 100000 * scale h p

lemma rad_pos (p : Nat.Primes) : 0 < rad p := Real.rpow_pos_of_pos (prime_pos p) _
lemma rad_le (p : Nat.Primes) : rad p ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (prime_one _) (by norm_num)

lemma rad_fourth (p : Nat.Primes) : rad p ^ 4 = (p : ℝ) ^ (-(7 / 6 : ℝ)) := by
  unfold rad
  rw [← Real.rpow_mul_natCast (prime_pos p).le]
  norm_num

lemma rad_small (p : Nat.Primes) : rad p ^ 4 ≤ 1 / 2 := by
  rw [rad_fourth]
  refine (Real.rpow_le_rpow_of_exponent_le (prime_one p)
    (by norm_num : -(7 / 6 : ℝ) ≤ -1)).trans ?_
  rw [Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) (prime_two_le p)

lemma sum_fourth : Summable (fun p => rad p ^ 4) := by
  simp_rw [rad_fourth]
  exact Nat.Primes.summable_rpow.mpr (by norm_num)

lemma scale_nonneg (h : ℝ) (p : Nat.Primes) : 0 ≤ scale h p :=
  mul_nonneg (Real.log_nonneg (prime_one _)) (Real.rpow_nonneg (prime_pos _).le _)

variable {h : ℝ} {p : Nat.Primes} {t : ℝ}

lemma scale_le (hh : h ≤ 1 / 6) (p : Nat.Primes) : scale h p ≤ 24 * rad p := by
  refine (mul_le_mul_of_nonneg_right (Real.log_le_rpow_div (prime_pos p).le
    (by norm_num : 0 < (1 / 24 : ℝ))) (Real.rpow_nonneg (prime_pos p).le _)).trans ?_
  rw [div_mul_eq_mul_div, ← Real.rpow_add (prime_pos p)]
  simpa only [div_eq_mul_inv, one_mul, inv_inv, mul_comm, rad] using
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (prime_one p)
    (by linarith : 1 / 24 + (h - 1 / 2) ≤ -(7 / 24))) (by norm_num : (0:ℝ) ≤ 24))

lemma Allowed.weak (ht : Allowed h p t) (hh : h ≤ 1 / 6) :
    |t| ≤ rad p := by
  unfold Allowed at ht
  linarith [scale_le hh p, rad_pos p]

lemma Allowed.small (ht : Allowed h p t) (hh : h ≤ 1 / 6) :
    |t| ≤ 1 / 1000 := by
  unfold Allowed at ht
  linarith [scale_le hh p, rad_le p]

lemma Allowed.decay (ht : Allowed h p t) (hh : h ≤ 1 / 6) :
    |t| ≤ τ p := by
  have e : scale h p ≤ τ p := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (prime_one p) (by linarith))
    (Real.log_nonneg (prime_one p))
  unfold Allowed at ht
  linarith [scale_nonneg h p]

lemma arg_le (i : Twist) (p : Nat.Primes) {z : ℂ} (hz : lo ≤ z.re) :
    ‖Cross.atPrime i p (1 / 2 + z)‖ ≤ rad p := by
  apply Cross.atPrime_bound
  unfold lo at hz
  norm_num
  linarith

/-- Only a disc strictly interior to the critical strip is needed.
The first term of the logarithm has already been subtracted. -/
structure Law (h : ℝ) where
  rest : Nat.Primes → ℝ → ℂ → ℂ
  M : ℝ
  pos : 0 < M
  analytic : ∀ p t, Allowed h p t → ∀ w, ‖w‖ ≤ rad p → DifferentiableAt ℂ (rest p t) w
  symm : ∀ p t, Allowed h p t → ∀ w, ‖w‖ ≤ rad p → rest p t (conj w) = conj (rest p t w)
  bound : ∀ p t, Allowed h p t → ∀ w, ‖w‖ ≤ rad p → ‖rest p t w‖ ≤ M * rad p ^ 4
  lip : ∀ p t u, Allowed h p t → Allowed h p u → ∀ d, 0 ≤ d → |t - u| ≤ d * scale h p →
    ∀ w, ‖w‖ ≤ rad p → ‖rest p t w - rest p u w‖ ≤ M * d * rad p ^ 4

end TruthMines.Results.TwistDivisors.LocalTheory
