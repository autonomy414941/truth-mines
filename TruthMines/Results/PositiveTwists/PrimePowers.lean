module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Prime.Defs

/-! # The real and complex weights of the prime interpolation -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set Complex
open scoped ComplexConjugate

def base (p : Nat.Primes) : ℝ := p.val
def lp (p : Nat.Primes) := Real.log (base p)

def pweight (p : Nat.Primes) (s : ℝ) := base p ^ (-s)

def inversePower (p : Nat.Primes) (s : ℂ) := exp (-(lp p : ℂ) * s)

/-- Working scale of the actual displacement of two local traces. -/
def stepSize (p : Nat.Primes) := lp p * pweight p (3/8)

def wave (p : Nat.Primes) (w : ℂ) := inversePower p (1/8-w)
def rate (p : Nat.Primes) (z : ℂ) := (lp p : ℂ) * inversePower p (7/8+z)
def kernelFactor (p : Nat.Primes) (z : ℂ) := (lp p : ℂ) * inversePower p (1+z)

theorem base_two (p : Nat.Primes) : 2 ≤ base p := by
  unfold base
  exact_mod_cast p.2.two_le

theorem base_pos (p : Nat.Primes) : 0 < base p := by linarith [base_two p]

theorem lp_pos (p : Nat.Primes) : 0 < lp p :=
  Real.log_pos (by linarith [base_two p])

theorem pw_pos (p : Nat.Primes) (s : ℝ) : 0 < pweight p s := Real.rpow_pos_of_pos (base_pos p) _

theorem step_pos (p : Nat.Primes) : 0 < stepSize p := mul_pos (lp_pos p) (pw_pos p _)

theorem pw_anti (p : Nat.Primes) {s t : ℝ} (h : s ≤ t) : pweight p t ≤ pweight p s :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [base_two p]) (neg_le_neg h)

theorem pw_add (p : Nat.Primes) (s t : ℝ) : pweight p (s+t) = pweight p s * pweight p t := by
  simp only [pweight, neg_add, Real.rpow_add (base_pos p)]

theorem pw_pow (p : Nat.Primes) (s : ℝ) (n : ℕ) : pweight p s ^ n = pweight p (s*n) := by
  unfold pweight
  rw [← Real.rpow_mul_natCast (base_pos p).le, neg_mul]

theorem pw_zero (p : Nat.Primes) : pweight p 0 = 1 := by simp [pweight]

theorem pw_le (p : Nat.Primes) {s : ℝ} (h : 0 ≤ s) : pweight p s ≤ 1 :=
  (pw_anti p h).trans_eq (pw_zero p)

theorem pw_lt (p : Nat.Primes) {s : ℝ} (h : 0 < s) : pweight p s < 1 := by
  unfold pweight
  rw [Real.rpow_def_of_pos (base_pos p), Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (lp_pos p) (neg_neg_of_pos h)

theorem pw_sum {s : ℝ} (h : 1 < s) : Summable fun p => pweight p s :=
  (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).subtype Nat.Prime

theorem lp_pw (p : Nat.Primes) {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    lp p * pweight p s ≤ δ⁻¹ * pweight p (s-δ) := by
  have he := Real.log_le_rpow_div (base_pos p).le hδ
  unfold lp pweight
  calc
    _ ≤ (base p ^ δ / δ) * base p ^ (-s) := mul_le_mul_of_nonneg_right he (pw_pos _ _).le
    _ = _ := by
      rw [show -(s-δ) = δ + (-s) by ring, Real.rpow_add (base_pos p)]
      ring

theorem lp_pw_sum {s : ℝ} (h : 1 < s) : Summable fun p => lp p * pweight p s := by
  let δ := (s-1)/2
  have hd : 0 < δ := by unfold δ; linarith
  exact Summable.of_nonneg_of_le (fun p => (mul_pos (lp_pos p) (pw_pos p s)).le)
    (fun p => lp_pw p hd s)
    ((pw_sum (show 1 < s-δ by unfold δ; linarith)).mul_left _)

theorem inversePower_eq (p : Nat.Primes) (s : ℂ) : inversePower p s = (p.val : ℂ) ^ (-s) := by
  have hn : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  rw [inversePower, lp, ofReal_log (base_pos p).le, base, ofReal_natCast,
    cpow_def_of_ne_zero hn, neg_mul, mul_neg]

theorem inversePower_diff (p : Nat.Primes) (s : ℂ) :
    DifferentiableAt ℂ (inversePower p) s := by unfold inversePower; fun_prop

theorem inversePower_re (p : Nat.Primes) (s : ℝ) :
    inversePower p s = pweight p s := by
  rw [inversePower, pweight, Real.rpow_def_of_pos (base_pos _), ofReal_exp, ofReal_mul,
    ofReal_neg, lp, mul_neg, neg_mul]

@[simp] theorem inversePower_norm (p : Nat.Primes) (s : ℂ) :
    ‖inversePower p s‖ = pweight p s.re := by
  rw [inversePower, norm_exp, neg_mul, neg_re, re_ofReal_mul, lp, pweight,
    Real.rpow_def_of_pos (base_pos _), mul_neg]

theorem inversePower_conj (p : Nat.Primes) (z : ℂ) :
    inversePower p (conj z) = conj (inversePower p z) := by
  simp only [inversePower, ← exp_conj, map_neg, map_mul, conj_ofReal]

theorem inversePower_add (p : Nat.Primes) (s t : ℂ) :
    inversePower p (s+t) = inversePower p s * inversePower p t := by
  rw [inversePower, inversePower, inversePower, mul_add, exp_add]

theorem rate_step (p : Nat.Primes) (z : ℂ) :
    rate p z = stepSize p * inversePower p (1/2+z) := by
  rw [rate, stepSize, ofReal_mul, ← inversePower_re, mul_assoc, ← inversePower_add]
  push_cast
  ring_nf

theorem rate_norm (p : Nat.Primes) (z : ℂ) :
    ‖rate p z‖ = lp p * pweight p (7/8+z.re) := by
  rw [rate, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (lp_pos _), inversePower_norm]
  norm_num

theorem wave_le (p : Nat.Primes) {w : ℂ} (h : |w.re| = 1/8) : ‖wave p w‖ ≤ 1 := by
  rw [wave, inversePower_norm]
  apply pw_le
  norm_num
  linarith [le_abs_self w.re]

theorem rate_wave (p : Nat.Primes) (z w : ℂ) :
    rate p z * wave p w = kernelFactor p (z-w) := by
  rw [rate, kernelFactor, wave, mul_assoc, ← inversePower_add]
  ring_nf

end TruthMines.Results.PositiveTwists
