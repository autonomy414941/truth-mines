module

public import TruthMines.Results.TwistPatterns.Polar.Path
public import TruthMines.Results.TwistPatterns.Reflection.EulerSum

/-! # Small real changes to the first prime traces -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Polar

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Data

/-- Majorant for a trace change at p. -/
def τ (p : Nat.Primes) := Real.log p * (p : ℝ) ^ ((1 : ℝ) / 6 - 1 / 2)

lemma τ_nonneg (p : Nat.Primes) : 0 ≤ τ p :=
  mul_nonneg (Real.log_nonneg (by linarith [prime_two_le p]))
    (Real.rpow_nonneg (prime_pos p).le _)

lemma power_gap (p : Nat.Primes) {a : ℝ} (ha : |a| ≤ 1 / 24) :
    |1 - (p : ℝ) ^ a| ≤ (p : ℝ) ^ (1 / 6 : ℝ) * (Real.log p * |a|) := by
  have hp : (1 : ℝ) ≤ p := by linarith [prime_two_le p]
  have hl := Real.log_nonneg hp
  have he := norm_exp_sub_exp_le 0 (↑(Real.log p * a) : ℂ)
  rw [exp_zero, norm_one, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
    Complex.norm_real, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hl, ← Real.rpow_def_of_pos (prime_pos p)] at he
  refine he.trans (mul_le_mul_of_nonneg_right (max_le ?_ ?_) (by positivity))
  · exact Real.one_le_rpow hp (by norm_num)
  · exact Real.rpow_le_rpow_of_exponent_le hp (by linarith [le_abs_self a])

variable {c : ℝ} (A : Step c)

def input (j : Twist) (p : Nat.Primes) : ℝ :=
  (charsP.val j p).re * (p : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - (p : ℝ) ^ A.a j)

def U (p : Nat.Primes) := ∑' j, input A j p

lemma input_le (hc : 0 ≤ c) (hc' : c ≤ 1 / 24) (j : Twist) (p : Nat.Primes) :
    |input A j p| ≤ c * wt j * τ p := by
  have hq := q_pos j
  have hp := prime_pos p
  have hp1 : (1 : ℝ) ≤ p := by linarith [prime_two_le p]
  have hl := Real.log_nonneg hp1
  have hw : |A.a j| ≤ c * wt j := by
    have h := Real.log_nonneg (q_one j)
    refine (A.small j).trans ?_
    rw [wt, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h₁ := (Complex.abs_re_le_norm _).trans (charsP.val_norm j p)
  rw [input, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
    ((power_gap p (A.narrow hc' j)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw hl) (by positivity))) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [τ, sub_eq_add_neg, Real.rpow_add hp]
  ring

lemma U_le (hc : 0 ≤ c) (hc' : c ≤ 1 / 24) (p : Nat.Primes) :
    |U A p| ≤ c * W * τ p := by
  have h := tsum_of_norm_bounded (((wt_summable.mul_left c).mul_right (τ p)).hasSum)
    (f := fun j => input A j p) (fun j => input_le A hc hc' j p)
  rw [tsum_mul_right, tsum_mul_left] at h
  exact h

/-- Taking a real part in the definition loses nothing, since complex
characters are never active. -/
lemma input_cast (j : Twist) (p : Nat.Primes) :
    (input A j p : ℂ) = conj (charsP.val j p) * (p : ℂ) ^ (-(1 / 2 : ℂ)) *
      (1 - (p : ℂ) ^ (A.a j : ℂ)) := by
  by_cases hj : dual j = j
  · have he : charsP.val j p = conj (charsP.val j p) :=
      (congrArg (fun k => charsP.val k p) hj.symm).trans (charsP.val_bar j p)
    have h : ((charsP.val j p).re : ℂ) = conj (charsP.val j p) := by
      apply Complex.ext
      · simp
      · have hi := congrArg Complex.im he
        simp only [ofReal_im, conj_im] at hi ⊢
        linarith
    rw [input, ofReal_mul, ofReal_mul, h, ofReal_sub, ofReal_one,
      ofReal_cpow (prime_pos p).le, ofReal_cpow (prime_pos p).le, ofReal_natCast]
    push_cast
    rfl
  · simp [input, A.realOnly j hj]

end TruthMines.Results.TwistPatterns.Polar
