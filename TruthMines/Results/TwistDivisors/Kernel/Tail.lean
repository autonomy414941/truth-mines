module

public import TruthMines.Results.TwistDivisors.Kernel.Cross

/-! # Absolute continuation of the sum over higher prime powers -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Cross

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Data

/-- Argument of a local factor, including the value zero at a ramified prime. -/
def atPrime (i : Twist) (p : Nat.Primes) (u : ℂ) := i.χ p * (p : ℂ) ^ (-u)

lemma atPrime_diff (i : Twist) (p : Nat.Primes) :
    Differentiable ℂ (atPrime i p) :=
  (differentiable_id.neg.const_cpow (.inl (prime_ne_zero p))).const_mul _

lemma atPrime_bound (i : Twist) (p : Nat.Primes) {u : ℂ} {b : ℝ} (h : b ≤ u.re) :
    ‖atPrime i p u‖ ≤ (p : ℝ) ^ (-b) := by
  rw [atPrime, norm_mul, norm_prime_cpow, neg_re]
  exact (mul_le_of_le_one_left (by positivity) (i.χ.norm_le_one _)).trans
    (Real.rpow_le_rpow_of_exponent_le (prime_one _) (neg_le_neg h))

def X (i j : Twist) (p : Nat.Primes) (u : ℂ) := atPrime i p u * conj (j.χ p)

def tailTerm (i j : Twist) (p : Nat.Primes) (u : ℂ) :=
  (Real.log p : ℂ) * X i j p u ^ 2 * (1 - X i j p u)⁻¹

lemma X_bound (i j : Twist) (p : Nat.Primes) {u : ℂ} {b : ℝ} (h : b ≤ u.re) :
    ‖X i j p u‖ ≤ (p : ℝ) ^ (-b) := by
  rw [X, norm_mul, norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (j.χ.norm_le_one _)).trans
    (atPrime_bound _ _ h)

lemma X_small (i j : Twist) (p : Nat.Primes) {u : ℂ} (h : 1 / 2 ≤ u.re) :
    ‖X i j p u‖ ≤ 3 / 4 := by
  have hp := prime_two_le p
  refine (X_bound _ _ p h).trans ?_
  rw [Real.rpow_neg (prime_pos _).le, ← Real.sqrt_eq_rpow, inv_le_comm₀
    (Real.sqrt_pos.mpr (prime_pos p)) (by norm_num), Real.le_sqrt (by norm_num) (by positivity)]
  linarith

lemma tailTerm_diff (i j : Twist) (p : Nat.Primes) {u : ℂ} (h : 1 / 2 < u.re) :
    DifferentiableAt ℂ (tailTerm i j p) u := by
  have hX : DifferentiableAt ℂ (X i j p) u := (atPrime_diff i p u).mul_const _
  have hn : 1 - X i j p u ≠ 0 := by
    intro e
    have := X_small i j p h.le
    rw [← sub_eq_zero.mp e, norm_one] at this
    linarith
  exact ((hX.pow 2).const_mul _).mul (((differentiableAt_const _).sub hX).inv hn)

lemma tailTerm_bound (i j : Twist) (p : Nat.Primes) {u : ℂ} {b : ℝ}
    (hb : 1 / 2 < b) (hu : b ≤ u.re) :
    ‖tailTerm i j p u‖ ≤ Real.log p * (p : ℝ) ^ (-(2 * b)) * 4 := by
  have hd : 1 / 4 ≤ ‖1 - X i j p u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (X i j p u)
    rw [norm_one] at h
    linarith [X_small i j p (hb.le.trans hu)]
  have he : ‖1 - X i j p u‖⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hl := Real.log_nonneg (prime_one p)
  rw [tailTerm, norm_mul, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl,
    show -(2 * b) = -b * (↑(2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast (prime_pos _).le]
  gcongr
  exact X_bound i j p hu

def tail (i j : Twist) (u : ℂ) := ∑' p, tailTerm i j p u

lemma tail_diff (i j : Twist) {u : ℂ} (hu : 1 / 2 < u.re) :
    DifferentiableAt ℂ (tail i j) u := by
  obtain ⟨b,hb,h⟩ := exists_between hu
  have ho : IsOpen {z : ℂ | b < z.re} := isOpen_lt continuous_const continuous_re
  have h₀ : DifferentiableOn ℂ (tail i j) {z | b < z.re} :=
    differentiableOn_tsum_of_summable_norm
      ((summable_log_rpow (by linarith : 1 < 2 * b)).mul_right 4)
      (fun p _ hz => (tailTerm_diff i j p (hb.trans hz)).differentiableWithinAt) ho
      (fun p _ hz => tailTerm_bound i j p hb (le_of_lt hz))
  exact h₀.differentiableAt (ho.mem_nhds h)

end TruthMines.Results.TwistDivisors.Cross
