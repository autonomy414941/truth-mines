module

public import TruthMines.Results.TorusShaping.Peaks
public import TruthMines.Results.TorusShaping.Lift
public import TruthMines.Results.TorusShaping.Cells

/-!
# Polynomial shaping and the good-frequency expansion

The binomial filter keeps the constant coefficient one. We only need the
real part of the generator to be bounded independently of the grid size.
Its imaginary part can grow since the binomial exponent is arbitrary.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Complex

open scoped ComplexConjugate

lemma binomial_norm {k : ℕ} (hk : 0 < k) (u : ℂ) (hu : ‖u‖^2 ≤ (k:ℝ)) :
    ‖(1 + u / k) ^ k‖ ≤ Real.exp (u.re + 1/2) := by
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have step (v : ℂ) : ‖1 + v‖ ≤ Real.exp (v.re + ‖v‖^2 / 2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have h : ‖1 + v‖^2 = 1 + ‖v‖^2 + 2 * v.re := by
      rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
        Complex.normSq_eq_norm_sq, one_mul, conj_re]
    linarith [sq_nonneg (‖1 + v‖ - 1)]
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (step _) k).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, div_natCast_re, norm_div, norm_natCast, div_pow]
  field_simp
  linarith

private lemma gain_bounds {q : ℕ} (hq : 16 ≤ q) :
    Real.exp (32 * Real.log q * 1027 + 1/2) ≤ (q : ℝ)^33000 ∧
    Real.exp (32 * Real.log q * (-(1/2)) + 1/2) ≤ 2 / (q : ℝ)^16 := by
  have h : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℝ) := by linarith
  have hlog : 1 ≤ Real.log q := by
    rw [← Real.exp_le_exp, Real.exp_log hp]
    linarith [Real.exp_one_lt_d9]
  constructor
  · apply le_trans _ (le_of_eq (Real.exp_log (by positivity : 0 < (q : ℝ)^33000)))
    rw [Real.exp_le_exp, Real.log_pow]
    push_cast
    linarith
  · have hh : Real.exp (1/2) ≤ 2 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [sq, ← Real.exp_add, show (1:ℝ)/2+1/2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    rw [show 32 * Real.log q * (-(1/2)) + 1/2 =
      1/2 + -((↑(16:ℕ) : ℝ) * Real.log q) by push_cast; ring,
      Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hh (by positivity)

/-- One integer lift with simultaneous control of coefficient mass,
proximity of all retained frequencies to the marked arcs, and pointwise error. -/
theorem shaped {q : ℕ} (hq : 16 ≤ q) (hh : 132 ≤ (primes q).card) (n : ℕ) (f : ℕ → ℝ) :
    ∃ (N : ℕ) (s : Finset ℕ) (b : ℕ → ℂ),
      (∀ j ∈ s, selected (q * (primes q).card) (marks q) (conj (pt N j))) ∧
      (∑ j ∈ s, ‖b j‖) ≤ (n+1 : ℝ) * (q:ℝ)^33000 ∧
      ∀ t ≤ n, ∃ r : ℤ,
        |(∑ j ∈ s, b j * conj (pt N j) ^ t).re - f t - (r : ℝ)| ≤
          (n+1 : ℝ) * (2 / (q:ℝ)^16) := by
  let m := q * (primes q).card
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hs : m ≤ 257 * (marks q).card := marks_dense (by omega) (by omega)
  have hin := marks_subset (q := q) (by omega) (by omega)
  let L := 32 * Real.log q
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  obtain ⟨k,hk⟩ := exists_nat_gt ((L * (4 * (m:ℝ)))^2)
  have hk₀ : 0 < k := by exact_mod_cast (sq_nonneg _).trans_lt hk
  let A := fun z => ((L:ℂ) / k) * generator m (marks q) z
  have hA : PositiveFreq (2*m) A := .const_mul _ (generator_freq _ _)
  have aux (z : ℂ) (hz : ‖z‖ = 1) :
      ‖(1 + A z)^k‖ ≤ Real.exp (L * (generator m (marks q) z).re + 1/2) := by
    have h : ‖(L:ℂ) * generator m (marks q) z‖^2 ≤ (k : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
      exact le_trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (generator_norm hm hs hz) hL) 2) hk.le
    simpa only [A, div_mul_eq_mul_div, Complex.mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] using binomial_norm hk₀ _ h
  refine filtered_lift (k := k) hA _ (by positivity) (by positivity) ?_ ?_ n f
  · intro z hz
    exact (aux z hz).trans ((Real.exp_le_exp.mpr
      (add_le_add_left (mul_le_mul_of_nonneg_left (generator_re hm hs hin hz) hL) _)).trans
        (gain_bounds hq).1)
  · intro z hz hout
    exact (aux z hz).trans ((Real.exp_le_exp.mpr
      (add_le_add_left (mul_le_mul_of_nonneg_left (generator_off hm hs hin hz hout) hL) _)).trans
        (gain_bounds hq).2)


end TruthMines.Results.TorusShaping

end
