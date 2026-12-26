module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.Entropy

open scoped BigOperators

/-- Pointwise log-sum inequality written so density zero needs no
division by the density. -/
private theorem entropy_point (t w C M : ℝ) (hw : 0 ≤ w) (hcap : w ≤ C)
    (hM : 0 < M) :
    w*t ≤ w*Real.log C+w*Real.log M+(Real.exp t/M-w) := by
  rcases eq_or_lt_of_le hw with he | hwp
  · rw [← he]
    simp [Real.exp_nonneg, hM.le, div_nonneg]
  · have hd : 0 < w*M := mul_pos hwp hM
    have hx : 0 < Real.exp t/(w*M) := div_pos (Real.exp_pos _) hd
    have hlog := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (Real.exp_ne_zero _) hd.ne', Real.log_exp,
      Real.log_mul hwp.ne' hM.ne'] at hlog
    have hh := mul_le_mul_of_nonneg_left hlog hw
    have hr : w * (Real.exp t / (w*M) - 1) = Real.exp t / M - w := by
      field_simp
    rw [hr] at hh
    have hwc := mul_le_mul_of_nonneg_left (Real.log_le_log hwp hcap) hw
    rw [mul_sub, mul_add] at hh
    linarith

/-- Variational inequality for a bounded finite density w relative
to the underlying weights p. Here t may be lambda times a score. -/
theorem uniform_density_variational {Ω : Type*} (X : Finset Ω)
    (p w t : Ω → ℝ) (C M : ℝ)
    (hp : ∀ z ∈ X, 0 ≤ p z)
    (hw : ∀ z ∈ X, 0 ≤ w z ∧ w z ≤ C)
    (hM : 0 < M) (hMdef : (∑ z ∈ X, p z * Real.exp (t z)) = M)
    (hnorm : ∑ z ∈ X, p z * w z = 1) :
    (∑ z ∈ X, p z * (w z * t z)) ≤ Real.log C + Real.log M := by
  calc
    (∑ z ∈ X, p z * (w z * t z)) ≤
      ∑ z ∈ X, p z * (w z*Real.log C+w z*Real.log M+(Real.exp (t z)/M-w z)) :=
      Finset.sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_left (entropy_point (t z) (w z) C M
          (hw z hz).1 (hw z hz).2 hM) (hp z hz)
    _ = ∑ z ∈ X,
        (p z*w z*Real.log C+p z*w z*Real.log M+(p z*Real.exp (t z))/M-p z*w z) := by
      apply Finset.sum_congr rfl
      intro z hz
      simp only [div_eq_mul_inv]
      ring
    _ = Real.log C+Real.log M := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, div_eq_mul_inv,
        ← Finset.sum_mul, hMdef, hnorm, one_mul, mul_inv_cancel₀ hM.ne', add_sub_cancel_right]

/-- Optimize the one-sided Gaussian estimate with its natural
zero-free parameters. The zero target-fraction case in B3 is direct. -/
theorem optimize_gaussian (mean ell mass : ℝ) (hell : 0 < ell) (hmass : 0 < mass)
    (h : ∀ (lam : ℝ), 0 < lam → lam*mean ≤ ell+mass*lam^2/2) :
    mean ≤ Real.sqrt (2*ell*mass) := by
  let s := Real.sqrt (2*ell*mass)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hsq : s^2 = 2*ell*mass := Real.sq_sqrt (by positivity)
  let lam := s/mass
  have hl : 0 < lam := div_pos hs hmass
  have hml : mass*lam = s := by
    change mass*(s/mass) = s
    field_simp
  have hls : lam*s = 2*ell := by
    calc
      lam*s = s^2/mass := by rw [show lam = s/mass from rfl, pow_two]; ring
      _ = 2*ell := by rw [hsq, mul_div_cancel_right₀ _ hmass.ne']
  have hsq' : mass*lam^2 = lam*s := by
    rw [← hml]
    ring
  have hb := h lam hl
  rw [hsq', hls] at hb
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [hls]
  linarith

/-- For the lower tail, the quadratic exponential bound is valid
on the whole nonnegative half-line, with no restricted range. -/
theorem exp_neg_le_quadratic (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x^2/2 := by
  have hq : 0 ≤ 1 - x + x^2/2 := by nlinarith [sq_nonneg (x-1)]
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos x)).2
  calc
    1 ≤ 1 + x^4/4 := le_add_of_nonneg_right (by positivity)
    _ = (1-x+x^2/2)*(1+x+x^2/2) := by ring
    _ ≤ (1-x+x^2/2)*Real.exp x :=
      mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hx) hq

/-- Centered Bernoulli lower-tail logarithmic moment bound. -/
theorem bernoulli_log_mgf (p lam : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 ≤ lam) :
    Real.log (Real.exp (lam*p) * (1-p+p*Real.exp (-lam))) ≤ p*lam^2/2 := by
  have hpos : 0 < 1-p+p*Real.exp (-lam) := by
    rcases eq_or_lt_of_le hp with h | h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hp1) (mul_pos h (Real.exp_pos _))
  rw [Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp]
  have hh := Real.log_le_sub_one_of_pos hpos
  have hg := mul_le_mul_of_nonneg_left (exp_neg_le_quadratic lam hl) hp
  linarith


end TruthMines.Results.EDSFixedAlphabet.Entropy
