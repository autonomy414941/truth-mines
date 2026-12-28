module

public import TruthMines.Results.PositiveTwists.SlopeCounts

/-! # A uniform positive slope with an absolute degree threshold -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Infinity

open scoped Classical

variable {ℓ : Nat.Primes} {b : ℕ} {s z : ℂ} {U : ℝ}

private theorem natCast_mul_re (k : ℕ) (w : ℂ) : ((k:ℂ)*w).re = (k:ℝ)*w.re := by
  simp [mul_re]

private theorem combine {r m L q t y z B P : ℝ}
    (hr : 0 ≤ r) (hm : 0 ≤ m) (hq : 0 ≤ q) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (hB : B ≤ r) (hy : (L+t)/4 - 2*P ≤ y) (hz : -P ≤ z) :
    B/4 * (L + q + t) - (2*r+m)*P ≤ (2*r+m)*(q/2) + r*y + m*z := by
  linarith [mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ L+q+t),
    mul_le_mul_of_nonneg_left hy hr, mul_le_mul_of_nonneg_left hz hm,
    mul_nonneg hr hq, mul_nonneg hm hq]

variable {P : ℝ}

theorem PsiBound.full (h : PsiBound P) (hb : 7 ≤ b) (hu : 1 ≤ U) (i : Idx ℓ)
    (ha : 1/4 ≤ s.re) (hc : s.re ≤ 3/4) :
    (b:ℝ)/4 * (Real.log U + Real.log i.2.q + ordinate s.im) - capacity b * P ≤
      (fullDeriv b U i s).re := by
  have hx := zero_lt_one.trans_le hu
  have hp := h.pair i.2.η hx (shift_le hx i.1) ha hc
  have hm : -P ≤ (psi i.2.η s).re := by
    linarith [(abs_le.mp (h.approx i.2.η s ha hc)).1, ordinate_pos s.im]
  have hd : (i.1.degree b:ℝ) ≤ capacity b := by exact_mod_cast capacity_ge i.1 b
  have he : (b:ℝ) ≤ i.1.same b := by exact_mod_cast many hb i.1
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_right hd h.pos.le) _).trans ?_
  rw [fullDeriv, add_re, add_re, natCast_mul_re, natCast_mul_re, natCast_mul_re,
    div_ofNat_re, ofReal_re, Test.degree]
  push_cast
  exact combine (Nat.cast_nonneg _) (Nat.cast_nonneg _) (conductor_pos i.2.q)
    (ordinate_pos _) (Real.log_nonneg hu) he hp hm

/-- The occurrence of the auxiliary prime and the large number of unshifted
gamma factors contribute only additive costs. -/
theorem PsiBound.slope (h : PsiBound P) (Q : Quadratic ℓ) (E : Signs ℓ)
    (hb : 7 ≤ b) (hb' : maxSlope + 2 ≤ (b:ℝ)/4)
    (hu : 1 ≤ U) (hU : capacity b * P + Real.log ℓ.val / 2 + P ≤ Real.log U)
    (i : Idx ℓ) (hz : |z.re| ≤ 1/8) :
    E.rows.slope (E.rows.budget 3000) * E.rows.height (Real.log U) i z.im ≤
      (deriv (ratioLog Q b U i) z).re := by
  have ha : 1/4 ≤ (1/2+z).re := by rw [add_re, div_ofNat_re, one_re]; linarith [(abs_le.mp hz).1]
  have hc : (1/2+z).re ≤ 3/4 := by rw [add_re, div_ofNat_re, one_re]; linarith [(abs_le.mp hz).2]
  have hf := h.full hb hu i ha hc
  have hs := h.source Q i ha hc
  have he : (1/2+z).im = z.im := by simp
  rw [he] at hf hs
  have h1 := ordinate_pos z.im
  have h2 := conductor_pos i.2.q
  have h3 := Real.log_nonneg hu
  have hh : 0 ≤ Real.log U + Real.log i.2.q + ordinate z.im := by positivity
  have hk := mul_le_mul_of_nonneg_right (show E.rows.slope (E.rows.budget 3000) + 2 ≤ (b:ℝ)/4
    from (add_le_add_left E.slope 2).trans hb') hh
  rw [(ratio_deriv Q i b U (by linarith : 0 < (1/2+z).re)).deriv, sub_re]
  change E.rows.slope _ * (Real.log U + Real.log i.2.q + ordinate z.im) ≤ _
  linarith

end Infinity

end TruthMines.Results.PositiveTwists
