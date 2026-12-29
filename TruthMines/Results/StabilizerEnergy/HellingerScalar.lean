module

public import TruthMines.Results.StabilizerEnergy.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy controls a scalar change of spectral amplitude
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

namespace Density

theorem scalar_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤
      a * Real.log a - a * Real.log b - a + b := by
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.2 hb) (Real.sqrt_pos.2 ha))
  rw [Real.log_div (Real.sqrt_pos.2 hb).ne' (Real.sqrt_pos.2 ha).ne',
    Real.log_sqrt hb.le, Real.log_sqrt ha.le, le_sub_iff_add_le, le_div_iff₀
      (Real.sqrt_pos.2 ha)] at h
  have hs := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg a)
  rw [mul_assoc, ← pow_two, Real.sq_sqrt ha.le] at hs
  nlinarith only [hs, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

theorem weighted_sqrt {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hz : b = 0 → a * w = 0) :
    (Real.sqrt a - Real.sqrt b) ^ 2 * w ≤
      a * Real.log a * w - a * w * Real.log b - a * w + b * w := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, Real.sq_sqrt hb]
  rcases hb.eq_or_lt with he | he
  · have hw' := (mul_eq_zero.mp (hz he.symm)).resolve_left h.ne'
    simp [hw']
  have h' := mul_le_mul_of_nonneg_right (scalar_sqrt h he) hw
  linarith only [h']

theorem scalar_jump {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s) (u v : ℂ) :
    s * (q-p) * (u * v).re ≤
      (Real.sqrt p - Real.sqrt q)^2 * ‖u‖^2 + s^2 / 2 * ((p+q) * ‖v‖^2) := by
  let a := Real.sqrt p
  let b := Real.sqrt q
  have ha : a^2 = p := Real.sq_sqrt hp
  have hb : b^2 = q := Real.sq_sqrt hq
  have hc : 0 ≤ a+b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hdiff : q-p = (b-a)*(a+b) := by rw [← ha, ← hb]; ring
  have hsum : (a+b)^2 ≤ 2*(p+q) := by nlinarith only [ha,hb,sq_nonneg (a-b)]
  have h0 : |(u*v).re| ≤ ‖u‖*‖v‖ := (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
  have h1 := mul_le_mul_of_nonneg_left h0 (abs_nonneg (s * (q-p)))
  have h2 := (le_abs_self (s * (q-p) * (u*v).re)).trans ((abs_mul _ _).le.trans h1)
  rw [hdiff, abs_mul s, abs_of_pos hs, abs_mul, abs_of_nonneg hc] at h2
  have h3 := mul_le_mul_of_nonneg_right hsum (sq_nonneg (s*‖v‖))
  have h4 := sq_nonneg (|b-a| * ‖u‖ - s*(a+b)*‖v‖/2)
  rw [sub_sq, mul_pow, sq_abs] at h4
  rw [hdiff]
  change _ ≤ (a-b)^2 * ‖u‖^2 + _
  linarith only [h2,h3,h4]

end Density

end TruthMines.Results.StabilizerEnergy
