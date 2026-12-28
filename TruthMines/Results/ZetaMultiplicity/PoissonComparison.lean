module

public import TruthMines.Results.ZetaMultiplicity.Horizontal
public import TruthMines.Results.ZetaMultiplicity.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Comparing a horizontal increment with the Poisson kernel

Moving far enough to the right makes the comparison as precise as
desired. The first logarithmic derivative lets us move back in steps
of two, with a bounded loss per step.
-/

@[expose] public noncomputable section

open Finset Filter Complex

namespace TruthMines.ZetaMultiplicity

variable {a t : ℝ} {z : ℂ}

private lemma compare_logs {x y : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) (hy : 0 < y)
    (h : y^2 = x^2 + 4*(a+1)) :
    (2 - 8/a) * (a / x^2) ≤ Real.log y - Real.log x ∧
      Real.log y - Real.log x ≤ (2 + 8/a) * (a / x^2) := by
  have hp : 0 < a := by linarith
  have hq : 0 < x := by linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < x^2 / y^2 by positivity)
  have hu := Real.log_le_sub_one_of_pos (show 0 < y^2 / x^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl hu
  norm_num at hl hu
  have he : x^2 / y^2 + 4*(a+1)/y^2 = 1 := by rw [← add_div, ← h, div_self (by positivity)]
  have he' : y^2 / x^2 = 1 + 4*(a+1)/x^2 := by rw [h, add_div, div_self (by positivity)]
  constructor
  · have hb : (2*(a+1))/y^2 ≤ Real.log y - Real.log x := by
      linarith [show 4*(a+1)/y^2 = 2*(2*(a+1)/y^2) by ring]
    refine le_trans ?_ hb
    rw [← mul_div_assoc, sub_mul, div_mul_cancel₀ _ hp.ne', div_le_div_iff₀ (by positivity) (by positivity), h]
    nlinarith
  · have hb : Real.log y - Real.log x ≤ (2*(a+1))/x^2 := by
      linarith [show 4*(a+1)/x^2 = 2*(2*(a+1)/x^2) by ring]
    refine hb.trans ?_
    rw [← mul_div_assoc, add_mul, div_mul_cancel₀ _ hp.ne']
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Test at horizontal distance a from the line. -/
def poissonTest (a t : ℝ) (z : ℂ) : ℝ := poisson a (t - z.im)

private def baseline (z : ℂ) : ℝ := 2 * (Real.log ‖-2 - z‖ - Real.log ‖-1 - z‖)

private lemma compare_test (hz : z.re = 1/2) (ha : 1 ≤ a) (t : ℝ) :
    (2 - 8/a) * poissonTest a t z ≤ logarithmicTest (site a t) z - baseline z ∧
    logarithmicTest (site a t) z - baseline z ≤ (2 + 8/a) * poissonTest a t z := by
  have he : (site a t-z).re = a := by simp; linarith
  have hf : (site a t+2-z).re = a+2 := by norm_num; linarith
  have hx : ‖site a t-z‖^2 = a^2 + (t-z.im)^2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, he, sub_im, site_im, sq, sq]
  have hy : ‖site a t + 2 - z‖^2 = ‖site a t - z‖^2 + 4*(a+1) := by
    rw [hx, ← normSq_eq_norm_sq, normSq_apply, hf, sub_im]
    norm_num
    ring
  rw [logarithmicTest, rise, baseline, add_sub_cancel_right, poissonTest, poisson, ← hx]
  exact compare_logs ha (he.ge.trans (re_le_norm _)) (by linarith [re_le_norm (site a t+2-z)]) hy

private lemma baseline_bounds (hz : z.re = 1/2) :
    0 ≤ baseline z ∧ baseline z ≤ logarithmicTest (site 1 2) z := by
  have hl := sq_norm_sub_sq_re (-1-z)
  have hr := sq_norm_sub_sq_re (-2-z)
  have hu := sq_norm_sub_sq_re (site 1 2-z)
  have hv := sq_norm_sub_sq_re (site 1 2+2-z)
  have hp := abs_re_le_norm (-1-z)
  have hq := re_le_norm (site 1 2-z)
  norm_num [hz] at hl hr hu hv hp hq
  rw [baseline, logarithmicTest, rise]
  constructor
  · apply mul_nonneg (by norm_num)
    exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by nlinarith [norm_nonneg (-2-z)]))
  · apply le_add_of_nonneg_left
    exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by nlinarith [norm_nonneg (site 1 2+2-z)]))

variable (K : Type) [Field K] [NumberField K]

/-- Comparison up to a bounded error, uniform in t for each fixed distance. -/
theorem poisson_comparison (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2) (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → ∀ᶠ R : ℝ in atTop,
      (2 - 8/a) * tested (multiplicity K) R (poissonTest a t) ≤ Module.finrank ℚ K * Real.log t + C ∧
      Module.finrank ℚ K * Real.log t - C ≤ (2 + 8/a) * tested (multiplicity K) R (poissonTest a t) := by
  obtain ⟨C,h⟩ := tested_rise K ha
  obtain ⟨D,hd⟩ := tested_rise K (le_refl 1)
  refine ⟨C + (D + Module.finrank ℚ K * Real.log 2), fun t ht => ?_⟩
  filter_upwards [h t ht, hd 2 le_rfl] with R hc hb
  have he : 0 ≤ tested (multiplicity K) R baseline := by
    rw [zeta_tested]
    exact sum_nonneg fun z hz => mul_nonneg (by exact_mod_cast multiplicity_nonneg K z)
      (baseline_bounds (line z ((mem_diskZeros K R z).mp hz).2)).1
  have h₀ := tested_mono K R (u := baseline) (v := logarithmicTest (site 1 2))
    fun z hz => (baseline_bounds (line z hz)).2
  have h₁ := tested_mono K R (u := fun z => (2 - 8/a) * poissonTest a t z)
    (v := fun z => logarithmicTest (site a t) z - baseline z)
    fun z hz => (compare_test (line z hz) ha t).1
  have h₂ := tested_mono K R (v := fun z => (2 + 8/a) * poissonTest a t z)
    (u := fun z => logarithmicTest (site a t) z - baseline z)
    fun z hz => (compare_test (line z hz) ha t).2
  rw [tested_mul, tested_sub] at h₁ h₂
  constructor <;> linarith [abs_le.mp hb, abs_le.mp hc]

private theorem jet_one (hz : z.re = 1/2) (a t : ℝ) :
    jetKernel 1 (site a t) z = poissonTest a t z - poissonTest (a+2) t z := by
  have he (x : ℝ) : fejer 1 (site x t - z)⁻¹ = poissonTest x t z := by
    have hr : (site x t-z).re = x := by rw [sub_re, site_re, hz]; ring
    simp only [fejer, sum_range_one, Nat.cast_one, Nat.cast_zero, sub_zero, zero_add, pow_one, one_mul,
      inv_re, normSq_apply, hr, sub_im, site_im, poissonTest, poisson, sq]
  rw [jetKernel, ← site_add, he, he]

theorem poisson_transport (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → ∀ᶠ R : ℝ in atTop,
      |tested (multiplicity K) R (poissonTest 2 t) -
        tested (multiplicity K) R (poissonTest (2+2*n) t)| ≤ C := by
  obtain ⟨C,_,h⟩ := tested_jet K
  induction n with
  | zero => exact ⟨0, fun t _ => Eventually.of_forall fun R => by simp⟩
  | succ n ih =>
    obtain ⟨D,hd⟩ := ih
    let a : ℝ := 2+2*n
    refine ⟨D + C * 4, fun t ht => ?_⟩
    have ha : 3/2 ≤ (site a t).re := by simp [a]; linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    have hb : 2 ≤ |(site a t).im| := by rw [site_im]; exact ht.trans (le_abs_self _)
    filter_upwards [hd t ht, h 1 le_rfl _ ha hb] with R hD hC
    have he : tested (multiplicity K) R (jetKernel 1 (site a t)) =
        tested (multiplicity K) R (poissonTest a t) -
          tested (multiplicity K) R (poissonTest (a+2) t) := by
      rw [← tested_sub, zeta_tested, zeta_tested]
      exact sum_congr rfl fun z hz => by rw [jet_one (line z ((mem_diskZeros K R z).mp hz).2)]
    rw [he, pow_one, Nat.cast_one, mul_one] at hC
    rw [show (2 : ℝ)+2*(↑(n+1 : ℕ) : ℝ) = a+2 by unfold a; push_cast; ring]
    exact (abs_sub_le _ _ _).trans (add_le_add hD hC)

end TruthMines.ZetaMultiplicity
