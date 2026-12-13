import TruthMines.ExceptionalAbc.Comparison
import TruthMines.ExceptionalAbc.Logistic

/-!
# Controlling the losses in the finite-word construction

For fixed positive slack the number of cost levels and the number of
possible exponent sums are polynomial in the prime cutoff. Both fit in
the exponential margin provided by the extra scale.
-/

open Filter Real
noncomputable section

namespace ExceptionalAbc

variable {ε X : ℝ}

def scale (ε X : ℝ) : ℝ := exp (4 * ε - 1) * X

lemma log_scale (ε : ℝ) (hx : 0 < X) : log (scale ε X) + 1 - ε = log X + 3 * ε := by
  rw [scale, log_mul (exp_pos _).ne' hx.ne', log_exp]
  ring

private lemma eventually_log_cube (hε : 0 < ε) (he : ε < 1 / 4) :
    ∀ᶠ X : ℝ in atTop, 5 * (log X)^3 < ε * (1 - ε) * X := by
  have h : Tendsto (fun X : ℝ => log X ^ 3 / X) atTop (nhds 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have h₁ : 0 < 1 - ε := by linarith
  filter_upwards [h.eventually_lt_const (by positivity : 0 < ε * (1 - ε) / 5),
    eventually_gt_atTop (0 : ℝ)] with X hX hpos
  linarith only [(div_lt_iff₀ hpos).mp hX]

private lemma eventually_log_log (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ X : ℝ in atTop, log (log X) - c ≤ ε * log X := by
  have h : Tendsto (fun X : ℝ => log X / X) atTop (nhds 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  apply tendsto_log_atTop.eventually (p := fun y => log y - c ≤ ε * y)
  filter_upwards [h.eventually_lt_const (by positivity : 0 < ε / 2),
    eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-2 * c / ε)] with y h₁ h₂ h₃
  linarith only [(div_lt_iff₀ h₂).mp h₁, (div_lt_iff₀ hε).mp h₃]

private lemma margin (hε : 0 < ε) (he : ε < 1 / 4) (hx : 8 ≤ X)
    (hl : 1 ≤ log X) (hlarge : 1 + 1 / ε ≤ X)
    (hc : 5 * (log X)^3 < ε * (1 - ε) * X)
    {n : ℝ} (hn : (1 - ε) * X ≤ n * (log X)^2) (hn' : n ≤ X) :
    1 ≤ ε * n ∧ 4 * (n * (scale ε X)^2 + 1) * (1 + 1 / ε) < exp (ε * n) := by
  have hx' : 0 < X := by linarith
  have hl' : 0 < log X := by linarith
  have hlog : 5 * log X < ε * n := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (log X)^2 by positivity)
    linarith only [hc, mul_le_mul_of_nonneg_left hn hε.le]
  have hs : scale ε X ≤ X := by
    have h : exp (4 * ε - 1) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact mul_le_of_le_one_left hx'.le h
  have hs' : 0 ≤ scale ε X := mul_nonneg (exp_pos _).le hx'.le
  have hX₃ : 1 ≤ X ^ 3 := one_le_pow₀ (by linarith)
  refine ⟨by linarith, ?_⟩
  calc
    _ ≤ 4 * (X * X ^ 2 + 1) * X := by gcongr
    _ ≤ 4 * (X ^ 3 + X ^ 3) * X := by rw [← pow_succ']; gcongr
    _ = 8 * X ^ 4 := by ring
    _ ≤ X * X ^ 4 := by gcongr
    _ = exp (5 * log X) := by
      conv_rhs => rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hx']
      ring
    _ < _ := exp_lt_exp.mpr hlog

/-- Simultaneous size conditions at a sufficiently large prime cutoff. -/
theorem eventually_parameters (hε : 0 < ε) (he : ε < 1 / 4) (A : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      A < log X ∧ 1 ≤ scale ε X ∧
      log (log X) - log (factor ε * ε * (1 - ε)) ≤ ε * log X ∧
      (∀ n : ℝ, (1 - ε) * X ≤ n * (log X)^2 → n ≤ X →
        1 ≤ ε * n ∧ 4 * (n * (scale ε X)^2 + 1) * (1 + 1 / ε) < exp (ε * n)) ∧
      ∃ (d : ℕ) (w : Fin d → ℕ) (t : Fin d → ℝ),
        (∀ j, 0 < w j) ∧ (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, (w j : ℝ)) ≤ (scale ε X)^2 ∧
        exp (log (scale ε X) + 1 - ε) ≤
          ∑ a : Letter w, exp (-(price w t a.1 / scale ε X)) := by
  have hscale : Tendsto (scale ε) atTop atTop :=
    tendsto_id.const_mul_atTop (exp_pos _)
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop A),
    hscale.eventually (eventually_ge_atTop (1 : ℝ)), eventually_log_log hε
    (log (factor ε * ε * (1 - ε))), eventually_ge_atTop (8 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1 + 1 / ε),
    eventually_log_cube hε he, hscale.eventually (Logistic.exists_blocks hε)]
    with X hX hs hj hx hl hlarge hc hb
  exact ⟨hX, hs, hj, fun _ => margin hε he hx hl hlarge hc, hb⟩

end ExceptionalAbc
