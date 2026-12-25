module

public import TruthMines.Results.Autoconvolution.Level

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

private lemma change_var (f : ℝ → ℝ) (hR : 0 < R) :
    (∫ x, f (R*x)) = R⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hR), smul_eq_mul]

private lemma scaled (hf : Prob f R) (hR : 0 < R) :
    Prob (fun x => R * f (R*x)) 1 := by
  obtain ⟨k, hk, fk⟩ := hf.bd
  have hs : Within (fun x => R * f (R*x)) 1 := by
    intro x hx
    have hh : R < |R*x| := by
      rw [abs_mul, abs_of_pos hR]
      exact lt_mul_of_one_lt_right hR hx
    simp [hf.supp _ hh]
  refine ⟨⟨measurable_const.mul (hf.meas.comp (measurable_const.mul measurable_id)),
    ⟨R*k, by positivity, ?_⟩, 1, hs⟩, fun _ => mul_nonneg hR.le (hf.nn _), hs, ?_⟩
  · intro x
    rw [abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (fk _) hR.le
  · rw [integral_const_mul, change_var f hR, hf.mass, mul_one, mul_inv_cancel₀ hR.ne']

private lemma scaled_sc (f : ℝ → ℝ) (hR : 0 < R) (x : ℝ) :
    selfConv (fun t => R * f (R*t)) x = R * selfConv f (R*x) := by
  have he : ∀ t, R * f (R*t) * (R * f (R*(x-t))) =
      R^2 * (f (R*t) * f (R*x-R*t)) := by
    intro t
    rw [mul_sub]
    ring
  unfold selfConv conv
  simp_rw [he, integral_const_mul]
  rw [change_var (fun y => f y * f (R*x-y)) hR]
  field_simp

lemma scaled_level (p : ℝ) (hf : Prob f R) (hR : 0 < R) :
    base p ≤ R ^ (p-1) * energy p f := by
  apply (base_le p (scaled hf hR)).trans_eq
  unfold energy
  simp_rw [scaled_sc f hR, Real.mul_rpow hR.le (hf.sc _), integral_const_mul]
  rw [change_var (fun t => selfConv f t ^ p) hR, Real.rpow_sub_one hR.ne']
  ring

def rate (p : ℝ) : ℝ := base p * (p-1)

lemma rate_pos (hp : 2 < p) : 0 < rate p :=
  mul_pos (base_pos hp) (by linarith)

/-- A support loss of d costs at most d times the slope at unit scale.
For inward moves this gives the matching one-sided gain. -/
lemma support_bound (hp : 2 < p) (hf : Prob f R) (hR : 0 < R) :
    base p - rate p * (R-1) ≤ energy p f := by
  have hi : 2 - R ≤ R⁻¹ := by
    rw [← one_div, le_div_iff₀ hR]
    nlinarith [sq_nonneg (R-1)]
  have he := tangent (p := p-1) (by linarith) zero_le_one (inv_pos.mpr hR).le
  rw [Real.one_rpow, Real.one_rpow, mul_one, Real.inv_rpow hR.le] at he
  have hb : 1 - (p-1)*(R-1) ≤ (R ^ (p-1))⁻¹ := by
    linarith only [he, mul_le_mul_of_nonneg_left hi (show 0 ≤ p-1 by linarith)]
  calc
    _ = base p * (1-(p-1)*(R-1)) := by unfold rate; ring
    _ ≤ base p * (R ^ (p-1))⁻¹ := mul_le_mul_of_nonneg_left hb (base_pos hp).le
    _ ≤ _ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hR _), mul_comm]
      exact scaled_level p hf hR

end TruthMines.Results.Autoconvolution
