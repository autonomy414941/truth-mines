module

public import TruthMines.Results.PostHocOraclePowerLoss.SmoothApproximation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Smooth experiments attaining the minimax supremum in the limit -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace TruthMines.Results.PostHocOraclePowerLoss

open TruthMines.Core.Probability.NeymanPearson

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem weighted_test_integrable {μ : Measure Ω} {f φ : Ω → ℝ} (hf : Integrable f μ)
    (hm : Measurable φ) (hv : ∀ x, φ x ∈ Icc 0 1) :
    Integrable (fun x => f x * φ x) μ := by
  simpa only [mul_comm] using integrable_test_mul hm hv hf

private theorem weighted_test_distance {μ : Measure Ω} {f g φ : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hm : Measurable φ) (hv : ∀ x, φ x ∈ Icc 0 1) :
    |(∫ x, f x * φ x ∂μ) - ∫ x, g x * φ x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
  have If := weighted_test_integrable hf hm hv
  have Ig := weighted_test_integrable hg hm hv
  rw [← integral_sub If Ig]
  calc
    _ ≤ ∫ x, |f x * φ x - g x * φ x| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := by
      apply integral_mono (If.sub Ig).abs (hf.sub hg).abs
      intro x
      change |f x * φ x - g x * φ x| ≤ |f x - g x|
      rw [← sub_mul, abs_mul, abs_of_nonneg (hv x).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hv x).2

private theorem integral_densityLaw {P : Measure Ω} {f : Ω → ℝ} (hfm : Measurable f)
    (hf : ∀ x, 0 ≤ f x) (φ : Ω → ℝ) :
    ∫ x, φ x ∂P.withDensity (fun x => ENNReal.ofReal (f x)) = ∫ x, f x * φ x ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) φ]
  simp [ENNReal.toReal_ofReal, hf]

/-- A normalized positive density defines a probability law equivalent to its reference law. -/
theorem densityLaw_probability_equivalent {P : Measure Ω} {f : Ω → ℝ} (hfm : Measurable f)
    (hpos : ∀ x, 0 < f x) (hfi : Integrable f P) (hnorm : ∫ x, f x ∂P = 1) :
    let Q := P.withDensity fun x => ENNReal.ofReal (f x)
    IsProbabilityMeasure Q ∧ P ≪ Q ∧ Q ≪ P := by
  refine ⟨⟨?_⟩, withDensity_absolutelyContinuous' hfm.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hpos x)).ne'), withDensity_absolutelyContinuous ..⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun x => (hpos x).le), hnorm,
    ENNReal.ofReal_one]

private theorem step_prefix_low {l h : ℝ} (hl : 0 < l) (hlh : l < h) (hh : h ≤ 1) :
    (∫ x, stepDensity l h x * prefixTest l x ∂unitLaw) = (1+l/h)/2 := by
  have heq (x : ℝ) : stepDensity l h x * prefixTest l x =
      (1/(2*l) + 1/(2*h)) * prefixTest l x := by
    by_cases hx : x < l
    · simp [stepDensity, prefixTest, hx, hx.trans hlh]
    · simp [stepDensity, prefixTest, hx]
  simp_rw [heq]
  rw [integral_const_mul, integral_prefix hl.le (hlh.le.trans hh)]
  field_simp [hl.ne', (hl.trans hlh).ne']

private theorem step_prefix_high {l h : ℝ} (hl : 0 < l) (hlh : l < h) (hh : h ≤ 1) :
    (∫ x, stepDensity l h x * prefixTest h x ∂unitLaw) = 1 := by
  rw [← integral_stepDensity hl hlh hh]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x < h
    · simp [prefixTest, hx]
    · have hx' : ¬ x < l := fun H => hx (H.trans hlh)
      simp [stepDensity, prefixTest, hx, hx']

private theorem step_power_sum {l h : ℝ} (hl : 0 < l) (hlh : l < h) (hh : h ≤ 1)
    {E : ℝ → ℝ} (hE : IsScore unitLaw E) :
    (∫ x, stepDensity l h x * min 1 (l * E x) ∂unitLaw) +
    (∫ x, stepDensity l h x * min 1 (h * E x) ∂unitLaw) ≤ 1+l/h := by
  let a := 1 / (2*l) + 1 / (2*h)
  let b := 1 / (2*h)
  let u := (1+l/h)/2
  have hh₀ : 0 < h := hl.trans hlh
  have hla : a * l = u := by dsimp [a,u]; field_simp [hl.ne', hh₀.ne']
  have hhb : b * (l+h) = u := by dsimp [b,u]; field_simp [hh₀.ne']; ring
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hL := score_test hE hl.le
  have hH := score_test hE hh₀.le
  rw [← integral_add (weighted_test_integrable (stepDensity_integrable l h) hL.1 hL.2.1)
    (weighted_test_integrable (stepDensity_integrable l h) hH.1 hH.2.1)]
  calc
    _ ≤ ∫ x, a * prefixTest l x + u * E x ∂unitLaw := by
      apply integral_mono ((weighted_test_integrable (stepDensity_integrable l h) hL.1 hL.2.1).add
        (weighted_test_integrable (stepDensity_integrable l h) hH.1 hH.2.1))
        (((integrable_unit (prefix_measurable l) (prefix_mem l)).const_mul a).add (hE.2.2.1.const_mul u))
      intro x
      change stepDensity l h x * min 1 (l * E x) + stepDensity l h x * min 1 (h * E x) ≤
        a * prefixTest l x + u * E x
      by_cases hxl : x < l
      · have hd : stepDensity l h x = a := by simp [stepDensity, a, prefixTest, hxl, hxl.trans hlh]
        rw [hd]
        have hx : prefixTest l x = 1 := by simp [prefixTest, hxl]
        calc
          _ ≤ a * (l*E x) + a*1 := by gcongr <;> apply_rules [min_le_right, min_le_left]
          _ = _ := by rw [hx, ←hla]; ring
      · have hx : prefixTest l x = 0 := by simp [prefixTest, hxl]
        by_cases hxh : x < h
        · have hd : stepDensity l h x = b := by simp [stepDensity, prefixTest, hxl, hxh, b]
          calc
            _ ≤ b * (l*E x) + b*(h*E x) := by rw [hd]; gcongr <;> apply min_le_right
            _ = _ := by rw [hx, ←hhb]; ring
        · have hd : stepDensity l h x = 0 := by simp [stepDensity, prefixTest, hxl, hxh]
          simpa [hd, hx] using mul_nonneg hu (hE.2.1 x)
    _ = a*l + u*(∫ x, E x ∂unitLaw) := by
      rw [integral_add ((integrable_unit (prefix_measurable l) (prefix_mem l)).const_mul a) (hE.2.2.1.const_mul u),
        integral_const_mul, integral_const_mul, integral_prefix hl.le (hlh.le.trans hh)]
    _ ≤ 1+l/h := by rw [hla]; linarith [mul_le_mul_of_nonneg_left hE.2.2.2 hu, show 2*u = 1+l/h by dsimp [u]; ring]

/-- Smooth, positive, strictly decreasing alternative densities on the unit interval
approach the same minimax lower bound as the three-point laws. -/
theorem smooth_lower {l h ε : ℝ} (hl : 0 < l) (hlh : l < h) (hh : h ≤ 1) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ StrictAnti f ∧ (∀ x, 0 < f x) ∧ Integrable f unitLaw ∧
      (∫ x, f x ∂unitLaw) = 1 ∧
      let Q := unitLaw.withDensity fun x => ENNReal.ofReal (f x)
      ∀ E, IsScore unitLaw E → (1-l/h)/4 - ε ≤
        max (oracle unitLaw Q l - power Q E l) (oracle unitLaw Q h - power Q E h) := by
  obtain ⟨f, hs, ha, hp, hi, hn, herr⟩ := exists_smooth_density hl hlh hh (show 0 < ε/2 by linarith)
  refine ⟨f, hs, ha, hp, hi, hn, ?_⟩
  let Q := unitLaw.withDensity fun x => ENNReal.ofReal (f x)
  have hQ : IsProbabilityMeasure Q := (densityLaw_probability_equivalent hs.continuous.measurable hp hi hn).1
  change ∀ E, IsScore unitLaw E → (1-l/h)/4 - ε ≤
    max (oracle unitLaw Q l - power Q E l) (oracle unitLaw Q h - power Q E h)
  intro E hE
  have err (φ : ℝ → ℝ) (hm : Measurable φ) (hv : ∀ x, φ x ∈ Icc 0 1) :
      |(∫ x, φ x ∂Q) - ∫ x, stepDensity l h x * φ x ∂unitLaw| < ε/2 := by
    rw [integral_densityLaw hs.continuous.measurable (fun x => (hp x).le)]
    exact (weighted_test_distance hi (stepDensity_integrable l h) hm hv).trans_lt herr
  have prefix_oracle (j : ℝ) (hj : 0 ≤ j) (hj' : j ≤ 1) :
      (∫ x, stepDensity l h x * prefixTest j x ∂unitLaw) - ε/2 ≤ oracle unitLaw Q j := by
    have htest : IsTest unitLaw j (prefixTest j) :=
      ⟨prefix_measurable j, prefix_mem j, (integral_prefix hj hj').le⟩
    have := (abs_lt.mp (err (prefixTest j) (prefix_measurable j) (prefix_mem j))).1
    linarith [le_oracle (Q := Q) htest]
  have cap_power (j : ℝ) (hj : 0 ≤ j) :
      power Q E j ≤ (∫ x, stepDensity l h x * min 1 (j * E x) ∂unitLaw) + ε/2 := by
    have htest := score_test hE hj
    have := (abs_lt.mp (err _ htest.1 htest.2.1)).2
    unfold power
    linarith
  have hL := prefix_oracle l hl.le (hlh.le.trans hh)
  have hH := prefix_oracle h (hl.trans hlh).le hh
  rw [step_prefix_low hl hlh hh] at hL
  rw [step_prefix_high hl hlh hh] at hH
  change _ ≤ max (oracle unitLaw Q l - power Q E l) (oracle unitLaw Q h - power Q E h)
  have h₁ := le_max_left (oracle unitLaw Q l - power Q E l) (oracle unitLaw Q h - power Q E h)
  have h₂ := le_max_right (oracle unitLaw Q l - power Q E l) (oracle unitLaw Q h - power Q E h)
  linarith [cap_power l hl.le, cap_power h (hl.trans hlh).le, step_power_sum hl hlh hh hE]

end TruthMines.Results.PostHocOraclePowerLoss
