module

public import TruthMines.Results.PostHocOraclePowerLoss.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Smooth decreasing approximations to the two-prefix alternative -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace TruthMines.Results.PostHocOraclePowerLoss

open TruthMines.Core.Probability.NeymanPearson

private noncomputable def smoothPrefix (n : ℕ) (j x : ℝ) : ℝ :=
  Real.sigmoid (((n : ℝ) + 1) * (j - x))

private lemma smoothPrefix_lim {j x : ℝ} (hx : x ≠ j) :
    Tendsto (fun n => smoothPrefix n j x) atTop (𝓝 (prefixTest j x)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rcases lt_or_gt_of_ne hx with h | h
  · simpa [smoothPrefix, prefixTest, h, Function.comp_def] using
      Real.tendsto_sigmoid_atTop.comp (hn.atTop_mul_const (sub_pos.mpr h))
  · simpa [smoothPrefix, prefixTest, not_lt.mpr h.le, Function.comp_def] using
      Real.tendsto_sigmoid_atBot.comp (hn.atTop_mul_const_of_neg (sub_neg.mpr h))

/-- Strictly decreasing smooth positive probability densities approximate the extremal step
density in the null law's L¹ norm. -/
theorem exists_smooth_density {l h ε : ℝ} (hl : 0 < l) (hlh : l < h) (hh : h ≤ 1)
    (hε : 0 < ε) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ StrictAnti f ∧
      (∀ x, 0 < f x) ∧ Integrable f unitLaw ∧ (∫ x, f x ∂unitLaw) = 1 ∧
      (∫ x, |f x - stepDensity l h x| ∂unitLaw) < ε := by
  have h₁ : 0 < 2*l := by positivity
  have h₂ : 0 < 2*h := by linarith
  let g (n : ℕ) (x : ℝ) := smoothPrefix n l x / (2*l) + smoothPrefix n h x / (2*h)
  let C := 1/(2*l) + 1/(2*h)
  have hg_pos (n : ℕ) (x : ℝ) : 0 < g n x := add_pos
    (div_pos (Real.sigmoid_pos _) h₁) (div_pos (Real.sigmoid_pos _) h₂)
  have hg_le (n : ℕ) (x : ℝ) : g n x ≤ C := add_le_add
    (div_le_div_of_nonneg_right (Real.sigmoid_le_one _) h₁.le)
    (div_le_div_of_nonneg_right (Real.sigmoid_le_one _) h₂.le)
  have hstep (x : ℝ) : stepDensity l h x ∈ Icc 0 C :=
    ⟨add_nonneg (div_nonneg (prefix_mem l x).1 h₁.le) (div_nonneg (prefix_mem h x).1 h₂.le),
     add_le_add (div_le_div_of_nonneg_right (prefix_mem l x).2 h₁.le)
       (div_le_div_of_nonneg_right (prefix_mem h x).2 h₂.le)⟩
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) := by
    apply ContDiff.of_le (n := ω) _ le_top
    dsimp [g, smoothPrefix]
    fun_prop
  have hg_int (n : ℕ) : Integrable (g n) unitLaw :=
    (integrable_const C).mono' (hg_smooth n).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_pos (hg_pos n x)] using hg_le n x)
  have hg_lim : ∀ᵐ x ∂unitLaw, Tendsto (fun n => g n x) atTop (𝓝 (stepDensity l h x)) := by
    apply ae_restrict_of_ae
    filter_upwards [(volume : Measure ℝ).ae_ne l, (volume : Measure ℝ).ae_ne h] with x hxl hxh
    exact ((smoothPrefix_lim hxl).div_const _).add ((smoothPrefix_lim hxh).div_const _)
  let Z (n : ℕ) := ∫ x, g n x ∂unitLaw
  have hZ : Tendsto Z atTop (𝓝 1) := by
    rw [← integral_stepDensity hl hlh hh]
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hg_int n).aestronglyMeasurable) (integrable_const _) _ hg_lim
    exact fun n => ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs, abs_of_pos (hg_pos n x)] using hg_le n x
  let G (n : ℕ) (x : ℝ) := g n x / max (Z n) (1/2)
  have hden (n : ℕ) : (0 : ℝ) < max (Z n) (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right ..)
  have hG_lim : ∀ᵐ x ∂unitLaw, Tendsto (fun n => G n x) atTop (𝓝 (stepDensity l h x)) := by
    filter_upwards [hg_lim] with x hx
    have e : max (1 : ℝ) (1/2) = 1 := by norm_num
    have hd : Tendsto (fun n => max (Z n) (1/2 : ℝ)) atTop (𝓝 1) := by
      simpa only [e] using hZ.max (tendsto_const_nhds (x := (1/2 : ℝ)))
    simpa only [G, Pi.div_def, div_one] using hx.div hd one_ne_zero
  have hG_le (n : ℕ) (x : ℝ) : G n x ≤ 2*C := by
    have hC : 0 ≤ C := (hg_pos n x).le.trans (hg_le n x)
    refine (div_le_iff₀ (hden n)).mpr ?_
    nlinarith [hg_le n x, mul_le_mul_of_nonneg_right (le_max_right (Z n) (1/2 : ℝ)) hC]
  have hsmeas : Measurable (stepDensity l h) :=
    ((prefix_measurable l).div_const _).add ((prefix_measurable h).div_const _)
  have hL : Tendsto (fun n => ∫ x, |G n x - stepDensity l h x| ∂unitLaw) atTop (𝓝 0) := by
    have hlim : ∀ᵐ x ∂unitLaw, Tendsto (fun n => |G n x - stepDensity l h x|) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [hG_lim] with x hx
      simpa using (hx.sub_const (stepDensity l h x)).abs
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun n x => |G n x - stepDensity l h x|) (μ := unitLaw) (f := fun _ => (0 : ℝ))
      (fun _ => 3*C)
      (fun n => (continuous_abs.measurable.comp (((hg_smooth n).continuous.measurable.div_const (max (Z n) (1/2))).sub hsmeas)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => by
        have hG0 : 0 ≤ G n x := div_nonneg (hg_pos n x).le (hden n).le
        have hC : 0 ≤ C := (hstep x).1.trans (hstep x).2
        change ‖|G n x - stepDensity l h x|‖ ≤ 3*C
        simp only [Real.norm_eq_abs, abs_abs]
        exact abs_le.mpr ⟨by linarith [(hstep x).2], by linarith [hG_le n x, (hstep x).1]⟩)
      hlim
  obtain ⟨n, hn, hn'⟩ := ((hL.eventually_lt_const hε).and
    (hZ.eventually_const_lt (show (1/2 : ℝ) < 1 by norm_num))).exists
  refine ⟨G n, (hg_smooth n).div_const _, ?_, fun x => div_pos (hg_pos n x) (hden n),
    (hg_int n).div_const _, ?_, hn⟩
  · intro x y hxy
    apply div_lt_div_of_pos_right _ (hden n)
    have hlt (j : ℝ) : smoothPrefix n j y < smoothPrefix n j x :=
      Real.sigmoid_strictMono (mul_lt_mul_of_pos_left (by linarith) (by positivity))
    exact add_lt_add (div_lt_div_of_pos_right (hlt l) h₁) (div_lt_div_of_pos_right (hlt h) h₂)
  · dsimp only [G]
    rw [integral_div, max_eq_left hn'.le]
    exact div_self (show Z n ≠ 0 by linarith)

end TruthMines.Results.PostHocOraclePowerLoss
