module

public import TruthMines.Results.PlanarSlicing.AnalyticField

/-!
# Uniform exponential moments in the direction variable

The two exponential tilts have mean one. Their arguments stay in the
sector of half-angle π/3, so their real parts control their moduli.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

private lemma angular_tilt (hh : 0 < h) (hg : Bounded g) (x : ℂ)
    {b : ℝ} (hb : |b| ≤ 1/60) :
    (∫ z, exp (b * field h g z ⟪x,z⟫) ∂directions) ≤ 2 := by
  let F (z : ℂ) := Complex.exp ((b:ℂ) * complexField h g x z)
  have H := complexField_regular hh hg x
  have ha : DiffContOnCl ℂ F (ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact ⟨(H.differentiableOn.const_mul (b:ℂ)).cexp,
      (continuousOn_const.mul H.continuousOn).cexp⟩
  have hc : ContinuousOn F (closedBall 0 |1|) := by
    have := ha.continuousOn
    rwa [closure_ball _ (by norm_num)] at this
  have hm : Measurable (complexField h g x) := by
    have := hg.continuous
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    unfold Function.uncurry analyticSlope factor shift radius
    apply Measurable.stronglyMeasurable
    fun_prop
  have hi := angular_integrable hc
  have hav : (∫ z, (F z).re ∂directions) = 1 := by
    refine (integral_re hi).trans ?_
    rw [angular (by unfold F; fun_prop), ha.circleAverage]
    simp [F, complexField_zero]
  have hri : Integrable (fun z => (F z).re) directions :=
    angular_integrable (Complex.continuous_re.comp_continuousOn hc)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
    (hri.const_mul 2) ?_).trans (by rw [integral_const_mul, hav, mul_one])
  filter_upwards [unit_ae] with z hz
  have hi' : |b * (complexField h g x z).im| ≤ π/3 := by
    rw [abs_mul]
    exact (mul_le_mul hb (complexField_im hh hg x hz) (abs_nonneg _) (by norm_num)).trans
      (le_of_eq (by ring))
  have hh' := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hi'
  rw [cos_abs, cos_pi_div_three] at hh'
  simp only [F, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero,
    complexField_re hh hg x hz]
  nlinarith only [mul_le_mul_of_nonneg_left hh'
    (exp_pos (b * field h g z ⟪x,z⟫)).le]

theorem angular_exp (hh : 0 < h) (hg : Bounded g) (x : ℂ) :
    (∫ z, exp (|field h g z ⟪x,z⟫|/60) ∂directions) ≤ 4 := by
  have hi (b : ℝ) : Integrable (fun z => exp (b * field h g z ⟪x,z⟫)) directions := by
    have hc : Continuous (fun z => field h g z ⟪x,z⟫) :=
      (field_continuous hh hg).comp (show Continuous (fun z => (z, ⟪x,z⟫)) by fun_prop)
    exact angular_integrable (continuous_const.mul hc).rexp.continuousOn
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
    ((hi (1/60)).add (hi (-(1/60)))) ?_).trans ?_
  · refine ae_of_all _ fun z => ?_
    simp only [Pi.add_apply]
    rcases le_total 0 (field h g z ⟪x,z⟫) with h0|h0
    · rw [abs_of_nonneg h0, one_div, inv_mul_eq_div]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h0, neg_div, neg_mul, one_div, inv_mul_eq_div]
      exact le_add_of_nonneg_left (exp_pos _).le
  simp only [Pi.add_apply]
  rw [integral_add (hi _) (hi _)]
  exact (add_le_add (angular_tilt hh hg x (b := 1/60) (by norm_num))
    (angular_tilt hh hg x (b := -(1/60)) (by norm_num))).trans (by norm_num)

end TruthMines.Results.PlanarSlicing
