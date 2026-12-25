module

public import TruthMines.Results.Witsenhausen.Problem

/-!
# Translating a grid through a Gaussian source

All translates by t in [0,D] dominate the same subdensity. Its missing
mass is exactly the mass of (−D/2,D/2] under the original Gaussian.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal NNReal

namespace TruthMines.Results.Witsenhausen

private def pdf (σ : ℝ) : ℝ → ℝ := gaussianPDFReal 0 (σ.toNNReal ^ 2)

private def common (σ D : ℝ) (x : ℝ) : ℝ :=
  (Iic (-D/2)).indicator (pdf σ) x + (Ioi (D/2)).indicator (pdf σ) (x+D)

private lemma common_nonneg (σ D x : ℝ) : 0 ≤ common σ D x :=
  add_nonneg (indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg ..) _)
    (indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg ..) _)

private lemma common_measurable (σ D : ℝ) : Measurable (common σ D) := by
  have hp : Measurable (pdf σ) := measurable_gaussianPDFReal _ _
  exact (hp.indicator measurableSet_Iic).add
    ((hp.indicator measurableSet_Ioi).comp (measurable_id.add_const D))

private lemma common_integrable (σ D : ℝ) : Integrable (common σ D) := by
  have hp : Integrable (pdf σ) := integrable_gaussianPDFReal _ _
  exact (hp.indicator measurableSet_Iic).add ((hp.indicator measurableSet_Ioi).comp_add_right D)

private lemma pdf_anti {x y : ℝ} (σ : ℝ) (h : x^2 ≤ y^2) : pdf σ y ≤ pdf σ x := by
  simp only [pdf, gaussianPDFReal, sub_zero]
  gcongr

private lemma common_le (σ D x : ℝ) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ D) :
    common σ D x ≤ pdf σ (x+t) := by
  unfold common
  by_cases hx : x ≤ -D/2
  · rw [indicator_of_mem (show x ∈ Iic (-D/2) from hx),
      indicator_of_notMem (show x+D ∉ Ioi (D/2) by simp; linarith), add_zero]
    apply pdf_anti
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht (show 2*x+t ≤ 0 by linarith)]
  · rw [indicator_of_notMem (show x ∉ Iic (-D/2) from hx),
      indicator_of_mem (show x+D ∈ Ioi (D/2) by simp; linarith), zero_add]
    apply pdf_anti
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*x+t+D by linarith)]

private lemma pdf_bound {σ : ℝ} (hs : 0 < σ) (x : ℝ) : pdf σ x ≤ 1 / σ := by
  unfold pdf gaussianPDFReal
  rw [NNReal.coe_pow, Real.coe_toNNReal σ hs.le, sqrt_mul (by positivity), sqrt_sq hs.le,
    mul_inv_rev]
  have h : exp (-((x - 0)^2) / (2 * σ^2)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc
    _ ≤ σ⁻¹ * 1 * 1 := by
      gcongr; exact normal_factor_upper.trans (by norm_num)
    _ = _ := by ring

private lemma common_mass {σ D : ℝ} (hs : 0 < σ) (hD : 0 ≤ D) :
    1 - D / σ ≤ ∫ x, common σ D x := by
  have hp : Integrable (pdf σ) := integrable_gaussianPDFReal _ _
  have hn : (∫ x, pdf σ x) = 1 :=
    integral_gaussianPDFReal_eq_one 0 (pow_ne_zero _ (toNNReal_pos.mpr hs).ne')
  have hsum := integral_add_compl (s := Iic (-D/2)) measurableSet_Iic hp
  rw [compl_Iic, hn] at hsum
  have hab : -D/2 ≤ D/2 := by linarith
  have hpart := intervalIntegral.integral_Ioi_sub_Ioi hp.integrableOn hab
  rw [intervalIntegral.integral_of_le hab] at hpart
  have hconst : IntegrableOn (fun _ : ℝ => 1 / σ) (Ioc (-D/2) (D/2)) volume :=
    integrableOn_const (by simp)
  have hbd := setIntegral_mono_on hp.integrableOn hconst measurableSet_Ioc
    (fun x _ => pdf_bound hs x)
  rw [setIntegral_const, volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul] at hbd
  unfold common
  rw [integral_add (hp.indicator measurableSet_Iic)
    ((hp.indicator measurableSet_Ioi).comp_add_right D),
    integral_add_right_eq_self, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi]
  rw [show (D/2 - -D/2) * (1/σ) = D/σ by ring] at hbd
  linarith only [hsum, hpart, hbd]

private lemma shift_lower {σ D t : ℝ} (hs : 0 < σ) (ht : 0 ≤ t) (h : t ≤ D)
    {p : ℝ → ℝ≥0∞} (hp : Measurable p) :
    (∫⁻ x, ENNReal.ofReal (common σ D x) * p (x+t)) ≤
      ∫⁻ x, p x ∂gaussianReal 0 (σ.toNNReal ^ 2) := by
  rw [normal_integral hp 0 (pow_ne_zero _ (toNNReal_pos.mpr hs).ne')]
  rw [← lintegral_add_right_eq_self (fun x => ENNReal.ofReal (gaussianPDFReal 0 (σ.toNNReal ^ 2) x) * p x) t]
  apply lintegral_mono
  exact fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (common_le σ D x ht h)) _

/-- Average a lower bound for every grid against the common density. -/
lemma window_transfer {σ D h b : ℝ} {n : ℕ} (hs : 0 < σ) (hn : 0 < (n : ℝ))
    (hh : 0 ≤ h) (heq : D = n * h) (hb : 0 ≤ b) {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hu : ∀ x : ℝ, ENNReal.ofReal (n * b) ≤ ∑ i ∈ range n, p (x + i*h)) :
    ENNReal.ofReal ((1 - D/σ) * b) ≤ ∫⁻ x, p x ∂gaussianReal 0 (σ.toNNReal ^ 2) := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by exact_mod_cast hn.ne')
  have hD : 0 ≤ D := heq ▸ mul_nonneg hn.le hh
  have hm := (common_measurable σ D).ennreal_ofReal
  apply (ENNReal.mul_le_mul_iff_right hn' (ENNReal.natCast_ne_top _)).mp
  calc
    _ = ENNReal.ofReal (1-D/σ) * ENNReal.ofReal (n * b) := by
      rw [ENNReal.ofReal_mul' hb, ENNReal.ofReal_mul hn.le, ENNReal.ofReal_natCast, mul_left_comm]
    _ ≤ ENNReal.ofReal (∫ x, common σ D x) * ENNReal.ofReal (n * b) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (common_mass hs hD)) _
    _ = ∫⁻ x, ENNReal.ofReal (common σ D x) * ENNReal.ofReal (n * b) := by
      rw [lintegral_mul_const _ hm, ofReal_integral_eq_lintegral_ofReal
        (common_integrable _ _) (ae_of_all _ (common_nonneg _ _))]
    _ ≤ ∫⁻ x, ∑ i ∈ range n, ENNReal.ofReal (common σ D x) * p (x + i*h) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← mul_sum]
      exact mul_le_mul_right (hu x) _
    _ ≤ _ := by
      rw [lintegral_finsetSum (range n) (f := fun i x => ENNReal.ofReal (common σ D x) * p (x+i*h))
          (fun i _ => hm.mul (hp.comp (measurable_id.add_const _)))]
      refine (sum_le_sum (g := fun _ => ∫⁻ x, p x ∂gaussianReal 0 (σ.toNNReal ^ 2))
        (fun i hi => shift_lower hs (mul_nonneg (Nat.cast_nonneg i) hh) ?_ hp)).trans ?_
      · rw [heq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) hh
      · rw [sum_const, card_range, nsmul_eq_mul]

end TruthMines.Results.Witsenhausen
