import TruthMines.BoussinesqPlaneBlowup.IncrementEnvelope
import TruthMines.BoussinesqPlaneBlowup.ImproveMajorant

/-!
# A majorant for the force of a wave

The envelope of width `ℓ` is at most the square of the envelope of width `2 ℓ`. One factor is a
bounded and square integrable majorant, the other one is exponentially small away from the centre.
A field whose values are below a multiple of a majorant has a small norm.
-/

set_option autoImplicit false

open MeasureTheory Set Real
open scoped ENNReal NNReal

namespace TruthMines.BoussinesqPlaneBlowup

/-- A field with values below a multiple of a majorant has a small norm. -/
theorem norm_le_of_majorant {G : ℝ × ℝ → ℝ} {M Y : ℝ} (hG : ImproveMajorant G M) (hM : 1 ≤ M)
    (hY : 0 ≤ Y) {f : WaveField}
    (h : ∀ (a b : ℝ) (z : UnitAddCircle), |WaveField.bc f (a, b, z)| ≤ Y * G (a, b)) :
    ‖f‖ ≤ Y * M := by
  have hYM : 0 ≤ Y * M := by positivity
  rw [WaveField.norm_eq]
  refine max_le ?_ ((BoundedContinuousFunction.norm_le hYM).2 fun x => ?_)
  · have h1 : eLpNorm (WaveField.bc f) 2 (volume : Measure Lab) ^ 2 ≤
        ENNReal.ofReal (Y * M) ^ 2 := by
      have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((Y * G p) ^ 2) :=
        ((hG.measurable.const_mul Y).pow_const 2).ennreal_ofReal
      have hi : Integrable fun p : ℝ × ℝ => (Y * G p) ^ 2 := by
        simp only [mul_pow]; exact hG.integrable.const_mul _
      rw [improve_eLpNorm_two_sq (WaveField.bc f).continuous.aestronglyMeasurable,
        improve_lintegral_lab ((WaveField.bc f).continuous.measurable.enorm.pow_const 2)]
      calc _ ≤ ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ _ : UnitAddCircle, ENNReal.ofReal ((Y * G (a, b)) ^ 2) := by
            refine lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun z => ?_
            change ‖WaveField.bc f (a, b, z)‖ₑ ^ 2 ≤ _
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            gcongr
            exact h a b z
        _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal ((Y * G (a, b)) ^ 2) := by
            simp only [lintegral_const, measure_univ, mul_one]
        _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((Y * G p) ^ 2) :=
            (lintegral_prod _ hm.aemeasurable).symm
        _ = ENNReal.ofReal (∫ p : ℝ × ℝ, (Y * G p) ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal hi
              (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
        _ ≤ _ := by
            rw [← ENNReal.ofReal_pow hYM]
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [mul_pow]
            rw [integral_const_mul]
            have h2 := hG.integral_le
            have h3 : M ≤ M ^ 2 := by nlinarith
            gcongr
            exact h2.trans h3
    have h2 := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1
    rw [Lp.norm_def, eLpNorm_congr_ae (WaveField.l2_ae f)]
    exact ENNReal.toReal_le_of_le_ofReal hYM h2
  · refine (h x.1 x.2.1 x.2.2).trans ?_
    gcongr
    exact hG.le _

/-- The envelope at twice the width. -/
noncomputable def incEnv (ℓ : ℝ) (a : ℝ × ℝ) : ℝ :=
  (cosh (a.1 / (2 * ℓ)))⁻¹ * (cosh (a.2 / (2 * ℓ)))⁻¹

theorem inv_cosh_nonneg (s : ℝ) : 0 ≤ (cosh s)⁻¹ := inv_nonneg.2 (cosh_pos s).le

theorem inv_cosh_le_one (s : ℝ) : (cosh s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_cosh s)

theorem inv_cosh_le_exp (s : ℝ) : (cosh s)⁻¹ ≤ 2 * exp (-|s|) := by
  have h1 : exp |s| ≤ 2 * cosh s := by
    rw [← cosh_abs, cosh_eq]; linarith [exp_pos (-|s|)]
  rw [exp_neg, ← div_eq_mul_inv, inv_le_comm₀ (cosh_pos s) (by positivity), inv_div]
  linarith

theorem inv_cosh_le_sq (s : ℝ) : (cosh s)⁻¹ ≤ (cosh (s / 2))⁻¹ ^ 2 := by
  rw [inv_pow]
  refine inv_anti₀ (pow_pos (cosh_pos _) 2) ?_
  have h1 := cosh_two_mul (s / 2)
  have h2 := cosh_sq (s / 2)
  rw [show 2 * (s / 2) = s by ring] at h1
  nlinarith [sq_nonneg (sinh (s / 2))]

theorem incEnv_nonneg (ℓ : ℝ) (a : ℝ × ℝ) : 0 ≤ incEnv ℓ a :=
  mul_nonneg (inv_cosh_nonneg _) (inv_cosh_nonneg _)

theorem incEnv_le_one (ℓ : ℝ) (a : ℝ × ℝ) : incEnv ℓ a ≤ 1 :=
  (mul_le_of_le_one_right (inv_cosh_nonneg _) (inv_cosh_le_one _)).trans (inv_cosh_le_one _)

theorem bc_envF_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Lab) : 0 ≤ WaveField.bc (envF hℓ) x :=
  mul_nonneg (inv_cosh_nonneg _) (inv_cosh_nonneg _)

theorem bc_envF_le_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : ℝ) (z : UnitAddCircle) :
    WaveField.bc (envF hℓ) (a, b, z) ≤ incEnv ℓ (a, b) * incEnv ℓ (a, b) := by
  have h1 : ∀ s : ℝ, s / (2 * ℓ) = s / ℓ / 2 := fun s => by rw [mul_comm, div_div]
  have h2 := inv_cosh_le_sq (a / ℓ)
  have h3 := inv_cosh_le_sq (b / ℓ)
  rw [bc_envF, incEnv]
  simp only [h1]
  calc _ ≤ (cosh (a / ℓ / 2))⁻¹ ^ 2 * (cosh (b / ℓ / 2))⁻¹ ^ 2 :=
        mul_le_mul h2 h3 (inv_cosh_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem bc_envF_le {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : ℝ) (z : UnitAddCircle) :
    WaveField.bc (envF hℓ) (a, b, z) ≤ incEnv ℓ (a, b) :=
  (bc_envF_le_sq hℓ a b z).trans (mul_le_of_le_one_right (incEnv_nonneg _ _) (incEnv_le_one _ _))

/-- Away from the centre the envelope is exponentially small. -/
theorem incEnv_far {ℓ r a b : ℝ} (hℓ : 0 < ℓ) (h : ¬(|a| ≤ r ∧ |b| ≤ r)) :
    incEnv ℓ (a, b) ≤ 2 * exp (-(r / (4 * ℓ))) := by
  have key : ∀ s : ℝ, r < |s| → (cosh (s / (2 * ℓ)))⁻¹ ≤ 2 * exp (-(r / (4 * ℓ))) := fun s hs => by
    refine (inv_cosh_le_exp _).trans ?_
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ℓ)]
    have h1 : r / (4 * ℓ) ≤ |s| / (2 * ℓ) :=
      div_le_div₀ (abs_nonneg s) hs.le (by positivity) (by linarith)
    linarith [exp_le_exp.2 (neg_le_neg h1)]
  rcases not_and_or.1 h with h1 | h1
  · exact (mul_le_of_le_one_right (inv_cosh_nonneg _) (inv_cosh_le_one _)).trans
      (key a (not_le.1 h1))
  · exact (mul_le_of_le_one_left (inv_cosh_nonneg _) (inv_cosh_le_one _)).trans
      (key b (not_le.1 h1))

theorem measurable_incEnv (ℓ : ℝ) : Measurable (incEnv ℓ) := by
  have h : Continuous (incEnv ℓ) := by
    unfold incEnv
    exact ((continuous_cosh.comp (by fun_prop)).inv₀ fun _ => (cosh_pos _).ne').mul
      ((continuous_cosh.comp (by fun_prop)).inv₀ fun _ => (cosh_pos _).ne')
  exact h.measurable

theorem incEnv_sq (ℓ : ℝ) (a : ℝ × ℝ) : incEnv ℓ a ^ 2 =
    (cosh (a.1 / (2 * ℓ)))⁻¹ ^ 2 * (cosh (a.2 / (2 * ℓ)))⁻¹ ^ 2 := mul_pow _ _ _

theorem integrable_incEnv_sq {ℓ : ℝ} (hℓ : 0 < ℓ) : Integrable fun a => incEnv ℓ a ^ 2 := by
  simp only [incEnv_sq]
  exact (integrable_inv_cosh_sq (by positivity)).mul_prod (integrable_inv_cosh_sq (by positivity))

theorem integral_incEnv_sq_le {ℓ : ℝ} (hℓ : 0 < ℓ) (h1 : ℓ ≤ 1) : ∫ a, incEnv ℓ a ^ 2 ≤ 64 := by
  simp only [incEnv_sq]
  have h2 : ∫ a : ℝ × ℝ, (cosh (a.1 / (2 * ℓ)))⁻¹ ^ 2 * (cosh (a.2 / (2 * ℓ)))⁻¹ ^ 2 =
      (∫ s : ℝ, (cosh (s / (2 * ℓ)))⁻¹ ^ 2) * ∫ s : ℝ, (cosh (s / (2 * ℓ)))⁻¹ ^ 2 :=
    integral_prod_mul (fun s : ℝ => (cosh (s / (2 * ℓ)))⁻¹ ^ 2)
      fun s : ℝ => (cosh (s / (2 * ℓ)))⁻¹ ^ 2
  have h4 : 0 ≤ ∫ s : ℝ, (cosh (s / (2 * ℓ)))⁻¹ ^ 2 := integral_nonneg fun s => by positivity
  have h5 := integral_inv_cosh_sq_le (by positivity : 0 < 2 * ℓ)
  rw [h2]
  nlinarith

/-- A multiple of the envelope is a majorant. -/
theorem improveMajorant_incEnv {ℓ : ℝ} (hℓ : 0 < ℓ) (h1 : ℓ ≤ 1) {c M : ℝ} (hc : 0 ≤ c)
    (hM : c ≤ M) (hM' : 64 * c ^ 2 ≤ M) : ImproveMajorant (fun a => c * incEnv ℓ a) M := by
  refine ⟨(measurable_incEnv ℓ).const_mul c, fun a => mul_nonneg hc (incEnv_nonneg _ _),
    fun a => (mul_le_of_le_one_right hc (incEnv_le_one _ _)).trans hM, ?_, ?_⟩
  · simp only [mul_pow]; exact (integrable_incEnv_sq hℓ).const_mul _
  · simp only [mul_pow]
    rw [integral_const_mul]
    have h2 := integral_incEnv_sq_le hℓ h1
    nlinarith [sq_nonneg c]

end TruthMines.BoussinesqPlaneBlowup
