import TruthMines.BoussinesqPlaneBlowup.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The envelope of a wave

`envF ℓ` is the field `1 / (cosh (a₀/ℓ) cosh (a₁/ℓ))`. It equals `1` at the label `0`, decays exponentially
on the scale `ℓ`, and is analytic with radius of order `ℓ`: its translates solve a linear equation whose
coefficients depend analytically on the translation.
-/

set_option autoImplicit false

open MeasureTheory Set Real
open scoped ENNReal NNReal ContDiff BoundedContinuousFunction

namespace TruthMines.BoussinesqPlaneBlowup

/-- The label coordinates of a point. -/
def labCo (i : Fin 2) (x : Lab) : ℝ := if i = 0 then x.1 else x.2.1

theorem continuous_labCo (i : Fin 2) : Continuous (labCo i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd

/-- The coordinates of a translation in the labels. -/
noncomputable def shiftCo (i : Fin 2) : Shifts →L[ℝ] ℝ :=
  if i = 0 then ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) else
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem labCo_add (i : Fin 2) (x : Lab) (v : Shifts) :
    labCo i (x + toLab v) = labCo i x + shiftCo i v := by
  fin_cases i <;> rfl

theorem norm_shiftCo_le (i : Fin 2) : ‖shiftCo i‖ ≤ 1 := by
  refine (shiftCo i).opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul]
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)

/-- `1 / cosh (aᵢ/ℓ)`. -/
noncomputable def sechF (i : Fin 2) (ℓ : ℝ) : BCLab :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (cosh (labCo i x / ℓ))⁻¹)
    ((continuous_cosh.comp ((continuous_labCo i).div_const ℓ)).inv₀ fun _ => (cosh_pos _).ne') 1
    fun x => by
      rw [Real.norm_of_nonneg (inv_nonneg.2 (cosh_pos _).le)]
      exact inv_le_one_of_one_le₀ (one_le_cosh _)

/-- `tanh (aᵢ/ℓ)`. -/
noncomputable def tanhF (i : Fin 2) (ℓ : ℝ) : BCLab :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => sinh (labCo i x / ℓ) * (cosh (labCo i x / ℓ))⁻¹)
    ((continuous_sinh.comp ((continuous_labCo i).div_const ℓ)).mul
      ((continuous_cosh.comp ((continuous_labCo i).div_const ℓ)).inv₀ fun _ => (cosh_pos _).ne')) 1
    fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (cosh_pos _), abs_sinh,
        ← div_eq_mul_inv, div_le_one (cosh_pos _), ← cosh_abs]
      exact (sinh_lt_cosh _).le

theorem sechF_apply (i : Fin 2) (ℓ : ℝ) (x : Lab) : sechF i ℓ x = (cosh (labCo i x / ℓ))⁻¹ := rfl

theorem tanhF_apply (i : Fin 2) (ℓ : ℝ) (x : Lab) :
    tanhF i ℓ x = sinh (labCo i x / ℓ) * (cosh (labCo i x / ℓ))⁻¹ := rfl

theorem norm_tanhF_le (i : Fin 2) (ℓ : ℝ) : ‖tanhF i ℓ‖ ≤ 1 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _

theorem sechF_nonneg (i : Fin 2) (ℓ : ℝ) (x : Lab) : 0 ≤ sechF i ℓ x := inv_nonneg.2 (cosh_pos _).le

theorem sechF_le_one (i : Fin 2) (ℓ : ℝ) (x : Lab) : sechF i ℓ x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_cosh _)

/-- `cosh ((aᵢ + vᵢ)/ℓ) / cosh (aᵢ/ℓ)` as a function of the translation `v`. -/
noncomputable def ratioF (i : Fin 2) (ℓ : ℝ) (v : Shifts) : BCLab :=
  cosh (shiftCo i v / ℓ) • (1 : BCLab) + sinh (shiftCo i v / ℓ) • tanhF i ℓ

theorem ratioF_apply (i : Fin 2) (ℓ : ℝ) (v : Shifts) (x : Lab) :
    ratioF i ℓ v x = cosh ((labCo i x + shiftCo i v) / ℓ) * (cosh (labCo i x / ℓ))⁻¹ := by
  have h := (cosh_pos (labCo i x / ℓ)).ne'
  rw [ratioF, BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.smul_apply, tanhF_apply, add_div, cosh_add]
  change cosh _ * 1 + _ = _
  rw [smul_eq_mul]
  field_simp

theorem abs_iteratedDeriv_hyp_le (n : ℕ) :
    |iteratedDeriv n cosh 0| ≤ 1 ∧ |iteratedDeriv n sinh 0| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Real.iteratedDeriv_add_one_cosh, Real.iteratedDeriv_add_one_sinh]; exact ih.symm

theorem norm_one_BC_le : ‖(1 : BCLab)‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 fun _ => by simp

theorem contDiff_ratioF (i : Fin 2) (ℓ : ℝ) : ContDiff ℝ ∞ (ratioF i ℓ) :=
  ((contDiff_cosh.comp ((shiftCo i).contDiff.div_const ℓ)).smul contDiff_const).add
    ((contDiff_sinh.comp ((shiftCo i).contDiff.div_const ℓ)).smul contDiff_const)

theorem orbitNorm_ratioF_le (i : Fin 2) {ℓ : ℝ≥0} (hℓ : 0 < ℓ) : orbitNorm ℓ (ratioF i ℓ) ≤ 6 := by
  set A : Shifts →L[ℝ] ℝ := (ℓ : ℝ)⁻¹ • shiftCo i with hA
  have h1 : ratioF i ℓ = fun v => (fun θ : ℝ => cosh θ • (1 : BCLab) + sinh θ • tanhF i ℓ) (A v) := by
    funext v
    change _ = cosh ((ℓ : ℝ)⁻¹ • shiftCo i v) • (1 : BCLab) + sinh ((ℓ : ℝ)⁻¹ • shiftCo i v) • tanhF i ℓ
    rw [ratioF, smul_eq_mul, inv_mul_eq_div]
  have h2 : ‖A‖₊ ≤ ℓ⁻¹ := by
    rw [hA, nnnorm_smul, nnnorm_inv, NNReal.nnnorm_eq]
    exact mul_le_of_le_one_right' (NNReal.coe_le_coe.1 (norm_shiftCo_le i))
  rw [h1]
  refine (orbitNorm_comp_clm_le h2 ℓ (u := fun θ : ℝ => cosh θ • (1 : BCLab) + sinh θ • tanhF i ℓ)
    ((contDiff_cosh.smul contDiff_const).add (contDiff_sinh.smul contDiff_const))).trans ?_
  exact anorm_trig_le (fun n => (abs_iteratedDeriv_hyp_le n).1) (fun n => (abs_iteratedDeriv_hyp_le n).2)
    contDiff_cosh contDiff_sinh (by rw [inv_mul_cancel₀ hℓ.ne']) norm_one_BC_le (norm_tanhF_le i ℓ)

section Field

variable (ℓ : ℝ)

theorem inv_cosh_sq_le (s : ℝ) : (cosh s)⁻¹ ^ 2 ≤ (1 + s ^ 2)⁻¹ := by
  rw [inv_pow]
  refine inv_anti₀ (by positivity) ?_
  rw [cosh_sq, ← sq_abs (sinh s), abs_sinh, ← sq_abs s]
  have h1 : |s| ≤ sinh |s| := self_le_sinh_iff.2 (abs_nonneg s)
  nlinarith [abs_nonneg s]

variable {ℓ}

theorem integrable_inv_cosh_sq (hℓ : 0 < ℓ) : Integrable fun s : ℝ => (cosh (s / ℓ))⁻¹ ^ 2 := by
  have h1 : Integrable fun s : ℝ => (1 + (s / ℓ) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_div hℓ.ne')
  refine h1.mono' (by fun_prop) (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_cosh_sq_le _

theorem integral_inv_cosh_sq_le (hℓ : 0 < ℓ) : ∫ s : ℝ, (cosh (s / ℓ))⁻¹ ^ 2 ≤ 4 * ℓ := by
  have h1 : Integrable fun s : ℝ => (1 + (s / ℓ) ^ 2)⁻¹ := integrable_inv_one_add_sq.comp_div hℓ.ne'
  calc _ ≤ ∫ s : ℝ, (1 + (s / ℓ) ^ 2)⁻¹ :=
        integral_mono (integrable_inv_cosh_sq hℓ) h1 fun s => inv_cosh_sq_le _
    _ = ℓ * π := by
        rw [Measure.integral_comp_div (fun s : ℝ => (1 + s ^ 2)⁻¹) ℓ, integral_univ_inv_one_add_sq,
          abs_of_pos hℓ, smul_eq_mul]
    _ ≤ _ := by nlinarith [pi_lt_d2]

/-- The envelope as a bounded function. -/
noncomputable def envB (ℓ : ℝ) : BCLab := sechF 0 ℓ * sechF 1 ℓ

theorem envB_apply (x : Lab) : envB ℓ x = (cosh (x.1 / ℓ))⁻¹ * (cosh (x.2.1 / ℓ))⁻¹ := rfl

theorem envB_sq (x : Lab) : envB ℓ x ^ 2 =
    (cosh (x.1 / ℓ))⁻¹ ^ 2 * ((cosh (x.2.1 / ℓ))⁻¹ ^ 2 * 1) := by
  rw [envB_apply]; ring

theorem integrable_envB_sq (hℓ : 0 < ℓ) : Integrable (fun x : Lab => envB ℓ x ^ 2) := by
  simp only [envB_sq]
  exact (integrable_inv_cosh_sq hℓ).mul_prod ((integrable_inv_cosh_sq hℓ).mul_prod
    (integrable_const (1 : ℝ)))

theorem integral_envB_sq_le (hℓ : 0 < ℓ) (h1 : ℓ ≤ 1) : ∫ x : Lab, envB ℓ x ^ 2 ≤ 16 := by
  simp only [envB_sq]
  have h2 : ∫ x : Lab, (cosh (x.1 / ℓ))⁻¹ ^ 2 * ((cosh (x.2.1 / ℓ))⁻¹ ^ 2 * 1) =
      (∫ s : ℝ, (cosh (s / ℓ))⁻¹ ^ 2) * ((∫ s : ℝ, (cosh (s / ℓ))⁻¹ ^ 2) * ∫ _ : UnitAddCircle, (1 : ℝ)) := by
    rw [← integral_prod_mul (fun s : ℝ => (cosh (s / ℓ))⁻¹ ^ 2) (fun _ : UnitAddCircle => (1 : ℝ)),
      ← integral_prod_mul (fun s : ℝ => (cosh (s / ℓ))⁻¹ ^ 2)
        (fun y : ℝ × UnitAddCircle => (cosh (y.1 / ℓ))⁻¹ ^ 2 * 1)]
    rfl
  have h3 : ∫ _ : UnitAddCircle, (1 : ℝ) = 1 := by simp
  have h4 : 0 ≤ ∫ s : ℝ, (cosh (s / ℓ))⁻¹ ^ 2 := integral_nonneg fun s => by positivity
  rw [h2, h3, mul_one]
  have h5 := integral_inv_cosh_sq_le hℓ
  nlinarith

theorem memLp_envB (hℓ : 0 < ℓ) : MemLp (envB ℓ) 2 (volume : Measure Lab) :=
  (memLp_two_iff_integrable_sq (envB ℓ).continuous.aestronglyMeasurable).2 (integrable_envB_sq hℓ)

/-- The envelope as a field. -/
noncomputable def envF (hℓ : 0 < ℓ) : WaveField :=
  WaveField.mk ((memLp_envB hℓ).toLp _) (envB ℓ) (memLp_envB hℓ).coeFn_toLp

theorem bc_envF (hℓ : 0 < ℓ) (x : Lab) : WaveField.bc (envF hℓ) x =
    (cosh (x.1 / ℓ))⁻¹ * (cosh (x.2.1 / ℓ))⁻¹ := rfl

theorem norm_envF_le (hℓ : 0 < ℓ) (h1 : ℓ ≤ 1) : ‖envF hℓ‖ ≤ 4 := by
  change max ‖(memLp_envB hℓ).toLp _‖ ‖envB ℓ‖ ≤ 4
  refine max_le ?_ ?_
  · have h2 : ‖(memLp_envB hℓ).toLp (envB ℓ)‖ ^ 2 ≤ 16 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine le_trans (le_of_eq ?_) (integral_envB_sq_le hℓ h1)
      refine integral_congr_ae ?_
      filter_upwards [(memLp_envB hℓ).coeFn_toLp] with x hx
      rw [hx]
      simp [sq]
    nlinarith [norm_nonneg ((memLp_envB hℓ).toLp (envB ℓ))]
  · refine (norm_mul_le _ _).trans ?_
    have h3 : ∀ i, ‖sechF i ℓ‖ ≤ 1 := fun i =>
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
    nlinarith [h3 0, h3 1, norm_nonneg (sechF 0 ℓ), norm_nonneg (sechF 1 ℓ)]

/-- The coefficient in the linear equation for the translates of the envelope. -/
noncomputable def envOp (ℓ : ℝ) (v : Shifts) : WaveField →L[ℝ] WaveField :=
  pmulW (ratioF 0 ℓ v * ratioF 1 ℓ v)

theorem bc_envOp (v : Shifts) (f : WaveField) (x : Lab) : WaveField.bc (envOp ℓ v f) x =
    (cosh ((labCo 0 x + shiftCo 0 v) / ℓ) * (cosh (labCo 0 x / ℓ))⁻¹) *
      (cosh ((labCo 1 x + shiftCo 1 v) / ℓ) * (cosh (labCo 1 x / ℓ))⁻¹) * WaveField.bc f x := by
  rw [envOp, bc_pmulW, BoundedContinuousFunction.mul_apply, ratioF_apply, ratioF_apply]

theorem envOp_shift_env (hℓ : 0 < ℓ) (v : Shifts) : envOp ℓ v (shift v (envF hℓ)) = envF hℓ :=
  WaveField.ext fun x => by
    rw [bc_envOp, WaveField.bc_shift_apply, bc_envF, bc_envF]
    change _ * ((cosh (labCo 0 (x + toLab v) / ℓ))⁻¹ * (cosh (labCo 1 (x + toLab v) / ℓ))⁻¹) =
      (cosh (labCo 0 x / ℓ))⁻¹ * (cosh (labCo 1 x / ℓ))⁻¹
    rw [labCo_add, labCo_add]
    have h0 := (cosh_pos ((labCo 0 x + shiftCo 0 v) / ℓ)).ne'
    have h1 := (cosh_pos ((labCo 1 x + shiftCo 1 v) / ℓ)).ne'
    field_simp

/-- Multiplication by the inverse ratio. -/
noncomputable def envInv (ℓ : ℝ) (v : Shifts) : WaveField →L[ℝ] WaveField :=
  pmulW (shift v (ratioF 0 ℓ (-v) * ratioF 1 ℓ (-v)))

theorem bc_envInv (v : Shifts) (f : WaveField) (x : Lab) : WaveField.bc (envInv ℓ v f) x =
    (cosh (labCo 0 x / ℓ) * (cosh ((labCo 0 x + shiftCo 0 v) / ℓ))⁻¹) *
      (cosh (labCo 1 x / ℓ) * (cosh ((labCo 1 x + shiftCo 1 v) / ℓ))⁻¹) * WaveField.bc f x := by
  rw [envInv, bc_pmulW, shift_BC_apply, BoundedContinuousFunction.mul_apply, ratioF_apply,
    ratioF_apply, labCo_add, labCo_add, map_neg, map_neg, add_neg_cancel_right, add_neg_cancel_right]

theorem exists_equiv_envOp (v : Shifts) :
    ∃ e : WaveField ≃L[ℝ] WaveField, (e : WaveField →L[ℝ] WaveField) = envOp ℓ v := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse (envOp ℓ v) (envInv ℓ v) (fun f => ?_) fun f => ?_, rfl⟩
  all_goals
    refine WaveField.ext fun x => ?_
    simp only [bc_envOp, bc_envInv]
    have h0 := (cosh_pos ((labCo 0 x + shiftCo 0 v) / ℓ)).ne'
    have h1 := (cosh_pos ((labCo 1 x + shiftCo 1 v) / ℓ)).ne'
    have h2 := (cosh_pos (labCo 0 x / ℓ)).ne'
    have h3 := (cosh_pos (labCo 1 x / ℓ)).ne'
    field_simp

theorem envOp_zero : envOp ℓ 0 = ContinuousLinearMap.id ℝ WaveField := by
  ext1 f
  refine WaveField.ext fun x => ?_
  rw [bc_envOp, map_zero, map_zero, add_zero, add_zero, mul_inv_cancel₀ (cosh_pos _).ne',
    mul_inv_cancel₀ (cosh_pos _).ne', one_mul, one_mul]
  rfl

theorem contDiff_envOp : ContDiff ℝ ∞ (envOp ℓ) :=
  pmulW.contDiff.comp ((contDiff_ratioF 0 ℓ).mul (contDiff_ratioF 1 ℓ))

theorem orbitNorm_envOp_le {ℓ : ℝ≥0} (hℓ : 0 < ℓ) : orbitNorm ℓ (envOp ℓ) ≤ 36 := by
  have h1 : ‖pmulW‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (LinearMap.mkContinuous₂_norm_le _ zero_le_one _)
  have h2 : ‖ContinuousLinearMap.mul ℝ BCLab‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ BCLab)
  have h3 : orbitNorm ℓ (fun v => ratioF 0 ℓ v * ratioF 1 ℓ v) ≤ 1 * 6 * 6 := by
    refine (orbitNorm_bilin_le ℓ (ContinuousLinearMap.mul ℝ BCLab) (contDiff_ratioF 0 ℓ)
      (contDiff_ratioF 1 ℓ)).trans ?_
    gcongr
    exacts [orbitNorm_ratioF_le 0 hℓ, orbitNorm_ratioF_le 1 hℓ]
  refine (orbitNorm_clm_comp_le ℓ pmulW ((contDiff_ratioF 0 ℓ).mul (contDiff_ratioF 1 ℓ))).trans
    ((mul_le_mul' h1 h3).trans ?_)
  norm_num

theorem envF_analytic {ℓ : ℝ≥0} (hℓ : 0 < ℓ) (h1 : ℓ ≤ 1) :
    IsSmooth (envF (NNReal.coe_pos.2 hℓ)) ∧ anorm (ℓ / 72) (envF (NNReal.coe_pos.2 hℓ)) ≤ 8 := by
  set f := envF (NNReal.coe_pos.2 hℓ)
  have h2 : orbitNorm (ℓ / 72) (fun v => envOp ℓ v -
      (ContinuousLinearEquiv.refl ℝ WaveField : WaveField →L[ℝ] WaveField)) ≤ 1 / 2 := by
    have h3 := orbitNorm_sub_const_le hℓ (div_le_self zero_le (by norm_num : (1 : ℝ≥0) ≤ 72))
      (contDiff_envOp (ℓ := ℓ))
    rw [envOp_zero] at h3
    refine h3.trans ((mul_le_mul_right (orbitNorm_envOp_le hℓ) _).trans ?_)
    rw [div_div_cancel_left' hℓ.ne', show (36 : ℝ≥0∞) = ((36 : ℝ≥0) : ℝ≥0∞) by norm_num,
      ← ENNReal.coe_mul, show ((72 : ℝ≥0)⁻¹ * 36) = 1 / 2 by
        rw [inv_mul_eq_div]; norm_num]
    norm_num
  have h4 : ‖((ContinuousLinearEquiv.refl ℝ WaveField).symm : WaveField →L[ℝ] WaveField)‖₊ ≤ 1 :=
    NNReal.coe_le_coe.1 ContinuousLinearMap.norm_id_le
  obtain ⟨h, hs, hh, hb⟩ := exists_orbit_solution (ContinuousLinearEquiv.refl ℝ WaveField) h4
    (contDiff_envOp (ℓ := ℓ)) exists_equiv_envOp (by rw [ENNReal.coe_one, one_mul]; exact h2)
    (contDiff_const (c := f))
  have h5 : orb f = h := by
    funext v
    obtain ⟨e, he⟩ := exists_equiv_envOp (ℓ := (ℓ : ℝ)) v
    refine e.injective ?_
    change (e : WaveField →L[ℝ] WaveField) (orb f v) = (e : WaveField →L[ℝ] WaveField) (h v)
    rw [he, hh v]
    exact envOp_shift_env _ v
  refine ⟨by unfold IsSmooth; rw [h5]; exact hs, ?_⟩
  unfold anorm
  rw [h5]
  refine hb.trans ?_
  rw [orbitNorm_const, ENNReal.coe_one, mul_one]
  calc 2 * ‖f‖ₑ ≤ 2 * 4 := by
        gcongr
        rw [← ofReal_norm, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp]
        exact ENNReal.ofReal_le_ofReal (norm_envF_le _ (by exact_mod_cast h1))
    _ = 8 := by norm_num

end Field

end TruthMines.BoussinesqPlaneBlowup
