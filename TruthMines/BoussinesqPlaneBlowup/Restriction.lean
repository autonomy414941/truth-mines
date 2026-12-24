import TruthMines.BoussinesqPlaneBlowup.Directions

/-!
# Restriction of the phase to a linear function of the labels

A finished stage is a field in the labels `a` and one phase `z`. Setting `z = m · a` gives a field that
does not depend on the phase. The restriction is a sum of two averages over the phase, one of the field
and one of its phase derivative, so it is bounded on fields. A derivative of the restriction in a label
direction is the restriction of the full derivative `∂_i + m_i ∂_z`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩

/-- The two kernels on the circle. -/
noncomputable def phaseKer (i : Fin 2) (y : UnitAddCircle) : ℝ :=
  cut i (AddCircle.measurableEquivIoc 1 0 y : Ioc (0 : ℝ) (0 + 1))

theorem measurable_phaseKer (i : Fin 2) : Measurable (phaseKer i) :=
  (continuous_cut i).measurable.comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable)

theorem abs_phaseKer_le (i : Fin 2) (y : UnitAddCircle) : |phaseKer i y| ≤ 1 := by
  refine abs_cut_le i ?_
  have h := (AddCircle.measurableEquivIoc 1 0 y : Ioc (0 : ℝ) (0 + 1)).2
  exact ⟨h.1.le, by simpa using h.2⟩

theorem phaseKer_coe (i : Fin 2) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    phaseKer i (s : UnitAddCircle) = cut i s := by
  have h : (AddCircle.measurableEquivIoc 1 0 (s : UnitAddCircle) : Ioc (0 : ℝ) (0 + 1)) =
      ⟨s, by simpa using hs⟩ := by
    have h2 := (AddCircle.measurableEquivIoc 1 0).apply_symm_apply
      (⟨s, by simpa using hs⟩ : Ioc (0 : ℝ) (0 + 1))
    exact h2
  rw [phaseKer, h]

/-- The point with labels of `x` and phase `m · a + y`. -/
def slide (m : Fin 2 → ℝ) (x : Lab) (y : UnitAddCircle) : Lab :=
  (x.1, x.2.1, ((m 0 * x.1 + m 1 * x.2.1 : ℝ) : UnitAddCircle) + y)

theorem continuous_slide (m : Fin 2 → ℝ) : Continuous fun p : Lab × UnitAddCircle => slide m p.1 p.2 := by
  unfold slide
  have h : Continuous fun p : Lab × UnitAddCircle =>
      ((m 0 * p.1.1 + m 1 * p.1.2.1 : ℝ) : UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)
  fun_prop

theorem lintegral_slide (m : Fin 2 → ℝ) {g : Lab → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Lab, ∫⁻ y : UnitAddCircle, g (slide m x y) = ∫⁻ x, g x := by
  have hm : Measurable fun p : Lab × UnitAddCircle => g (slide m p.1 p.2) :=
    hg.comp (continuous_slide m).measurable
  have hF : Measurable fun x : Lab => ∫⁻ y : UnitAddCircle, g (slide m x y) :=
    hm.lintegral_prod_right'
  rw [Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun a => ?_
  have hF' : Measurable fun q : ℝ × UnitAddCircle => ∫⁻ y : UnitAddCircle, g (slide m (a, q) y) :=
    hF.comp measurable_prodMk_left
  have hg' : Measurable fun q : ℝ × UnitAddCircle => g (a, q) := hg.comp measurable_prodMk_left
  rw [Measure.volume_eq_prod, lintegral_prod _ hF'.aemeasurable, lintegral_prod _ hg'.aemeasurable]
  refine lintegral_congr fun b => ?_
  have h1 : ∀ z : UnitAddCircle, ∫⁻ y : UnitAddCircle, g (slide m (a, b, z) y) =
      ∫⁻ y : UnitAddCircle, g (a, b, y) := fun z =>
    lintegral_add_left_eq_self (fun y : UnitAddCircle => g (a, b, y))
      ((m 0 * a + m 1 * b : ℝ) : UnitAddCircle)
  simp only [h1, lintegral_const, measure_univ, mul_one]

/-- An average over the phase, started at the phase `m · a`. -/
noncomputable def phaseAvg (i : Fin 2) (m : Fin 2 → ℝ) (h : BCLab) (x : Lab) : ℝ :=
  ∫ y : UnitAddCircle, phaseKer i y * h (slide m x y)

theorem integrable_phaseAvg (i : Fin 2) (m : Fin 2 → ℝ) (h : BCLab) (x : Lab) :
    Integrable fun y : UnitAddCircle => phaseKer i y * h (slide m x y) := by
  refine Integrable.of_bound (C := ‖h‖) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact ((measurable_phaseKer i).mul (h.continuous.measurable.comp
      ((continuous_slide m).measurable.comp measurable_prodMk_left))).aestronglyMeasurable
  · rw [norm_mul]
    calc _ ≤ 1 * ‖h‖ := by
          gcongr
          exacts [abs_phaseKer_le i y, h.norm_coe_le_norm _]
      _ = ‖h‖ := one_mul _

theorem abs_phaseAvg_le (i : Fin 2) (m : Fin 2 → ℝ) (h : BCLab) (x : Lab) :
    ‖phaseAvg i m h x‖ ≤ ‖h‖ := by
  refine (norm_integral_le_of_norm_le_const (C := ‖h‖) (Filter.Eventually.of_forall fun y => ?_)).trans
    (le_of_eq (by simp))
  rw [norm_mul]
  calc _ ≤ 1 * ‖h‖ := by
        gcongr
        exacts [abs_phaseKer_le i y, h.norm_coe_le_norm _]
    _ = ‖h‖ := one_mul _

theorem continuous_phaseAvg (i : Fin 2) (m : Fin 2 → ℝ) (h : BCLab) :
    Continuous (phaseAvg i m h) := by
  refine continuous_of_dominated (bound := fun _ => ‖h‖)
    (fun x => (integrable_phaseAvg i m h x).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun y => ?_)
  · rw [norm_mul]
    calc _ ≤ 1 * ‖h‖ := by
          gcongr
          exacts [abs_phaseKer_le i y, h.norm_coe_le_norm _]
      _ = ‖h‖ := one_mul _
  · exact continuous_const.mul (h.continuous.comp
      ((continuous_slide m).comp (Continuous.prodMk_left y)))

theorem eLpNorm_phaseAvg_le (i : Fin 2) (m : Fin 2 → ℝ) (h : BCLab) :
    eLpNorm (phaseAvg i m h) 2 volume ≤ eLpNorm h 2 volume := by
  have key : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ),
      AEStronglyMeasurable f μ → eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ :=
    fun μ f hf => by
      have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero hf
      simpa using this
  have h1 : ∀ x, ‖phaseAvg i m h x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y : UnitAddCircle, ‖h (slide m x y)‖ₑ ^ (2 : ℝ) := fun x => by
    have hc : Continuous fun y : UnitAddCircle => h (slide m x y) :=
      h.continuous.comp ((continuous_slide m).comp (Continuous.prodMk_right x))
    have h2 : ‖phaseAvg i m h x‖ₑ ≤ eLpNorm (fun y : UnitAddCircle => h (slide m x y)) 1 volume := by
      rw [eLpNorm_one_eq_lintegral_enorm hc.aestronglyMeasurable]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
      rw [enorm_mul]
      calc _ ≤ 1 * ‖h (slide m x y)‖ₑ := by
            gcongr
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (abs_phaseKer_le i y)
        _ = _ := one_mul _
    have h3 := h2.trans (eLpNorm_le_eLpNorm_of_exponent_le (one_le_two)
      (f := fun y : UnitAddCircle => h (slide m x y)))
    rw [← key _ _ hc.aestronglyMeasurable]
    gcongr
  have h4 : eLpNorm (phaseAvg i m h) 2 volume ^ (2 : ℝ) ≤ eLpNorm h 2 volume ^ (2 : ℝ) := by
    rw [key _ _ (continuous_phaseAvg i m h).aestronglyMeasurable,
      key _ _ h.continuous.aestronglyMeasurable]
    refine (lintegral_mono h1).trans (le_of_eq ?_)
    exact lintegral_slide m (g := fun x => ‖h x‖ₑ ^ (2 : ℝ))
      (h.continuous.measurable.enorm.pow_const _)
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp h4

theorem memLp_bc (f : WaveField) : MemLp (WaveField.bc f) 2 (volume : Measure Lab) :=
  (Lp.memLp (WaveField.l2 f)).ae_eq (WaveField.l2_ae f)

theorem memLp_phaseAvg (i : Fin 2) (m : Fin 2 → ℝ) (f : WaveField) :
    MemLp (phaseAvg i m (WaveField.bc f)) 2 (volume : Measure Lab) :=
  (eLpNorm_phaseAvg_le i m _).trans_lt (memLp_bc f)

/-- An average over the phase as a field. -/
noncomputable def restrField (i : Fin 2) (m : Fin 2 → ℝ) (f : WaveField) : WaveField :=
  WaveField.mk ((memLp_phaseAvg i m f).toLp _)
    (BoundedContinuousFunction.ofNormedAddCommGroup (phaseAvg i m (WaveField.bc f))
      (continuous_phaseAvg i m _) ‖WaveField.bc f‖ (abs_phaseAvg_le i m _))
    (MemLp.coeFn_toLp _)

theorem bc_restrField (i : Fin 2) (m : Fin 2 → ℝ) (f : WaveField) (x : Lab) :
    WaveField.bc (restrField i m f) x =
      ∫ y : UnitAddCircle, phaseKer i y * WaveField.bc f (slide m x y) := rfl

theorem norm_restrField_le (i : Fin 2) (m : Fin 2 → ℝ) (f : WaveField) :
    ‖restrField i m f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, WaveField.norm_eq]
  refine max_le ?_ ?_
  · refine le_trans ?_ (WaveField.norm_l2_le f)
    change ‖(memLp_phaseAvg i m f).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_ae (WaveField.l2_ae f)]
    exact ENNReal.toReal_mono (memLp_bc f).ne (eLpNorm_phaseAvg_le i m _)
  · refine le_trans ?_ (WaveField.norm_bc_le f)
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (continuous_phaseAvg i m _)
      (norm_nonneg _) (abs_phaseAvg_le i m _)

/-- The averages over the phase as bounded operators on fields. -/
noncomputable def restrL (i : Fin 2) (m : Fin 2 → ℝ) : WaveField →L[ℝ] WaveField :=
  LinearMap.mkContinuous
    { toFun := restrField i m
      map_add' := fun f g => WaveField.ext fun x => by
        rw [bc_add_apply, bc_restrField, bc_restrField, bc_restrField,
          ← integral_add (integrable_phaseAvg i m _ x) (integrable_phaseAvg i m _ x)]
        simp only [bc_add_apply, mul_add]
      map_smul' := fun c f => WaveField.ext fun x => by
        rw [RingHom.id_apply, bc_smul_apply, bc_restrField, bc_restrField, ← integral_const_mul]
        simp only [bc_smul_apply, mul_left_comm] }
    1 (norm_restrField_le i m)

theorem bc_restrL (i : Fin 2) (m : Fin 2 → ℝ) (f : WaveField) (x : Lab) :
    WaveField.bc (restrL i m f) x =
      ∫ y : UnitAddCircle, phaseKer i y * WaveField.bc f (slide m x y) := rfl

theorem norm_restrL_apply_le (i : Fin 2) (m : Fin 2 → ℝ) (f : WaveField) :
    ‖restrL i m f‖ ≤ ‖f‖ := (norm_restrField_le i m f).trans_eq (one_mul _)

/-- The direction in which a field moves when its restriction moves in the direction `v`. -/
def lift3 (m : Fin 2 → ℝ) : Shifts →ₗ[ℝ] Shifts where
  toFun v := (v.1, v.2.1, m 0 * v.1 + m 1 * v.2.1)
  map_add' v w := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change m 0 * (v.1 + w.1) + m 1 * (v.2.1 + w.2.1) = _
    simp only [Prod.snd_add]; ring
  map_smul' c v := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change m 0 * (c * v.1) + m 1 * (c * v.2.1) = c * (m 0 * v.1 + m 1 * v.2.1)
    ring

/-- The operator `lift3` as a continuous linear map. -/
noncomputable def lift3L (m : Fin 2 → ℝ) : Shifts →L[ℝ] Shifts := LinearMap.toContinuousLinearMap (lift3 m)

theorem lift3L_apply (m : Fin 2 → ℝ) (v : Shifts) :
    lift3L m v = (v.1, v.2.1, m 0 * v.1 + m 1 * v.2.1) := rfl

theorem slide_add (m : Fin 2 → ℝ) (x : Lab) (y : UnitAddCircle) (v : Shifts) :
    slide m (x + toLab v) y = slide m x y + toLab (lift3L m v) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change ((m 0 * (x.1 + v.1) + m 1 * (x.2.1 + v.2.1) : ℝ) : UnitAddCircle) + y =
    (((m 0 * x.1 + m 1 * x.2.1 : ℝ) : UnitAddCircle) + y) +
      ((m 0 * v.1 + m 1 * v.2.1 : ℝ) : UnitAddCircle)
  have h : m 0 * (x.1 + v.1) + m 1 * (x.2.1 + v.2.1) =
      (m 0 * x.1 + m 1 * x.2.1) + (m 0 * v.1 + m 1 * v.2.1) := by ring
  rw [h, AddCircle.coe_add]
  abel

theorem restrL_shift (i : Fin 2) (m : Fin 2 → ℝ) (v : Shifts) (f : WaveField) :
    restrL i m (shift (lift3L m v) f) = shift v (restrL i m f) := WaveField.ext fun x => by
  rw [WaveField.bc_shift_apply, bc_restrL, bc_restrL]
  simp only [WaveField.bc_shift_apply, slide_add]

/-- The two averages recover the value at the phase `m · a`. -/
theorem restrL_add_restrL (m : Fin 2 → ℝ) {f : WaveField} (hf : IsSmooth f) (x : Lab) :
    WaveField.bc (restrL 0 m f) x + WaveField.bc (restrL 1 m (dir (ax 2) f)) x =
      WaveField.bc f (slide m x 0) := by
  set E : WaveField →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ (slide m x 0)).comp WaveField.bc with hE
  have hEa : ∀ g, E g = WaveField.bc g (slide m x 0) := fun g => rfl
  have h1 : ∀ (i : Fin 2) (g : WaveField), IsSmooth g →
      WaveField.bc (restrL i m g) x = E (mean (cut i) (ax 2) g) := by
    intro i g hg
    have hc : Continuous fun s : ℝ => cut i s • shift (s • ax 2) g :=
      (continuous_cut i).smul ((continuous_shift_of_isSmooth hg).comp (by fun_prop))
    rw [mean, ← E.intervalIntegral_comp_comm (hc.intervalIntegrable _ _), bc_restrL,
      ← UnitAddCircle.integral_preimage 0, zero_add, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    change _ = E (cut i s • shift (s • ax 2) g)
    rw [phaseKer_coe i hs, map_smul, smul_eq_mul, hEa, WaveField.bc_shift_apply]
    congr 2
    have e1 : s • ax 2 = (0, 0, s) := by simp [ax]
    rw [e1]
    refine Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm ?_)
    change _ = _ + (0 : UnitAddCircle) + (s : UnitAddCircle)
    rw [add_zero]
    rfl
  have h2 := sum_mean hf (ax 2)
  rw [Fin.sum_univ_two] at h2
  rw [h1 0 f hf, h1 1 _ (hf.dir _), ← map_add, ← hEa]
  exact congrArg E h2

end TruthMines.BoussinesqPlaneBlowup
