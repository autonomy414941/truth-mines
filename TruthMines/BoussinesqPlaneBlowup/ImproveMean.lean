import TruthMines.BoussinesqPlaneBlowup.Directions
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral

/-!
# The mean over the phase

The mean over the phase is a bounded operator on fields. It commutes with translations, its values
do not depend on the phase, and a field differs from its mean by at most the size of its derivative
in the phase.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TruthMines.BoussinesqPlaneBlowup

open WaveField

theorem improve_toLab_apply (v : Shifts) : toLab v = (v.1, v.2.1, (v.2.2 : UnitAddCircle)) := rfl

instance improve_isProbabilityMeasure_phase :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

theorem improve_continuous_phase (g : BCLab) (a b : ℝ) :
    Continuous fun s : UnitAddCircle => g (a, b, s) :=
  g.continuous.comp (by fun_prop)

theorem improve_integrable_phase (g : BCLab) (a b : ℝ) :
    Integrable fun s : UnitAddCircle => g (a, b, s) :=
  Integrable.of_bound (improve_continuous_phase g a b).aestronglyMeasurable ‖g‖
    (Filter.Eventually.of_forall fun _ => g.norm_coe_le_norm _)

/-- The mean of a bounded continuous function over the phase. -/
noncomputable def zavgBC (g : BCLab) : BCLab :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Lab => ∫ s : UnitAddCircle, g (x.1, x.2.1, s))
    (by
      have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure UnitAddCircle))
        (f := fun (x : Lab) (s : UnitAddCircle) => g (x.1, x.2.1, s))
        (g.continuous.comp (by fun_prop)) isCompact_univ
      simpa only [Measure.restrict_univ] using h)
    ‖g‖ (fun x => (norm_integral_le_of_norm_le_const (C := ‖g‖)
      (Filter.Eventually.of_forall fun s => g.norm_coe_le_norm _)).trans (by simp))

theorem zavgBC_apply (g : BCLab) (x : Lab) :
    zavgBC g x = ∫ s : UnitAddCircle, g (x.1, x.2.1, s) := rfl

theorem norm_zavgBC_le (g : BCLab) : ‖zavgBC g‖ ≤ ‖g‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) _

/-- Integration over the label space. -/
theorem improve_lintegral_lab {H : Lab → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ s : UnitAddCircle, H (a, b, s) := by
  have h1 : ∫⁻ x, H x = ∫⁻ a : ℝ, ∫⁻ p : ℝ × UnitAddCircle, H (a, p) :=
    lintegral_prod _ hH.aemeasurable
  rw [h1]
  refine lintegral_congr fun a => ?_
  exact lintegral_prod (fun p => H (a, p)) (hH.comp measurable_prodMk_left).aemeasurable

/-- The Cauchy–Schwarz inequality for a probability measure. -/
theorem improve_enorm_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (f : α → ℝ) : ‖∫ x, f x ∂μ‖ₑ ^ 2 ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h1 := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := f) (one_le_two (α := ℝ≥0∞))
  by_cases hf : AEStronglyMeasurable f μ
  · rw [eLpNorm_one_eq_lintegral_enorm hf] at h1
    have h2 : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
      have h3 := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num) hf
      simpa using h3
    rw [← h2]
    gcongr
    exact (enorm_integral_le_lintegral_enorm f).trans h1
  · rw [integral_non_aestronglyMeasurable hf]; simp

theorem lintegral_zavg_sq_le (g : BCLab) :
    ∫⁻ x, ‖zavgBC g x‖ₑ ^ 2 ≤ ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  rw [improve_lintegral_lab ((zavgBC g).continuous.measurable.enorm.pow_const 2),
    improve_lintegral_lab (g.continuous.measurable.enorm.pow_const 2)]
  refine lintegral_mono fun a => lintegral_mono fun b => ?_
  have h1 : ∀ s : UnitAddCircle, ‖zavgBC g (a, b, s)‖ₑ ^ 2 =
      ‖∫ s : UnitAddCircle, g (a, b, s)‖ₑ ^ 2 := fun s => rfl
  simp only [h1, lintegral_const, measure_univ, mul_one]
  exact improve_enorm_integral_sq_le _

theorem improve_eLpNorm_two_sq {g : Lab → ℝ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  have h3 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure Lab)) (f := g) (p := 2)
    (by norm_num) hg
  simpa using h3

theorem eLpNorm_zavg_le (g : BCLab) : eLpNorm (zavgBC g) 2 volume ≤ eLpNorm g 2 volume := by
  have h := lintegral_zavg_sq_le g
  rw [← improve_eLpNorm_two_sq (zavgBC g).continuous.aestronglyMeasurable,
    ← improve_eLpNorm_two_sq g.continuous.aestronglyMeasurable] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h

theorem improve_memLp_bc (f : WaveField) : MemLp (bc f) 2 (volume : Measure Lab) :=
  (memLp_congr_ae (l2_ae f)).mp (Lp.memLp (l2 f))

theorem memLp_zavg (f : WaveField) : MemLp (zavgBC (bc f)) 2 (volume : Measure Lab) :=
  (eLpNorm_zavg_le (bc f)).trans_lt (improve_memLp_bc f)

/-- The mean of a field over the phase, before it is made an operator. -/
noncomputable def zavgField (f : WaveField) : WaveField :=
  WaveField.mk ((memLp_zavg f).toLp _) (zavgBC (bc f)) (memLp_zavg f).coeFn_toLp

theorem bc_zavgField (f : WaveField) (x : Lab) :
    bc (zavgField f) x = ∫ s : UnitAddCircle, bc f (x.1, x.2.1, s) := rfl

theorem norm_zavgField_le (f : WaveField) : ‖zavgField f‖ ≤ ‖f‖ := by
  rw [WaveField.norm_eq, WaveField.norm_eq]
  refine max_le_max ?_ (norm_zavgBC_le (bc f))
  change ‖(memLp_zavg f).toLp _‖ ≤ ‖l2 f‖
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_ae (l2_ae f)]
  exact ENNReal.toReal_mono (improve_memLp_bc f).ne (eLpNorm_zavg_le (bc f))

/-- The mean over the phase. -/
noncomputable def zavg : WaveField →L[ℝ] WaveField :=
  LinearMap.mkContinuous
    { toFun := zavgField
      map_add' := fun f g => WaveField.ext fun x => by
        rw [bc_add_apply, bc_zavgField, bc_zavgField, bc_zavgField, ← integral_add
          (improve_integrable_phase (bc f) _ _) (improve_integrable_phase (bc g) _ _)]
        simp only [bc_add_apply]
      map_smul' := fun c f => WaveField.ext fun x => by
        rw [RingHom.id_apply, bc_smul_apply, bc_zavgField, bc_zavgField, ← integral_const_mul]
        simp only [bc_smul_apply] }
    1 fun f => by rw [one_mul]; exact norm_zavgField_le f

theorem bc_zavg (f : WaveField) (x : Lab) :
    bc (zavg f) x = ∫ s : UnitAddCircle, bc f (x.1, x.2.1, s) := rfl

theorem norm_zavg_le : ‖zavg‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem zavg_shift (v : Shifts) (f : WaveField) : zavg (shift v f) = shift v (zavg f) := by
  refine WaveField.ext fun x => ?_
  rw [bc_shift_apply, bc_zavg, bc_zavg]
  have h := integral_add_right_eq_self (μ := (volume : Measure UnitAddCircle))
    (fun s => bc f ((x + toLab v).1, (x + toLab v).2.1, s)) (v.2.2 : UnitAddCircle)
  rw [← h]
  rfl

variable {τ : ℝ}

/-- **The mean over the phase** of a time-dependent field. -/
noncomputable def zmean (τ : ℝ) : TF τ →L[ℝ] TF τ :=
  show C(Time τ, WaveField) →L[ℝ] C(Time τ, WaveField) from mapTime τ zavg

theorem atTime_zmean (t : Time τ) (f : TF τ) : atTime t (zmean τ f) = zavg (atTime t f) := rfl

theorem ev_zmean (f : TF τ) (t : Time τ) (x : Lab) :
    ev (zmean τ f) t x = ∫ s : UnitAddCircle, ev f t (x.1, x.2.1, s) := rfl

theorem zmean_shift (v : Shifts) (f : TF τ) : zmean τ (shift v f) = shift v (zmean τ f) :=
  TF.ext_time fun t => zavg_shift v (atTime t f)

theorem norm_zmean_apply_le (f : TF τ) : ‖zmean τ f‖ ≤ ‖f‖ :=
  TF.norm_le (norm_nonneg f) fun t => (norm_zavgField_le _).trans (norm_atTime_le t f)

theorem norm_zmean_le : ‖zmean τ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; exact norm_zmean_apply_le f

theorem flat_zmean (f : TF τ) : Flat (zmean τ f) := fun s => TF.ext fun t x => by
  rw [ev_shift, ev_zmean, ev_zmean]
  simp [improve_toLab_apply]

/-- A field that does not depend on the phase takes the same value at all phases. -/
theorem improve_flat_ev_eq {f : TF τ} (hf : Flat f) (t : Time τ) (a b : ℝ) (z z' : UnitAddCircle) :
    ev f t (a, b, z) = ev f t (a, b, z') := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z - z')
  have h1 : ev (shift (0, 0, r) f) t (a, b, z') = ev f t (a, b, z') := by rw [hf r]
  rw [← h1, ev_shift]
  congr 1
  have h2 : ((r : ℝ) : UnitAddCircle) = z - z' := hr
  simp [improve_toLab_apply, h2]

theorem zmean_of_flat {f : TF τ} (hf : Flat f) : zmean τ f = f := TF.ext fun t x => by
  rw [ev_zmean]
  have h : ∀ s : UnitAddCircle, ev f t (x.1, x.2.1, s) = ev f t x := fun s =>
    improve_flat_ev_eq hf t x.1 x.2.1 s x.2.2
  simp [h]

/-- The mean of a product with a field that does not depend on the phase. -/
theorem zmean_tmul_flat (f : TF τ) {g : TF τ} (hg : Flat g) : zmean τ (f ⋆ g) = zmean τ f ⋆ g :=
  TF.ext fun t x => by
    rw [ev_mul, ev_zmean, ev_zmean, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    change ev (f ⋆ g) t (x.1, x.2.1, s) = _
    rw [ev_mul, improve_flat_ev_eq hg t x.1 x.2.1 s x.2.2]

theorem dir_zmean {f : TF τ} (hf : IsSmooth f) (e : Shifts) :
    dir e (zmean τ f) = zmean τ (dir e f) := dir_map (zmean τ) zmean_shift hf e

theorem dirs_zmean {f : TF τ} (hf : IsSmooth f) (w : List (Fin 3)) :
    dirs w (zmean τ f) = zmean τ (dirs w f) := dirs_map (zmean τ) zmean_shift hf w

theorem IsSmooth.zmean {f : TF τ} (hf : IsSmooth f) : IsSmooth (zmean τ f) := hf.map _ zmean_shift

theorem zmean_dir_ax_two {f : TF τ} (hf : IsSmooth f) : zmean τ (dir (ax 2) f) = 0 := by
  rw [← dir_zmean hf]; exact (flat_zmean f).dir_ax_two

theorem abs_ev_zmean_le {f : TF τ} {t : Time τ} {a b B : ℝ}
    (h : ∀ s, |ev f t (a, b, s)| ≤ B) (z : UnitAddCircle) : |ev (zmean τ f) t (a, b, z)| ≤ B := by
  rw [ev_zmean, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall h)).trans (by simp)

/-- Evaluation at a time and a label as a bounded functional. -/
noncomputable def improveEval (t : Time τ) (x : Lab) : TF τ →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (WaveField.bc.comp (atTime t))

theorem improveEval_apply (t : Time τ) (x : Lab) (f : TF τ) : improveEval t x f = ev f t x := rfl

/-- Values at two phases differ by at most the size of the derivative in the phase. -/
theorem improve_abs_ev_sub_ev_le {f : TF τ} (hf : IsSmooth f) {t : Time τ} {a b B : ℝ}
    (h : ∀ s, |ev (dir (ax 2) f) t (a, b, s)| ≤ B) (z z' : UnitAddCircle) :
    |ev f t (a, b, z) - ev f t (a, b, z')| ≤ B := by
  obtain ⟨r, hr, hr'⟩ : z - z' ∈ ((↑) : ℝ → UnitAddCircle) '' Ico (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]; exact mem_univ _
  have e : ∀ s : ℝ, ∀ g : TF τ, improveEval t (a, b, z') (shift (s • ax 2) g) =
      ev g t (a, b, z' + (s : UnitAddCircle)) := fun s g => by
    rw [improveEval_apply, ev_shift]; congr 1; simp [improve_toLab_apply, ax]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ => improveEval t (a, b, z') (shift (s • ax 2) f))
      (improveEval t (a, b, z') (shift (s • ax 2) (dir (ax 2) f))) (Icc 0 1) s := fun s _ =>
    ((improveEval t (a, b, z')).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_shift hf (ax 2) s)).hasDerivWithinAt
  have hB : 0 ≤ B := (abs_nonneg _).trans (h z)
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s _ => by rw [e]; exact h _) (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one)
    (show r ∈ Icc (0 : ℝ) 1 from ⟨hr.1, by linarith [hr.2]⟩)
  rw [e, e, hr'] at h1
  simp only [AddCircle.coe_zero, add_zero, add_sub_cancel] at h1
  refine h1.trans ?_
  rw [sub_zero, Real.norm_of_nonneg hr.1]
  nlinarith [hr.2]

/-- **A field differs from its mean by at most the size of its derivative in the phase.** -/
theorem abs_ev_sub_zmean_le {f : TF τ} (hf : IsSmooth f) {t : Time τ} {a b B : ℝ}
    (h : ∀ s, |ev (dir (ax 2) f) t (a, b, s)| ≤ B) (z : UnitAddCircle) :
    |ev (f - zmean τ f) t (a, b, z)| ≤ B := by
  have h1 : ev (f - zmean τ f) t (a, b, z) =
      ∫ s : UnitAddCircle, (ev f t (a, b, z) - ev f t (a, b, s)) := by
    have h2 := integral_sub (μ := (volume : Measure UnitAddCircle))
      (integrable_const (ev f t (a, b, z))) (improve_integrable_phase (bc (atTime t f)) a b)
    rw [ev_sub, ev_zmean]
    refine Eq.trans ?_ h2.symm
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  rw [h1, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun s =>
    improve_abs_ev_sub_ev_le hf h z s)).trans (by simp)

/-! ### Jets -/

/-- The mean over the phase of a jet. -/
noncomputable def zmeanJ (τ : ℝ) : Jet τ →L[ℝ] Jet τ :=
  show TF τ × TF τ × TF τ →L[ℝ] TF τ × TF τ × TF τ from
    (zmean τ).prodMap ((zmean τ).prodMap (zmean τ))

theorem d0_zmeanJ (j : Jet τ) : d0 (zmeanJ τ j) = zmean τ (d0 j) := rfl
theorem d1_zmeanJ (j : Jet τ) : d1 (zmeanJ τ j) = zmean τ (d1 j) := rfl
theorem d2_zmeanJ (j : Jet τ) : d2 (zmeanJ τ j) = zmean τ (d2 j) := rfl

theorem zmeanJ_shift (v : Shifts) (j : Jet τ) : zmeanJ τ (shift v j) = shift v (zmeanJ τ j) :=
  Jet.ext (zmean_shift v (d0 j)) (zmean_shift v (d1 j)) (zmean_shift v (d2 j))

end TruthMines.BoussinesqPlaneBlowup
