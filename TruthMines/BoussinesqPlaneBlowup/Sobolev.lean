import TruthMines.BoussinesqPlaneBlowup.Averages
import TruthMines.BoussinesqPlaneBlowup.Mean

/-!
# Smooth vectors are fields

A smooth vector for the translations of `L²` has a bounded continuous representative, controlled by
its derivatives of order at most three.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

/-- The box over which translates are averaged. -/
def box : Set Lab := Ioc 0 1 ×ˢ (Ioc 0 1 ×ˢ univ)

/-- The product of three weights before restriction to the box. -/
noncomputable def wtFun (i j l : Fin 2) (y : Lab) : ℝ :=
  cut i y.1 * cut j y.2.1 * cut l (AddCircle.measurableEquivIoc 1 0 y.2.2 : Ioc (0 : ℝ) (0 + 1))

theorem measurable_wtFun (i j l : Fin 2) : Measurable (wtFun i j l) := by
  have h : ∀ i, Measurable (cut i) := fun i => (continuous_cut i).measurable
  refine (((h i).comp measurable_fst).mul ((h j).comp (measurable_fst.comp measurable_snd))).mul
    ((h l).comp ?_)
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc 1 0).measurable.comp (measurable_snd.comp measurable_snd))

theorem measurableSet_box : MeasurableSet box :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod MeasurableSet.univ)

theorem volume_box : volume box = 1 := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem abs_wtFun_le (i j l : Fin 2) {y : Lab} (hy : y ∈ box) : |wtFun i j l y| ≤ 1 := by
  have h1 := abs_cut_le i (Ioc_subset_Icc_self hy.1)
  have h2 := abs_cut_le j (Ioc_subset_Icc_self hy.2.1)
  have h3 := abs_cut_le l (s := (AddCircle.measurableEquivIoc 1 0 y.2.2 : Ioc (0 : ℝ) (0 + 1))) (by
    have h4 := (AddCircle.measurableEquivIoc 1 0 y.2.2 : Ioc (0 : ℝ) (0 + 1)).2
    exact ⟨h4.1.le, h4.2.trans (zero_add _).le⟩)
  rw [wtFun, abs_mul, abs_mul]
  calc _ ≤ (1 : ℝ) * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-- The weight supported in the box. -/
noncomputable def wt (i j l : Fin 2) : Lab → ℝ := box.indicator (wtFun i j l)

theorem memLp_wt (i j l : Fin 2) (p : ℝ≥0∞) : MemLp (wt i j l) p (volume : Measure Lab) := by
  rw [wt, memLp_indicator_iff_restrict measurableSet_box.nullMeasurableSet]
  have : IsFiniteMeasure ((volume : Measure Lab).restrict box) := ⟨by simp [volume_box]⟩
  exact MemLp.of_bound (measurable_wtFun i j l).aestronglyMeasurable 1
    ((ae_restrict_iff' measurableSet_box).mpr
      (Filter.Eventually.of_forall fun y hy => abs_wtFun_le i j l hy))

/-- The weight as an element of `L²`. -/
noncomputable def wtL (i j l : Fin 2) : L2Lab := (memLp_wt i j l 2).toLp _

theorem integrable_wtL (i j l : Fin 2) : Integrable (wtL i j l) :=
  (memLp_one_iff_integrable.mp (memLp_wt i j l 1)).congr (memLp_wt i j l 2).coeFn_toLp.symm

theorem continuous_shift_L2 (g : L2Lab) : Continuous fun v => shift v g :=
  (continuous_trL g).comp continuous_toLab

theorem smul_shift_mean {c : ℝ → ℝ} (hc : Continuous c) (a : ℝ) (v e : Shifts) (g : L2Lab) :
    a • shift v (mean c e g) = ∫ r in (0 : ℝ)..1, (a * c r) • shift (v + r • e) g := by
  have hi : IntervalIntegrable (fun s : ℝ => c s • shift (s • e) g) volume 0 1 :=
    (hc.smul ((continuous_shift_L2 g).comp
      (by fun_prop : Continuous fun s : ℝ => s • e))).intervalIntegrable _ _
  have h := (a • (shift (B := L2Lab) v).toContinuousLinearMap).intervalIntegral_comp_comm hi
  refine Eq.trans ?_ (h.symm.trans ?_)
  · rfl
  · refine intervalIntegral.integral_congr fun r _ => ?_
    change a • shift v (c r • shift (r • e) g) = _
    rw [map_smul, smul_smul, shift_add]

theorem mean_mean_mean (i j l : Fin 2) (h : L2Lab) (e₁ e₂ e₃ : Shifts) :
    mean (cut i) e₁ (mean (cut j) e₂ (mean (cut l) e₃ h)) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1,
        (cut i s * cut j t * cut l r) • shift (s • e₁ + t • e₂ + r • e₃) h := by
  rw [mean]
  refine intervalIntegral.integral_congr fun s _ => ?_
  change cut i s • shift (s • e₁) (mean (cut j) e₂ (mean (cut l) e₃ h)) = _
  rw [smul_shift_mean (continuous_cut j)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact smul_shift_mean (continuous_cut l) _ _ _ _

theorem integral_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Lab → E}
    (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ y ∈ box, ‖f y‖ ≤ C) :
    ∫ y in box, f y =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, f (s, t, (r : UnitAddCircle)) := by
  have hbox : IntegrableOn f box := by
    have : IsFiniteMeasure ((volume : Measure Lab).restrict box) := ⟨by simp [volume_box]⟩
    exact Integrable.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_box).mpr (Filter.Eventually.of_forall hC))
  have h1 := setIntegral_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × UnitAddCircle))) (s := Ioc 0 1) (t := Ioc 0 1 ×ˢ univ) f hbox
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine h1.trans (setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_)
  have hsl : IntegrableOn (fun q : ℝ × UnitAddCircle => f (s, q)) (Ioc 0 1 ×ˢ univ) := by
    have : IsFiniteMeasure ((volume : Measure (ℝ × UnitAddCircle)).restrict (Ioc 0 1 ×ˢ univ)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]; simp⟩
    exact Integrable.of_bound (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable C
      ((ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
        (Filter.Eventually.of_forall fun q hq => hC (s, q) ⟨hs, hq⟩))
  have h2 := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure UnitAddCircle))
    (s := Ioc 0 1) (t := univ) (fun q => f (s, q)) hsl
  change ∫ q in Ioc (0 : ℝ) 1 ×ˢ univ, f (s, q) = _
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine h2.trans (setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_)
  have h3 := UnitAddCircle.intervalIntegral_preimage 0 (fun z => f (s, t, z))
  rw [zero_add] at h3
  rw [setIntegral_univ, h3]

theorem avgL2_wt (i j l : Fin 2) (h : L2Lab) :
    avgL2 (wtL i j l) h =
      mean (cut i) (1, 0, 0) (mean (cut j) (0, 1, 0) (mean (cut l) (0, 0, 1) h)) := by
  have h1 : avgL2 (wtL i j l) h = ∫ y in box, wtFun i j l y • trL y h := by
    rw [avgL2, ← integral_indicator measurableSet_box]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_wt i j l 2).coeFn_toLp] with y hy
    change (wtL i j l) y • trL y h = _
    rw [show (wtL i j l) y = wt i j l y from hy, wt]
    by_cases hb : y ∈ box
    · rw [indicator_of_mem hb, indicator_of_mem hb]
    · rw [indicator_of_notMem hb, indicator_of_notMem hb, zero_smul]
  have h2 := integral_box (f := fun y => wtFun i j l y • trL y h)
    ((measurable_wtFun i j l).stronglyMeasurable.smul (continuous_trL h).stronglyMeasurable)
    (C := ‖h‖) (fun y hy => by
      rw [norm_smul, LinearIsometry.norm_map]
      exact (mul_le_mul_of_nonneg_right (abs_wtFun_le i j l hy) (norm_nonneg _)).trans
        (one_mul _).le)
  rw [h1, mean_mean_mean]
  refine h2.trans ?_
  refine intervalIntegral.integral_congr fun s _ => ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
  rw [uIoc_of_le zero_le_one] at hr
  have h3 : ((AddCircle.measurableEquivIoc 1 0 (r : UnitAddCircle) : Ioc (0 : ℝ) (0 + 1)) : ℝ) =
      r := congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := 0)
        (by rwa [zero_add]))
  have h4 : toLab (s • (1, 0, 0) + t • (0, 1, 0) + r • (0, 0, 1)) =
      (s, t, (r : UnitAddCircle)) := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  have h5 : wtFun i j l (s, t, (r : UnitAddCircle)) = cut i s * cut j t * cut l r :=
    congrArg (fun q => cut i s * cut j t * cut l q) h3
  rw [shift_eq_trL, h4, h5]

/-- The number of derivatives used by the embedding is three; `sob` is the embedding itself. -/
noncomputable def sob (f : L2Lab) : WaveField :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, avg (wtL i j l) (integrable_wtL i j l)
    (dirPow l (0, 0, 1) (dirPow j (0, 1, 0) (dirPow i (1, 0, 0) f)))

theorem l2_sob {f : L2Lab} (hf : IsSmooth f) : WaveField.l2 (sob f) = f := by
  have hc : ∀ {ι : Type} (s : Finset ι) (c : Fin 2) (e : Shifts) (x : ι → L2Lab),
      mean (cut c) e (∑ i ∈ s, x i) = ∑ i ∈ s, mean (cut c) e (x i) := fun s c e x =>
    mean_sum s (continuous_cut c) e x fun i _ => continuous_shift_L2 _
  conv_rhs => rw [← sum_mean₃ hf (1, 0, 0) (0, 1, 0) (0, 0, 1)]
  simp only [sob, map_sum, l2_avg, avgL2_wt, hc]

end TruthMines.BoussinesqPlaneBlowup
