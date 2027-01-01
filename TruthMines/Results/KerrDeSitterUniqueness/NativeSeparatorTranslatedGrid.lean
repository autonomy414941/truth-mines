module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorCurveMesh
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Filter

/-!
# Translated grid trace disagreement for actual regions

Fubini identifies the total integral of each coordinate trace with
the genuine symmetric-difference area. Integrating the finite
translated-grid sum over one mesh interval is the integral over the
corresponding consecutive coordinate intervals. One may choose a
shift with a controlled trace sum outside any prescribed null set.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter Classical
open scoped ENNReal BigOperators symmDiff
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

/-- The length of the actual vertical section of a measurable planar set. -/
def verticalTrace (D : Set (ℝ × ℝ)) (x : ℝ) : ℝ :=
  ∫ y : ℝ, D.indicator (fun _ ↦ (1:ℝ)) (x,y)

/-- The length of the actual horizontal section. -/
def horizontalTrace (D : Set (ℝ × ℝ)) (y : ℝ) : ℝ :=
  ∫ x : ℝ, D.indicator (fun _ ↦ (1:ℝ)) (x,y)

theorem verticalTrace_eq_measure (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) (x : ℝ) :
    verticalTrace D x = (volume : Measure ℝ).real ((fun y : ℝ ↦ (x,y)) ⁻¹' D) := by
  have hm : MeasurableSet ((fun y : ℝ ↦ (x,y)) ⁻¹' D) :=
    hD.preimage (measurable_const.prodMk measurable_id)
  unfold verticalTrace
  have he : (fun y : ℝ ↦ D.indicator (fun _ ↦ (1:ℝ)) (x,y)) =
      ((fun y : ℝ ↦ (x,y)) ⁻¹' D).indicator (fun _ ↦ (1:ℝ)) := by
    funext y
    by_cases hy : (x,y) ∈ D <;> simp [hy]
  rw [he]
  exact integral_indicator_one hm

theorem horizontalTrace_eq_measure (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) (y : ℝ) :
    horizontalTrace D y = (volume : Measure ℝ).real ((fun x : ℝ ↦ (x,y)) ⁻¹' D) := by
  have hm : MeasurableSet ((fun x : ℝ ↦ (x,y)) ⁻¹' D) :=
    hD.preimage (measurable_id.prodMk measurable_const)
  unfold horizontalTrace
  have he : (fun x : ℝ ↦ D.indicator (fun _ ↦ (1:ℝ)) (x,y)) =
      ((fun x : ℝ ↦ (x,y)) ⁻¹' D).indicator (fun _ ↦ (1:ℝ)) := by
    funext x
    by_cases hx : (x,y) ∈ D <;> simp [hx]
  rw [he]
  exact integral_indicator_one hm

theorem verticalTrace_nonneg (D : Set (ℝ × ℝ)) (x : ℝ) : 0 ≤ verticalTrace D x :=
  integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem horizontalTrace_nonneg (D : Set (ℝ × ℝ)) (y : ℝ) : 0 ≤ horizontalTrace D y :=
  integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Fubini for the actual finite-area disagreement set. -/
theorem traces_integrable_and_integral (D : Set (ℝ × ℝ)) (hD : MeasurableSet D)
    (hVol : (volume : Measure (ℝ × ℝ)) D < ⊤) :
    Integrable (verticalTrace D) ∧ Integrable (horizontalTrace D) ∧
      (∫ x, verticalTrace D x) = (volume : Measure (ℝ × ℝ)).real D ∧
      (∫ y, horizontalTrace D y) = (volume : Measure (ℝ × ℝ)).real D := by
  have hI : Integrable (D.indicator (fun _ ↦ (1:ℝ))) (volume : Measure (ℝ × ℝ)) :=
    (integrableOn_const hVol.ne).integrable_indicator hD
  have hI' : Integrable (D.indicator (fun _ ↦ (1:ℝ))) ((volume : Measure ℝ).prod volume) := hI
  refine ⟨hI'.integral_prod_left,hI'.integral_prod_right,?_,?_⟩
  · exact (integral_prod _ hI').symm.trans (integral_indicator_one hD)
  · exact (integral_prod_symm _ hI').symm.trans (integral_indicator_one hD)

/-- The finite sum of trace values at the actual translated grid
coordinates a+t+i*h. The count can include lines beyond the upper
side, where a trace supported in the rectangle is zero. -/
def translatedTraceSum (f : ℝ → ℝ) (a h : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, f (t+(a+(i:ℝ)*h))

private theorem shiftedTrace_integrable (f : ℝ → ℝ) (hf : Integrable f)
    (a h : ℝ) (i : ℕ) :
    IntervalIntegrable (fun t ↦ f (t+(a+(i:ℝ)*h))) volume 0 h := by
  convert (hf.intervalIntegrable (a := a+(i:ℝ)*h) (b := a+(i:ℝ)*h+h)).comp_add_right
      (a+(i:ℝ)*h) using 1 <;> ring

theorem translatedTraceSum_integrableOn (f : ℝ → ℝ) (hf : Integrable f)
    (a h : ℝ) (hh : 0 < h) (n : ℕ) :
    IntegrableOn (translatedTraceSum f a h n) (Ioo 0 h) := by
  unfold translatedTraceSum IntegrableOn
  apply integrable_finsetSum
  intro i _
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hh.le).mp
    (shiftedTrace_integrable f hf a h i)

/-- Exact integration over one open mesh period equals the integral
over the consecutive coordinate intervals. The open endpoint choice
does not affect the integral under Lebesgue measure. -/
theorem translatedTraceSum_integral (f : ℝ → ℝ) (hf : Integrable f)
    (a h : ℝ) (hh : 0 < h) (n : ℕ) :
    (∫ t in Ioo 0 h, translatedTraceSum f a h n t) = ∫ x in a..a+(n:ℝ)*h, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
  unfold translatedTraceSum
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ shiftedTrace_integrable f hf a h i)]
  calc
    _ = ∑ i ∈ Finset.range n, ∫ x in (a+(i:ℝ)*h)..(a+((i+1:ℕ):ℝ)*h), f x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_comp_add_right, zero_add]
      congr 1
      push_cast
      ring
    _ = _ := by
      simpa only [Nat.cast_zero,zero_mul,add_zero] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (f := f) (μ := (volume : Measure ℝ)) (a := fun i ↦ a+(i:ℝ)*h)
          (n := n) (fun _ _ ↦ hf.intervalIntegrable))

theorem translatedTraceSum_integral_le (f : ℝ → ℝ) (hf : Integrable f)
    (hf0 : ∀ x, 0 ≤ f x) (a h : ℝ) (hh : 0 < h) (n : ℕ) :
    (∫ t in Ioo 0 h, translatedTraceSum f a h n t) ≤ ∫ x, f x := by
  rw [translatedTraceSum_integral f hf a h hh n, intervalIntegral.integral_of_le
    (by linarith [mul_nonneg (Nat.cast_nonneg n) hh.le] : a ≤ a+(n:ℝ)*h)]
  exact setIntegral_le_integral hf (Filter.Eventually.of_forall hf0)

/-- If the finite grid spans the support interval, the averaging identity
includes all the trace mass, including the two end boundary levels
(which are null for the averaging parameter). -/
theorem translatedTraceSum_integral_of_support (f : ℝ → ℝ) (hf : Integrable f)
    (a h : ℝ) (hh : 0 < h) (n : ℕ)
    (hzero : ∀ x ∉ Icc a (a+(n:ℝ)*h), f x = 0) :
    (∫ t in Ioo 0 h, translatedTraceSum f a h n t) = ∫ x, f x := by
  rw [translatedTraceSum_integral f hf a h hh n, intervalIntegral.integral_of_le
    (by linarith [mul_nonneg (Nat.cast_nonneg n) hh.le] : a ≤ a+(n:ℝ)*h), ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero

/-- Finite-period selection of a shift outside a prescribed a.e.
exceptional set. The factor two leaves room to avoid bad shifts.
The zero-area case is included (the trace vanishes almost everywhere). -/
theorem exists_good_shift_le (g : ℝ → ℝ) (h : ℝ) (hh : 0 < h)
    (hI : IntegrableOn g (Ioo 0 h)) (hg : ∀ t, 0 ≤ g t)
    (A : ℝ) (hA : 0 ≤ A) (hbound : (∫ t in Ioo 0 h, g t) ≤ A)
    (Good : ℝ → Prop) (hGood : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 h)), Good t) :
    ∃ t ∈ Ioo 0 h, Good t ∧ g t ≤ 2*A/h := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 h)
  have hmass : μ univ = ENNReal.ofReal h := by
    simp [μ,Real.volume_Ioo]
  have hμ : μ ≠ 0 := by
    intro he
    have hz : (0:ℝ≥0∞) = ENNReal.ofReal h := by simpa [he] using hmass
    exact (ne_of_lt (ENNReal.ofReal_pos.mpr hh)) hz
  let _ : IsFiniteMeasure μ := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  let _ : NeBot (ae μ) := ae_neBot.mpr hμ
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) h := ae_restrict_mem measurableSet_Ioo
  have hGood' : ∀ᵐ t ∂μ, Good t := hGood
  have hi : Integrable g μ := hI
  by_cases hA0 : A = 0
  · have hz : ∫ t, g t ∂μ = 0 := le_antisymm (hA0 ▸ hbound)
      (integral_nonneg hg)
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hg) hi).mp hz
    obtain ⟨t,ht,hGt,hz'⟩ : ∃ t, t ∈ Ioo (0:ℝ) h ∧ Good t ∧ g t = 0 :=
      (hmem.and (hGood'.and hae)).exists
    exact ⟨t,ht,hGt,by simp [hz',hA0]⟩
  · by_contra hn
    push Not at hn
    have hle : (fun _ : ℝ ↦ 2*A/h) ≤ᵐ[μ] g := by
      filter_upwards [hmem,hGood'] with t ht hGt
      exact (hn t ht hGt).le
    have hmean := integral_mono_ae (integrable_const (2*A/h)) hi hle
    rw [integral_const,smul_eq_mul,measureReal_def,hmass,ENNReal.toReal_ofReal hh.le] at hmean
    have he : h*(2*A/h) = 2*A := by field_simp
    rw [he] at hmean
    change (∫ t, g t ∂μ) ≤ A at hbound
    linarith [lt_of_le_of_ne hA (Ne.symm hA0)]

/-- The disagreement set of two regions, restricted to the true
rectangle, before any geometric seam accounting. -/
def rectangleDisagreement (L : ℝ) (E F : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (E ∆ F) ∩ (Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)

theorem rectangleDisagreement_measure (L : ℝ) (E F : Set (ℝ × ℝ))
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (volume : Measure (ℝ × ℝ)).real (rectangleDisagreement L E F) =
      dist (ofRegion (rectangleMeasure L) E hE) (ofRegion (rectangleMeasure L) F hF) := by
  rw [dist_ofRegion,rectangleDisagreement,rectangleMeasure,measureReal_def,
    Measure.restrict_apply (hE.symmDiff hF)]

/-- The exact finite range that includes every translated coordinate
line lying between the two sides. Additional lines have zero trace. -/
theorem translated_grid_index_lt_count (a w h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t)
    (i : ℕ) (hi : t+(a+(i:ℝ)*h) ≤ a+w) :
    i < meshCount w h + 1 := by
  have hi' : (i:ℝ) ≤ w/h := (le_div_iff₀ hh).mpr (by linarith)
  have hfloor : w/h < (meshCount w h:ℝ)+1 := Nat.lt_floor_add_one _
  exact_mod_cast hi'.trans_lt hfloor

/-- Actual translated grid disagreement estimate in the original
rectangle. Vertical and horizontal shifts are chosen independently
in the open mesh period, off any supplied null exceptional sets.
Both sums are lengths of the literal planar sections of the true
symmetric difference. The bound is four times the native region
distance divided by the mesh size. -/
theorem exists_translated_grid_disagreement_le (L : ℝ) (h : ℝ) (hh : 0 < h)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (GoodX GoodY : ℝ → Prop)
    (hGoodX : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 h)), GoodX t)
    (hGoodY : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 h)), GoodY t) :
    ∃ tx ∈ Ioo (0:ℝ) h, ∃ ty ∈ Ioo (0:ℝ) h, GoodX tx ∧ GoodY ty ∧
      translatedTraceSum (verticalTrace (rectangleDisagreement L E F)) (-L) h (meshCount (2*L) h+1) tx +
      translatedTraceSum (horizontalTrace (rectangleDisagreement L E F)) 0 h (meshCount Real.pi h+1) ty
      ≤ 4 * dist (ofRegion (rectangleMeasure L) E hE) (ofRegion (rectangleMeasure L) F hF) / h := by
  let D := rectangleDisagreement L E F
  have hD : MeasurableSet D := (hE.symmDiff hF).inter (measurableSet_Icc.prod measurableSet_Icc)
  have hVol : (volume : Measure (ℝ × ℝ)) D < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  obtain ⟨hX,hY,hIX,hIY⟩ := traces_integrable_and_integral D hD hVol
  let A := (volume : Measure (ℝ × ℝ)).real D
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  let nx := meshCount (2*L) h+1
  let ny := meshCount Real.pi h+1
  let gX := translatedTraceSum (verticalTrace D) (-L) h nx
  let gY := translatedTraceSum (horizontalTrace D) 0 h ny
  have hx0 (t : ℝ) : 0 ≤ gX t := Finset.sum_nonneg fun _ _ ↦ verticalTrace_nonneg D _
  have hy0 (t : ℝ) : 0 ≤ gY t := Finset.sum_nonneg fun _ _ ↦ horizontalTrace_nonneg D _
  have hxB : (∫ t in Ioo 0 h, gX t) ≤ A :=
    (translatedTraceSum_integral_le _ hX (verticalTrace_nonneg D) (-L) h hh nx).trans hIX.le
  have hyB : (∫ t in Ioo 0 h, gY t) ≤ A :=
    (translatedTraceSum_integral_le _ hY (horizontalTrace_nonneg D) 0 h hh ny).trans hIY.le
  obtain ⟨tx,htx,hGX,hxb⟩ := exists_good_shift_le gX h hh
    (translatedTraceSum_integrableOn _ hX (-L) h hh nx) hx0 A hA hxB GoodX hGoodX
  obtain ⟨ty,hty,hGY,hyb⟩ := exists_good_shift_le gY h hh
    (translatedTraceSum_integrableOn _ hY 0 h hh ny) hy0 A hA hyB GoodY hGoodY
  refine ⟨tx,htx,ty,hty,hGX,hGY,?_⟩
  change gX tx + gY ty ≤ _
  have he : A = dist (ofRegion (rectangleMeasure L) E hE) (ofRegion (rectangleMeasure L) F hF) :=
    rectangleDisagreement_measure L E F hE hF
  rw [← he]
  calc
    _ ≤ 2*A/h + 2*A/h := add_le_add hxb hyb
    _ = _ := by ring

/-- Actual weighted lengths of the coordinate traces. -/
def weightedVerticalTrace (D : Set (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, D.indicator w (x,y)

def weightedHorizontalTrace (D : Set (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x : ℝ, D.indicator w (x,y)

/-- Weighting a genuine section by a continuous function bounded
above on the rectangle costs at most that bound times its actual length. -/
theorem weightedVerticalTrace_le (D : Set (ℝ × ℝ)) (hD : MeasurableSet D)
    (L : ℝ) (hsub : D ⊆ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)
    (w : ℝ × ℝ → ℝ) (hw : Continuous w) (M : ℝ)
    (hM : ∀ z ∈ D, w z ≤ M) (x : ℝ) :
    weightedVerticalTrace D w x ≤ M * verticalTrace D x := by
  let S : Set ℝ := (fun y : ℝ ↦ (x,y)) ⁻¹' D
  have hS : MeasurableSet S := hD.preimage (measurable_const.prodMk measurable_id)
  have hSI : S ⊆ Icc (0:ℝ) Real.pi := fun y hy ↦ (hsub hy).2
  have hI : IntegrableOn (fun y : ℝ ↦ w (x,y)) S :=
    ((hw.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ)) isCompact_Icc).mono_set hSI
  have hConst : IntegrableOn (fun _ : ℝ ↦ M) S :=
    integrableOn_const (ne_of_lt (lt_of_le_of_lt (measure_mono hSI) isCompact_Icc.measure_lt_top))
  have hEq : weightedVerticalTrace D w x = ∫ y in S, w (x,y) := by
    unfold weightedVerticalTrace
    rw [show (fun y : ℝ ↦ D.indicator w (x,y)) = S.indicator (fun y ↦ w (x,y)) by
      funext y; by_cases hy : y ∈ S <;> simp [S] at hy <;> simp [S,hy],
      integral_indicator hS]
  rw [hEq,verticalTrace_eq_measure D hD x]
  calc
    _ ≤ ∫ y in S, M := by
      apply integral_mono_ae hI hConst
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hS] with y hy
      exact hM _ hy
    _ = _ := by rw [setIntegral_const,smul_eq_mul]; ring

theorem weightedHorizontalTrace_le (D : Set (ℝ × ℝ)) (hD : MeasurableSet D)
    (L : ℝ) (hsub : D ⊆ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi)
    (w : ℝ × ℝ → ℝ) (hw : Continuous w) (M : ℝ)
    (hM : ∀ z ∈ D, w z ≤ M) (y : ℝ) :
    weightedHorizontalTrace D w y ≤ M * horizontalTrace D y := by
  let S : Set ℝ := (fun x : ℝ ↦ (x,y)) ⁻¹' D
  have hS : MeasurableSet S := hD.preimage (measurable_id.prodMk measurable_const)
  have hSI : S ⊆ Icc (-L) L := fun x hx ↦ (hsub hx).1
  have hI : IntegrableOn (fun x : ℝ ↦ w (x,y)) S :=
    ((hw.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ)) isCompact_Icc).mono_set hSI
  have hConst : IntegrableOn (fun _ : ℝ ↦ M) S :=
    integrableOn_const (ne_of_lt (lt_of_le_of_lt (measure_mono hSI) isCompact_Icc.measure_lt_top))
  have hEq : weightedHorizontalTrace D w y = ∫ x in S, w (x,y) := by
    unfold weightedHorizontalTrace
    rw [show (fun x : ℝ ↦ D.indicator w (x,y)) = S.indicator (fun x ↦ w (x,y)) by
      funext x; by_cases hx : x ∈ S <;> simp [S] at hx <;> simp [S,hx],
      integral_indicator hS]
  rw [hEq,horizontalTrace_eq_measure D hD y]
  calc
    _ ≤ ∫ x in S, M := by
      apply integral_mono_ae hI hConst
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hS] with x hx
      exact hM _ hx
    _ = _ := by rw [setIntegral_const,smul_eq_mul]; ring

/-- The very same selected grid has the correct weighted disagreement
bound, with M any nonnegative upper bound for the weight on the true
rectangle. No independent choice of grid for the weighted estimate is
needed. -/
theorem exists_translated_grid_weighted_disagreement_le (L h : ℝ) (hh : 0 < h)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (w : ℝ × ℝ → ℝ) (hw : Continuous w) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi, w z ≤ M)
    (GoodX GoodY : ℝ → Prop)
    (hGoodX : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 h)), GoodX t)
    (hGoodY : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 h)), GoodY t) :
    ∃ tx ∈ Ioo (0:ℝ) h, ∃ ty ∈ Ioo (0:ℝ) h, GoodX tx ∧ GoodY ty ∧
      translatedTraceSum (verticalTrace (rectangleDisagreement L E F)) (-L) h (meshCount (2*L) h+1) tx +
      translatedTraceSum (horizontalTrace (rectangleDisagreement L E F)) 0 h (meshCount Real.pi h+1) ty
      ≤ 4 * dist (ofRegion (rectangleMeasure L) E hE) (ofRegion (rectangleMeasure L) F hF) / h ∧
      translatedTraceSum (weightedVerticalTrace (rectangleDisagreement L E F) w) (-L) h (meshCount (2*L) h+1) tx +
      translatedTraceSum (weightedHorizontalTrace (rectangleDisagreement L E F) w) 0 h (meshCount Real.pi h+1) ty
      ≤ 4*M*dist (ofRegion (rectangleMeasure L) E hE) (ofRegion (rectangleMeasure L) F hF) / h := by
  obtain ⟨tx,htx,ty,hty,hGX,hGY,hb⟩ :=
    exists_translated_grid_disagreement_le L h hh E F hE hF GoodX GoodY hGoodX hGoodY
  refine ⟨tx,htx,ty,hty,hGX,hGY,hb,?_⟩
  let D := rectangleDisagreement L E F
  have hD : MeasurableSet D := (hE.symmDiff hF).inter (measurableSet_Icc.prod measurableSet_Icc)
  have hsub : D ⊆ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi := inter_subset_right
  have hMX (x : ℝ) : weightedVerticalTrace D w x ≤ M * verticalTrace D x :=
    weightedVerticalTrace_le D hD L hsub w hw M (fun z hz ↦ hM z (hsub hz)) x
  have hMY (y : ℝ) : weightedHorizontalTrace D w y ≤ M * horizontalTrace D y :=
    weightedHorizontalTrace_le D hD L hsub w hw M (fun z hz ↦ hM z (hsub hz)) y
  have hX : translatedTraceSum (weightedVerticalTrace D w) (-L) h (meshCount (2*L) h+1) tx ≤
      M * translatedTraceSum (verticalTrace D) (-L) h (meshCount (2*L) h+1) tx := by
    unfold translatedTraceSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ ↦ hMX _
  have hY : translatedTraceSum (weightedHorizontalTrace D w) 0 h (meshCount Real.pi h+1) ty ≤
      M * translatedTraceSum (horizontalTrace D) 0 h (meshCount Real.pi h+1) ty := by
    unfold translatedTraceSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ ↦ hMY _
  refine (add_le_add hX hY).trans ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left hb hM0).trans_eq (by ring)

/-- Every translated integer-grid line inside a side is represented
in the finite list, since an open-period shift excludes negative
indices from the side. -/
theorem translated_grid_integer_line_in_list (a w h t : ℝ) (hh : 0 < h)
    (ht : t ∈ Ioo (0:ℝ) h) (k : ℤ)
    (hk : t+(a+(k:ℝ)*h) ∈ Icc a (a+w)) :
    ∃ i ∈ Finset.range (meshCount w h+1), (i:ℤ) = k := by
  have hk0 : 0 ≤ k := by
    by_contra hneg
    have hle : k ≤ -1 := by omega
    have hle' : (k:ℝ) ≤ -1 := by exact_mod_cast hle
    have hmul := mul_le_mul_of_nonneg_right hle' hh.le
    linarith [hk.1,ht.2]
  have hK : (k.toNat:ℤ) = k := Int.toNat_of_nonneg hk0
  have hKR : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast hK
  have hi : t+(a+(k.toNat:ℝ)*h) ≤ a+w := by rw [hKR]; exact hk.2
  exact ⟨k.toNat,Finset.mem_range.mpr (translated_grid_index_lt_count a w h t hh ht.1.le _ hi),hK⟩

/-- Exact average trace disagreement equals the actual region
distance in each coordinate direction. The final complete mesh
interval may extend beyond the rectangle but the genuine sections
there are zero. -/
theorem translated_grid_trace_average_eq_dist (L h : ℝ) (hh : 0 < h)
    (E F : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (∫ tx in Ioo 0 h,
      translatedTraceSum (verticalTrace (rectangleDisagreement L E F))
        (-L) h (meshCount (2*L) h+1) tx) =
      dist (ofRegion (rectangleMeasure L) E hE) (ofRegion (rectangleMeasure L) F hF) ∧
    (∫ ty in Ioo 0 h,
      translatedTraceSum (horizontalTrace (rectangleDisagreement L E F))
        0 h (meshCount Real.pi h+1) ty) =
      dist (ofRegion (rectangleMeasure L) E hE) (ofRegion (rectangleMeasure L) F hF) := by
  let D := rectangleDisagreement L E F
  have hD : MeasurableSet D := (hE.symmDiff hF).inter (measurableSet_Icc.prod measurableSet_Icc)
  have hsub : D ⊆ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi := inter_subset_right
  have hVol : (volume : Measure (ℝ × ℝ)) D < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  obtain ⟨hX,hY,hIX,hIY⟩ := traces_integrable_and_integral D hD hVol
  let nx := meshCount (2*L) h + 1
  let ny := meshCount Real.pi h + 1
  have hx : 2*L ≤ (nx:ℝ)*h := by
    have hx' := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (2*L/h))
    exact le_of_lt (by simpa [nx,meshCount,Nat.cast_add,Nat.cast_one] using hx')
  have hy : Real.pi ≤ (ny:ℝ)*h := by
    have hy' := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (Real.pi/h))
    exact le_of_lt (by simpa [ny,meshCount,Nat.cast_add,Nat.cast_one] using hy')
  have hzeroX : ∀ x ∉ Icc (-L) (-L+(nx:ℝ)*h), verticalTrace D x = 0 := by
    intro x hx'
    have heq : (fun y : ℝ ↦ D.indicator (fun _ ↦ (1:ℝ)) (x,y)) = 0 := by
      funext y
      have hn : (x,y) ∉ D := by
        intro hz
        exact hx' ⟨(hsub hz).1.1,by linarith [(hsub hz).1.2]⟩
      simp [hn]
    rw [verticalTrace,heq]
    change (∫ _ : ℝ, (0:ℝ)) = 0
    simp
  have hzeroY : ∀ y ∉ Icc (0:ℝ) (0+(ny:ℝ)*h), horizontalTrace D y = 0 := by
    intro y hy'
    have heq : (fun x : ℝ ↦ D.indicator (fun _ ↦ (1:ℝ)) (x,y)) = 0 := by
      funext x
      have hn : (x,y) ∉ D := by
        intro hz
        exact hy' ⟨(hsub hz).2.1,by linarith [(hsub hz).2.2]⟩
      simp [hn]
    rw [horizontalTrace,heq]
    change (∫ _ : ℝ, (0:ℝ)) = 0
    simp
  exact ⟨(translatedTraceSum_integral_of_support _ hX (-L) h hh nx hzeroX).trans
      (hIX.trans (rectangleDisagreement_measure L E F hE hF)),
    (translatedTraceSum_integral_of_support _ hY 0 h hh ny hzeroY).trans
      (hIY.trans (rectangleDisagreement_measure L E F hE hF))⟩

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator
