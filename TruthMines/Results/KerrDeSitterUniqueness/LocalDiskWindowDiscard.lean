/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenIdentity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Order.Field

/-! # Discarding bad centres along a straight edge

A moving disk of radius \(4h\) meets each point for a set of centre
parameters of length at most \(8h\). Fubini, Markov and Hölder give
the actual Lebesgue length of the union of the two discarded sets.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The centre of a disk on the horizontal edge. -/
def edgeCenter (t : ℝ) : Plane := WithLp.toLp 2 ![t,0]

theorem edgeCenter_continuous : Continuous edgeCenter := by
  unfold edgeCenter
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · simpa using (continuous_id' : Continuous (fun t : ℝ => t))
  · simpa using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))

/-- The enlarged rectangle containing every moving disk. -/
def edgeThickBand (a b h : ℝ) : Set Plane :=
  {z | z 0 ∈ Icc (a-4*h) (b+4*h) ∧ z 1 ∈ Icc (-4*h) (4*h)}

theorem measurableSet_edgeThickBand (a b h : ℝ) :
    MeasurableSet (edgeThickBand a b h) := by
  exact (measurableSet_Icc.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable).inter
      (measurableSet_Icc.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable)

theorem volume_edgeThickBand {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h) :
    volume (edgeThickBand a b h) = ENNReal.ofReal ((b-a+8*h)*(8*h)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    (measurableSet_edgeThickBand a b h).nullMeasurableSet]
  have H : (WithLp.toLp 2) ⁻¹' edgeThickBand a b h =
      Icc (![a-4*h,-4*h] : Fin 2 → ℝ) ![b+4*h,4*h] := by
    ext z
    simp only [mem_preimage, edgeThickBand, mem_ofPred_eq,
      mem_Icc]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
      exact ⟨fun i => by fin_cases i <;> assumption,
        fun i => by fin_cases i <;> assumption⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨h₁ 0,h₂ 0⟩,⟨h₁ 1,h₂ 1⟩⟩
  rw [H, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ENNReal.ofReal_mul (show 0 ≤ b+4*h-(a-4*h) by linarith)]
  congr 1
  ring

private theorem edgeDisk_coordinates {h t : ℝ} {z : Plane}
    (hz : z ∈ ball (edgeCenter t) (4*h)) :
    |z 0-t| < 4*h ∧ |z 1| < 4*h := by
  have H : ‖z-edgeCenter t‖ < 4*h := by
    simpa [mem_ball, dist_eq_norm] using hz
  have h₀ := (PiLp.norm_apply_le (z-edgeCenter t) 0).trans_lt H
  have h₁ := (PiLp.norm_apply_le (z-edgeCenter t) 1).trans_lt H
  constructor
  · simpa [PiLp.sub_apply, edgeCenter, Real.norm_eq_abs] using h₀
  · simpa [PiLp.sub_apply, edgeCenter, Real.norm_eq_abs] using h₁

theorem edgeDisk_subset_band {a b h t : ℝ} (ht : t ∈ Icc a b) :
    ball (edgeCenter t) (4*h) ⊆ edgeThickBand a b h := by
  intro z hz
  rcases edgeDisk_coordinates hz with ⟨h₀,h₁⟩
  rw [abs_lt] at h₀ h₁
  exact ⟨⟨by linarith [ht.1,h₀.1],by linarith [ht.2,h₀.2]⟩,
    ⟨by linarith [h₁.1],h₁.2.le⟩⟩

/-- Actual area integral on the moving Euclidean disk. -/
def edgeDiskMass (h : ℝ) (f : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ z in ball (edgeCenter t) (4*h), f z

private def edgeDiskKernel (h : ℝ) (f : Plane → ℝ) (p : ℝ × Plane) : ℝ :=
  ({p : ℝ × Plane | p.2 ∈ ball (edgeCenter p.1) (4*h)}).indicator (f ∘ Prod.snd) p

private theorem measurableSet_edgeDiskRelation (h : ℝ) :
    MeasurableSet {p : ℝ × Plane | p.2 ∈ ball (edgeCenter p.1) (4*h)} := by
  exact measurableSet_lt
    (measurable_snd.dist (edgeCenter_continuous.measurable.comp measurable_fst))
    measurable_const

private theorem measurable_edgeDiskKernel {h : ℝ} {f : Plane → ℝ}
    (hf : Measurable f) : Measurable (edgeDiskKernel h f) :=
  (hf.comp measurable_snd).indicator (measurableSet_edgeDiskRelation h)

private theorem edgeDiskKernel_row (h : ℝ) (f : Plane → ℝ) (t : ℝ) :
    (fun z => edgeDiskKernel h f (t,z)) =
      (ball (edgeCenter t) (4*h)).indicator f := by
  funext z
  simp [edgeDiskKernel, Set.indicator]

theorem measurable_edgeDiskMass {h : ℝ} {f : Plane → ℝ} (hf : Measurable f) :
    Measurable (edgeDiskMass h f) := by
  have H := (measurable_edgeDiskKernel (h:=h) hf).stronglyMeasurable.integral_prod_right'
    (ν:=(volume : Measure Plane))
  convert H.measurable using 1
  funext t
  rw [edgeDiskKernel_row, integral_indicator measurableSet_ball]
  rfl

/-- Fubini on actual area measure: each area point is counted for at most
\(8h\) units of boundary parameter. The moving masses are integrable. -/
theorem edgeDiskMass_integral_le {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h)
    {f : Plane → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfI : IntegrableOn f (edgeThickBand a b h)) :
    IntegrableOn (edgeDiskMass h f) (Icc a b) ∧
      (∫ t in Icc a b, edgeDiskMass h f t) ≤
        8*h*(∫ z in edgeThickBand a b h, f z) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν := (volume : Measure Plane).restrict (edgeThickBand a b h)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [volume_edgeThickBand hab hh]
    exact ENNReal.ofReal_ne_top)
  have hfν : Integrable f ν := hfI
  have hK : Integrable (edgeDiskKernel h f) (μ.prod ν) := by
    apply (hfν.comp_snd μ).mono' (measurable_edgeDiskKernel hf).aestronglyMeasurable
    filter_upwards with p
    by_cases hp : p.2 ∈ ball (edgeCenter p.1) (4*h)
    · rw [edgeDiskKernel, Set.indicator_of_mem (show p ∈ {p : ℝ × Plane |
        p.2 ∈ ball (edgeCenter p.1) (4*h)} from hp)]
      simp [Real.norm_eq_abs,abs_of_nonneg (hf0 p.2)]
    · rw [edgeDiskKernel, Set.indicator_of_notMem (show p ∉ {p : ℝ × Plane |
        p.2 ∈ ball (edgeCenter p.1) (4*h)} from hp), norm_zero]
      exact hf0 p.2
  have hrow (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ z, edgeDiskKernel h f (t,z) ∂ν) = edgeDiskMass h f t := by
    rw [edgeDiskKernel_row, integral_indicator measurableSet_ball]
    change (∫ z, f z ∂(volume.restrict (edgeThickBand a b h)).restrict
      (ball (edgeCenter t) (4*h))) = _
    rw [Measure.restrict_restrict_of_subset (edgeDisk_subset_band ht)]
    rfl
  have hrowAE : (fun t => ∫ z, edgeDiskKernel h f (t,z) ∂ν) =ᵐ[μ]
      edgeDiskMass h f := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
    exact hrow t ht
  have hm : Integrable (edgeDiskMass h f) μ := hK.integral_prod_left.congr hrowAE
  have hcol (z : Plane) :
      (∫ t, edgeDiskKernel h f (t,z) ∂μ) ≤ 8*h*f z := by
    let J := {t : ℝ | z ∈ ball (edgeCenter t) (4*h)}
    have hJ : MeasurableSet J := measurableSet_lt
      (measurable_const.dist edgeCenter_continuous.measurable) measurable_const
    have hfun : (fun t => edgeDiskKernel h f (t,z)) = J.indicator (fun _ => f z) := by
      funext t
      simp [J,edgeDiskKernel,Set.indicator]
    rw [hfun, integral_indicator hJ, setIntegral_const, smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hf0 z)
    have hsub : J ∩ Icc a b ⊆ Icc (z 0-4*h) (z 0+4*h) := by
      intro t ht
      have H := (edgeDisk_coordinates ht.1).1
      rw [abs_lt] at H
      exact ⟨by linarith [H.2],by linarith [H.1]⟩
    change ((volume : Measure ℝ).restrict (Icc a b)).real J ≤ _
    rw [measureReal_restrict_apply hJ]
    refine (measureReal_mono hsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans ?_
    rw [Real.volume_real_Icc_of_le (by linarith)]
    linarith
  refine ⟨hm,?_⟩
  change (∫ t, edgeDiskMass h f t ∂μ) ≤ 8*h*(∫ z, f z ∂ν)
  rw [← integral_congr_ae hrowAE,
    integral_integral_swap (f:=fun t z => edgeDiskKernel h f (t,z)) hK, ← integral_const_mul]
  exact integral_mono hK.integral_prod_right (hfν.const_mul _) hcol

/-- Centres at which the actual disk mass exceeds the specified threshold. -/
def edgeBadMass (a b h ε : ℝ) (f : Plane → ℝ) : Set ℝ :=
  Icc a b ∩ {t | ε < edgeDiskMass h f t}

theorem measurableSet_edgeBadMass {a b h ε : ℝ} {f : Plane → ℝ}
    (hf : Measurable f) : MeasurableSet (edgeBadMass a b h ε f) :=
  measurableSet_Icc.inter (measurableSet_lt measurable_const (measurable_edgeDiskMass hf))

theorem edgeBadMass_length_le {a b h ε : ℝ} (hab : a ≤ b) (hh : 0 < h)
    (hε : 0 < ε) {f : Plane → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfI : IntegrableOn f (edgeThickBand a b h)) :
    volume.real (edgeBadMass a b h ε f) ≤
      8*h*(∫ z in edgeThickBand a b h, f z)/ε := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top)
  obtain ⟨hm,hbound⟩ := edgeDiskMass_integral_le hab hh hf hf0 hfI
  have h₀ : 0 ≤ᵐ[μ] edgeDiskMass h f := Eventually.of_forall fun t =>
    integral_nonneg fun z => hf0 z
  have H := mul_meas_ge_le_integral_of_nonneg h₀ hm ε
  have hs : edgeBadMass a b h ε f ⊆ {t | ε ≤ edgeDiskMass h f t} :=
    fun t ht => le_of_lt (show ε < edgeDiskMass h f t from ht.2)
  have he : μ.real (edgeBadMass a b h ε f) =
      volume.real (edgeBadMass a b h ε f) := by
    change ((volume : Measure ℝ).restrict (Icc a b)).real _ = _
    rw [measureReal_restrict_apply (measurableSet_edgeBadMass hf)]
    have hsub : edgeBadMass a b h ε f ⊆ Icc a b := fun _ ht => ht.1
    rw [inter_eq_left.mpr hsub]
  apply (le_div_iff₀ hε).mpr
  rw [mul_comm, ← he]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) hε.le).trans
    (H.trans hbound)

/-- Hölder on the actual enlarged rectangle, with its Euclidean volume. -/
theorem edgeThickBand_holder {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h)
    {g : Plane → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgI : IntegrableOn (fun z => g z ^ (3/2:ℝ)) (edgeThickBand a b h)) :
    (∫ z in edgeThickBand a b h, g z) ≤
      (∫ z in edgeThickBand a b h, g z ^ (3/2:ℝ)) ^ (2/3:ℝ) *
        ((b-a+8*h)*(8*h)) ^ (1/3:ℝ) := by
  let ν := (volume : Measure Plane).restrict (edgeThickBand a b h)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [volume_edgeThickBand hab hh]
    exact ENNReal.ofReal_ne_top)
  have hG : MemLp g (ENNReal.ofReal (3/2:ℝ)) ν := by
    apply (integrable_norm_rpow_iff hg.aestronglyMeasurable
      (by norm_num) ENNReal.ofReal_ne_top).mp
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3/2:ℝ))]
    refine hgI.congr ?_
    filter_upwards with z
    rw [abs_of_nonneg (hg0 z)]
  have hpq : (3/2:ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ν) hpq
    (Eventually.of_forall hg0) (Eventually.of_forall fun _ => zero_le_one)
    hG (memLp_const (1:ℝ))
  have hvol : ν.real univ = (b-a+8*h)*(8*h) := by
    change ((volume : Measure Plane).restrict (edgeThickBand a b h)).real univ = _
    rw [measureReal_restrict_apply_univ, measureReal_def, volume_edgeThickBand hab hh,
      ENNReal.toReal_ofReal (by positivity)]
  simpa [Real.one_rpow, integral_const, smul_eq_mul, hvol,
    show (1/(3/2):ℝ) = 2/3 by norm_num] using H

/-- The union of the two literal tests used to discard centres. -/
def edgeDiscarded (a b h ε : ℝ) (f g : Plane → ℝ) : Set ℝ :=
  {t ∈ Icc a b | ε < edgeDiskMass h f t ∨ 1 < h⁻¹*edgeDiskMass h g t}

theorem edgeDiscarded_eq_union {a b h ε : ℝ} (hh : 0 < h) (f g : Plane → ℝ) :
    edgeDiscarded a b h ε f g =
      edgeBadMass a b h ε f ∪ edgeBadMass a b h h g := by
  ext t
  have H : (1:ℝ) < h⁻¹*edgeDiskMass h g t ↔ h < edgeDiskMass h g t := by
    rw [mul_comm, ← div_eq_mul_inv, lt_div_iff₀ hh, one_mul]
  simp only [edgeDiscarded, edgeBadMass, mem_ofPred_eq, mem_inter_iff,
    mem_union, H, and_or_left]

theorem measurableSet_edgeDiscarded {a b h ε : ℝ} (hh : 0 < h)
    {f g : Plane → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet (edgeDiscarded a b h ε f g) := by
  rw [edgeDiscarded_eq_union hh]
  exact (measurableSet_edgeBadMass hf).union (measurableSet_edgeBadMass hg)

/-- The exact length estimate before taking the thin-window limit. -/
theorem edgeDiscarded_length_le {a b h ε A B M : ℝ}
    (hab : a ≤ b) (hh : 0 < h) (hε : 0 < ε)
    {f g : Plane → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z)
    (hfI : IntegrableOn f (edgeThickBand a b h))
    (hgI : IntegrableOn g (edgeThickBand a b h))
    (hgP : IntegrableOn (fun z => g z ^ (3/2:ℝ)) (edgeThickBand a b h))
    (hF : (∫ z in edgeThickBand a b h, f z) ≤ A*M)
    (hG : (∫ z in edgeThickBand a b h, g z ^ (3/2:ℝ)) ≤ B*M^(3/2:ℝ)) :
    volume.real (edgeDiscarded a b h ε f g) ≤
      8*h*A*M/ε + 8*(B*M^(3/2:ℝ))^(2/3:ℝ)*((b-a+8*h)*(8*h))^(1/3:ℝ) := by
  rw [edgeDiscarded_eq_union hh]
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (edgeBadMass_length_le hab hh hε hf hf0 hfI).trans ?_
    rw [show 8*h*A*M/ε = 8*h*(A*M)/ε by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by positivity)) hε.le
  · refine (edgeBadMass_length_le hab hh hh hg hg0 hgI).trans ?_
    rw [show 8*h*(∫ z in edgeThickBand a b h, g z)/h =
      8*(∫ z in edgeThickBand a b h, g z) by field_simp [hh.ne']]
    have hP := edgeThickBand_holder hab hh hg hg0 hgP
    have hpow : (∫ z in edgeThickBand a b h, g z^(3/2:ℝ)) ^ (2/3:ℝ) ≤
        (B*M^(3/2:ℝ))^(2/3:ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun z => Real.rpow_nonneg (hg0 z) _) hG (by norm_num)
    have harea : 0 ≤ ((b-a+8*h)*(8*h))^(1/3:ℝ) :=
      Real.rpow_nonneg (mul_nonneg (by linarith) (by positivity)) _
    calc
      _ ≤ 8*((B*M^(3/2:ℝ))^(2/3:ℝ)*((b-a+8*h)*(8*h))^(1/3:ℝ)) :=
        mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_right hpow harea))
          (by norm_num : (0:ℝ)≤8)
      _ = _ := by ring

/-- The prescribed thickness is the inverse sixth power of the mass scale. -/
def edgeThinWidth (M : ℝ) : ℝ := (M ^ 6)⁻¹

private theorem edgeThinWidth_eq_rpow {M : ℝ} (hM : 0 ≤ M) :
    edgeThinWidth M = M ^ (-6:ℝ) := by
  rw [edgeThinWidth, Real.rpow_neg hM]
  norm_num

/-- A uniform explicit O(1/M) bound for the thin-window discarded length. -/
theorem edgeDiscarded_thin_length_le {a b ε A B M : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 1 ≤ M)
    {f g : Plane → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z)
    (hfI : IntegrableOn f (edgeThickBand a b (edgeThinWidth M)))
    (hgI : IntegrableOn g (edgeThickBand a b (edgeThinWidth M)))
    (hgP : IntegrableOn (fun z => g z ^ (3/2:ℝ)) (edgeThickBand a b (edgeThinWidth M)))
    (hF : (∫ z in edgeThickBand a b (edgeThinWidth M), f z) ≤ A*M)
    (hG : (∫ z in edgeThickBand a b (edgeThinWidth M), g z ^ (3/2:ℝ)) ≤
      B*M^(3/2:ℝ)) :
    volume.real (edgeDiscarded a b (edgeThinWidth M) ε f g) ≤
      (8*A/ε + 8*B^(2/3:ℝ)*((b-a+8)*8)^(1/3:ℝ))/M := by
  have hMpos : 0 < M := by linarith
  let h := edgeThinWidth M
  have hhR : h = M ^ (-6:ℝ) := edgeThinWidth_eq_rpow hMpos.le
  have hh : 0 < h := by rw [hhR]; positivity
  have hh1 : h ≤ 1 := by
    rw [hhR]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  have hm : h*M ≤ M⁻¹ := by
    calc
      h*M = M^(-6:ℝ)*M^(1:ℝ) := by rw [hhR,Real.rpow_one]
      _ = M^(-5:ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
      _ ≤ M^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
      _ = M⁻¹ := Real.rpow_neg_one M
  have hpowB : (B*M^(3/2:ℝ))^(2/3:ℝ) = B^(2/3:ℝ)*M := by
    rw [Real.mul_rpow hB (Real.rpow_nonneg hMpos.le _), ← Real.rpow_mul hMpos.le]
    norm_num
  have harea : ((b-a+8*h)*(8*h))^(1/3:ℝ) ≤
      ((b-a+8)*8)^(1/3:ℝ)*M^(-2:ℝ) := by
    calc
      _ ≤ (((b-a+8)*8)*h)^(1/3:ℝ) := by
        apply Real.rpow_le_rpow (by positivity : 0≤(b-a+8*h)*(8*h)) _ (by norm_num)
        rw [show ((b-a+8)*8)*h = (b-a+8)*(8*h) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) hh.le, hhR, ← Real.rpow_mul hMpos.le]
        norm_num
  calc
    _ ≤ 8*h*A*M/ε + 8*(B*M^(3/2:ℝ))^(2/3:ℝ)*((b-a+8*h)*(8*h))^(1/3:ℝ) :=
      edgeDiscarded_length_le hab hh hε hf hg hf0 hg0 hfI hgI hgP hF hG
    _ ≤ (8*A/ε)*(M⁻¹) + 8*(B^(2/3:ℝ)*M)*(((b-a+8)*8)^(1/3:ℝ)*M^(-2:ℝ)) := by
      rw [hpowB, show 8*h*A*M/ε = (8*A/ε)*(h*M) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hm
        (div_nonneg (mul_nonneg (by norm_num) hA) hε.le))
        (mul_le_mul_of_nonneg_left harea
          (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hB _) hMpos.le)))
    _ = _ := by
      have H : M*M^(-2:ℝ) = M⁻¹ := by
        calc
          M*M^(-2:ℝ) = M^(1:ℝ)*M^(-2:ℝ) := by rw [Real.rpow_one]
          _ = M^(-1:ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
          _ = M⁻¹ := Real.rpow_neg_one M
      rw [show 8*(B^(2/3:ℝ)*M)*(((b-a+8)*8)^(1/3:ℝ)*M^(-2:ℝ)) =
        (8*B^(2/3:ℝ)*((b-a+8)*8)^(1/3:ℝ))*(M*M^(-2:ℝ)) by ring,H]
      ring

/-- For mass scales diverging to infinity, the actual discarded sets
have Lebesgue lengths tending to zero. -/
theorem edgeDiscarded_thin_tendsto {a b ε A B : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (M : ℕ → ℝ) (hlim : Tendsto M atTop atTop)
    (f g : ℕ → Plane → ℝ)
    (hinputs : ∀ᶠ n in atTop,
      Measurable (f n) ∧ Measurable (g n) ∧
      (∀ z, 0 ≤ f n z) ∧ (∀ z, 0 ≤ g n z) ∧
      IntegrableOn (f n) (edgeThickBand a b (edgeThinWidth (M n))) ∧
      IntegrableOn (g n) (edgeThickBand a b (edgeThinWidth (M n))) ∧
      IntegrableOn (fun z => g n z ^ (3/2:ℝ)) (edgeThickBand a b (edgeThinWidth (M n))) ∧
      (∫ z in edgeThickBand a b (edgeThinWidth (M n)), f n z) ≤ A*M n ∧
      (∫ z in edgeThickBand a b (edgeThinWidth (M n)), g n z ^ (3/2:ℝ)) ≤
        B*(M n)^(3/2:ℝ)) :
    Tendsto (fun n => volume.real (edgeDiscarded a b (edgeThinWidth (M n)) ε (f n) (g n)))
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (g := fun n => (8*A/ε + 8*B^(2/3:ℝ)*((b-a+8)*8)^(1/3:ℝ))/M n) _
    (tendsto_const_nhds.div_atTop hlim)
  filter_upwards [hinputs, (tendsto_atTop.1 hlim) 1] with n hn hnM
  rcases hn with ⟨hf,hg,hf0,hg0,hfI,hgI,hgP,hF,hG⟩
  exact edgeDiscarded_thin_length_le hab hε hA hB hnM hf hg hf0 hg0 hfI hgI hgP hF hG

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
