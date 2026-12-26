module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The triangular kernel 1_{s ≤ v} d(s) is Hilbert–Schmidt precisely at the
first-moment threshold. This lets us undo the damping in the complex optical
equation without a pointwise bound on |v| d(v).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TruthMines.Results.TidalPrimitiveInextendibility

variable {a : ℝ} {d y : ℝ → ℂ}

private lemma triangle (hd : ContinuousOn d (Ico a 0))
    (hm : IntegrableOn (fun s => |s| * ‖d s‖ ^ 2) (Ico a 0)) :
    IntegrableOn (fun v => ∫ s in Ioc a v, ‖d s‖ ^ 2) (Ico a 0) := by
  let μ := volume.restrict (Ico a 0)
  let D : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_snd
  let k := D.indicator (fun z => ‖d z.1‖ ^ 2)
  have hk : AEStronglyMeasurable k (μ.prod μ) :=
    (hd.norm.pow 2 |>.aestronglyMeasurable measurableSet_Ico).comp_fst.indicator hD
  have hi : Integrable k (μ.prod μ) := by
    apply (integrable_prod_iff hk).mpr
    constructor
    · filter_upwards with s
      have h : Integrable (fun _ : ℝ => ‖d s‖ ^ 2) μ := integrable_const _
      exact h.indicator measurableSet_Ici
    · refine hm.congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ico a 0) measurableSet_Ico] with s hs
      have he : (fun t => ‖k (s,t)‖) =
          (Ici s).indicator (fun _ => ‖d s‖ ^ 2) := by
        funext t
        simp [k, D, indicator, apply_ite norm]
      rw [he, integral_indicator measurableSet_Ici, show μ = volume.restrict (Ico a 0) from rfl,
        Measure.restrict_restrict measurableSet_Ici,
        show Ici s ∩ Ico a 0 = Ico s 0 from by
          ext t; simp only [mem_inter_iff, mem_Ici, mem_Ico]; grind,
        setIntegral_const, Real.volume_real_Ico, smul_eq_mul]
      simp [abs_of_neg hs.2, hs.2.le]
  refine hi.integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ico a 0) measurableSet_Ico] with v hv
  have he : (fun s => k (s,v)) = (Iic v).indicator (fun s => ‖d s‖ ^ 2) := rfl
  change (∫ s, k (s,v) ∂μ) = _
  rw [he, integral_indicator measurableSet_Iic]
  unfold μ
  rw [Measure.restrict_restrict measurableSet_Iic,
    show Iic v ∩ Ico a 0 = Icc a v from by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]; grind,
    integral_Icc_eq_integral_Ioc]

private lemma square_bound (hd : ContinuousOn d (Ico a 0))
    (hy : MemLp y 2 (volume.restrict (Ico a 0))) {v : ℝ} (hv : v ∈ Ico a 0) :
    ‖∫ s in a..v, d s * y s‖ ^ 2 ≤
      (∫ s in Ioc a v, ‖d s‖ ^ 2) * (∫ s in Ico a 0, ‖y s‖ ^ 2) := by
  have hsub : Icc a v ⊆ Ico a 0 := fun _ h => ⟨h.1, h.2.trans_lt hv.2⟩
  have hd2 : MemLp d 2 (volume.restrict (Icc a v)) :=
    (memLp_two_iff_integrable_sq_norm ((hd.mono hsub).aestronglyMeasurable measurableSet_Icc)).mpr
      (((hd.mono hsub).norm.pow 2).integrableOn_compact isCompact_Icc)
  have hy2 : MemLp y 2 (volume.restrict (Ioc a v)) := hy.mono_measure (Measure.restrict_mono (Ioc_subset_Icc_self.trans hsub) le_rfl)
  have hd' : MemLp d 2 (volume.restrict (Ioc a v)) := hd2.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc a v))
    (f := fun s => ‖d s‖) (g := fun s => ‖y s‖) Real.HolderConjugate.two_two
    (Eventually.of_forall fun s => norm_nonneg (d s))
    (Eventually.of_forall fun s => norm_nonneg (y s))
    (by simpa using hd'.norm) (by simpa using hy2.norm)
  rw [intervalIntegral.integral_of_le hv.1]
  have hn := norm_integral_le_integral_norm (μ := volume.restrict (Ioc a v))
    (fun s => d s * y s)
  simp only [norm_mul] at hn
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  have hdn : 0 ≤ ∫ s in Ioc a v, ‖d s‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hyn : 0 ≤ ∫ s in Ioc a v, ‖y s‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _) (hn.trans hh) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt hdn, Real.sq_sqrt hyn]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
    ((memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mp hy)
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ h => (Ioc_subset_Icc_self.trans hsub) h)) hdn

private lemma primitive_cont (hd : ContinuousOn d (Ico a 0)) :
    ContinuousOn (fun v => ∫ t in a..v, d t) (Ico a 0) := by
  intro v hv
  obtain ⟨w, hvw, hw⟩ := exists_between hv.2
  have haw := hv.1.trans hvw.le
  have hsub : Icc a w ⊆ Ico a 0 := fun _ h => ⟨h.1, h.2.trans_lt hw⟩
  have hi := (hd.mono hsub).integrableOn_compact (μ := volume) isCompact_Icc
  rw [← uIcc_of_le haw] at hi
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le haw] at hc
  apply (hc v ⟨hv.1, hvw.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hvw)]
    with t ht ht'
  exact ⟨ht.1, le_of_lt ht'⟩

private lemma primitive_deriv (hd : ContinuousOn d (Ico a 0)) {v : ℝ} (hv : v ∈ Ioo a 0) :
    HasDerivAt (fun x => ∫ t in a..x, d t) (d v) v := by
  have hsub : Icc a v ⊆ Ico a 0 := fun _ h => ⟨h.1, h.2.trans_lt hv.2⟩
  have hi := (hd.mono hsub).integrableOn_compact (μ := volume) isCompact_Icc
  rw [← uIcc_of_le hv.1.le] at hi
  have hc := hd.mono Ioo_subset_Ico_self
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo v hv)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hv))

private lemma primitive_mul (hd : ContinuousOn d (Ico a 0))
    (hm : IntegrableOn (fun s => |s| * ‖d s‖ ^ 2) (Ico a 0))
    (hc : ContinuousOn y (Ico a 0))
    (hy : MemLp y 2 (volume.restrict (Ico a 0))) :
    MemLp (fun v => ∫ s in a..v, d s * y s) 2 (volume.restrict (Ico a 0)) := by
  have h := primitive_cont (hd.mul hc)
  apply (memLp_two_iff_integrable_sq_norm (h.aestronglyMeasurable measurableSet_Ico)).mpr
  apply ((triangle hd hm).mul_const (∫ s in Ico a 0, ‖y s‖ ^ 2)).mono'
    ((h.norm.pow 2).aestronglyMeasurable measurableSet_Ico)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact square_bound hd hy hv

private lemma exp_mul (hi : IntegrableOn d (Ico a 0))
    (hd : ContinuousOn d (Ico a 0))
    (hy : MemLp y 2 (volume.restrict (Ico a 0))) :
    MemLp (fun v => Complex.exp (∫ s in a..v, d s) * y v) 2
      (volume.restrict (Ico a 0)) := by
  have he := (Complex.continuous_exp.comp_continuousOn (primitive_cont hd)).aestronglyMeasurable (μ := volume)
    measurableSet_Ico
  apply (hy.const_mul (Real.exp (∫ s in Ico a 0, ‖d s‖) : ℂ)).mono (he.mul hy.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
  rw [Pi.mul_apply, Function.comp_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Complex.norm_exp, intervalIntegral.integral_of_le hv.1]
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  exact setIntegral_mono_set hi.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ h => ⟨h.1.le, h.2.trans_lt hv.2⟩)

/-- Exact primitive criterion, including oscillatory forcing. The integrating
factor and its inverse are bounded by the L¹ norm of the damping. The
first moment controls the two primitive errors by the triangular estimate. -/
public theorem optical_primitive_iff {F : ℝ → ℂ}
    (hd : ContinuousOn d (Ico a 0))
    (hi : IntegrableOn d (Ico a 0))
    (hm : IntegrableOn (fun s => |s| * ‖d s‖ ^ 2) (Ico a 0))
    (hc : ContinuousOn y (Ico a 0))
    (hode : ∀ v ∈ Ioo a 0, HasDerivAt y (F v - d v * y v) v) :
    MemLp y 2 (volume.restrict (Ico a 0)) ↔
    ∃ P : ℝ → ℂ, ContinuousOn P (Ico a 0) ∧
      (∀ v ∈ Ioo a 0, HasDerivAt P (F v) v) ∧ MemLp P 2 (volume.restrict (Ico a 0)) := by
  constructor
  · intro hy
    refine ⟨fun v => y v + ∫ s in a..v, d s * y s, hc.add (primitive_cont (hd.mul hc)),
      ?_, hy.add (primitive_mul hd hm hc hy)⟩
    intro v hv
    exact ((hode v hv).add (primitive_deriv (hd.mul hc) hv)).congr_deriv (by simp)
  rintro ⟨P, hP, hP', hP2⟩
  let E := fun v => Complex.exp (∫ s in a..v, d s)
  have he : ContinuousOn E (Ico a 0) :=
    Complex.continuous_exp.comp_continuousOn (primitive_cont hd)
  let z := fun v => E v * (P v - y v)
  have hz : ContinuousOn z (Ico a 0) := he.mul (hP.sub hc)
  have hz' : ∀ v ∈ Ioo a 0, HasDerivAt z (d v * (E v * P v)) v := by
    intro v hv
    apply (((primitive_deriv hd hv).cexp).mul ((hP' v hv).sub (hode v hv))).congr_deriv
    dsimp [E]
    ring
  have hz2 : MemLp z 2 (volume.restrict (Ico a 0)) := by
    have hEP := exp_mul hi hd hP2
    have hV := primitive_mul hd hm (he.mul hP) hEP
    have h0 : MemLp (fun _ : ℝ => z a) 2 (volume.restrict (Ico a 0)) := memLp_const _
    apply (hV.add h0).ae_eq
    filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
    have hsub : Icc a v ⊆ Ico a 0 := fun _ h => ⟨h.1, h.2.trans_lt hv.2⟩
    have hint := ((hd.mul (he.mul hP)).mono hsub).integrableOn_compact
      (μ := volume) isCompact_Icc
    rw [← uIcc_of_le hv.1] at hint
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1 (hz.mono hsub)
      (fun s hs => hz' s ⟨hs.1, hs.2.trans hv.2⟩) hint.intervalIntegrable
    exact (congrArg (· + z a) h).trans (sub_add_cancel _ _)
  apply (hP2.sub (exp_mul hi.neg hd.neg hz2)).ae_eq
  filter_upwards with v
  change P v - Complex.exp (∫ s in a..v, -d s) * (E v * (P v - y v)) = y v
  unfold E
  rw [intervalIntegral.integral_neg, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, one_mul, sub_sub_cancel]

end TruthMines.Results.TidalPrimitiveInextendibility
