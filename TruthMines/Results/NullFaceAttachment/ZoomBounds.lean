module

public import TruthMines.Results.NullFaceAttachment.Zoom
public import TruthMines.Results.WeakNullPatchEnergy.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Preservation of all optical hypotheses on smaller boxes -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Optical Chart

namespace zoom

variable {g : Optical} {r C H : ℝ} {p : Event}

lemma damp (hr : r ∈ Ioc (0:ℝ) 1) {x a : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) :
    r*x ≤ a := (mul_le_of_le_one_left hx hr.2).trans ha

lemma bound (hr : r ∈ Ioc (0:ℝ) 1) (hp : g.RegularAt (r • p))
    (hb : g.BoundedAt C H (r • p)) : (zoom g r).BoundedAt C H p := by
  have hd := scale_deriv (hp.lapse.differentiableAt (by simp))
  have hd' := scale_deriv (hp.shift.differentiableAt (by simp))
  change fderiv ℝ (zoom g r).a p = _ at hd
  change fderiv ℝ (zoom g r).b p = _ at hd'
  refine ⟨hb.lower,hb.upper,hb.shift,hb.coercive,hb.major,hb.xx,hb.xy,hb.yy,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hd,smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr.1]
    exact damp hr (abs_nonneg _) hb.daU
  · rw [christ,scaled_norm hr.1]
    exact damp hr (norm_nonneg _) hb.UU
  · intro x
    rw [hd',smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
    exact damp hr (norm_nonneg _) (hb.db _)
  · intro x
    rw [hd,smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr.1]
    exact damp hr (abs_nonneg _) (hb.da _)
  · intro x
    rw [christ,scaled_norm hr.1]
    exact damp hr (norm_nonneg _) (hb.UA _)
  · intro x
    rw [christ,L_eq,Prod.smul_fst,smul_eq_mul,abs_mul,abs_of_pos hr.1]
    exact damp hr (abs_nonneg _) (hb.LA _)
  · intro x y
    rw [christ,Q_eq,mul_smul,← smul_sub,scaled_norm hr.1]
    exact damp hr (norm_nonneg _) (hb.AA _ _)
  · intro x y
    rw [Q_eq,abs_mul,abs_of_pos hr.1]
    exact damp hr (abs_nonneg _) (hb.optical _ _)

lemma cross (hr : r ∈ Ioc (0:ℝ) 1) (hg : g.crossControl) :
    (zoom g r).crossControl := by
  intro ε hε
  obtain ⟨a,ha,hh⟩ := hg _ hε
  refine ⟨a,ha,?_⟩
  intro p hp hu i hi j hj
  have hu' : (r • p).2.2 ∈ seg a := by
    rw [seg_iff,Prod.smul_snd,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hr.1]
    exact damp hr (abs_nonneg _) (seg_iff.mp hu)
  have h := hh _ (scale_slab hr hp) hu' i hi j hj
  have he : r • (p.1,p.2.1,(0:ℝ)) = ((r • p).1,(r • p).2.1,(0:ℝ)) := by
    ext <;> simp
  rw [Q_eq,Q_eq,size_eq hr.1,he,← mul_sub,abs_mul,abs_of_pos hr.1]
  linarith only [mul_le_mul_of_nonneg_left h hr.1.le,
    mul_le_mul_of_nonneg_left hr.2 hε.le]

lemma focal (hr : r ∈ Ioc (0:ℝ) 1) (hg : g.regular)
    {h : ℝ → ℝ} (hc : 1 ≤ C) (hb : g.bounded C h) (hf : g.focusing C h) :
    (zoom g r).focusing C (fun v => h (r*v)) := by
  intro p hp hu
  have hi := scale_slab hr hp
  have hz : (r • p).2.2 = 0 := by simp [hu]
  obtain ⟨h1,h2⟩ := hf _ hi hz
  have hd := ((hg _ hi).expansion_smooth (hb _ hi)).differentiableAt (by simp)
  constructor
  · rw [expansion_eq,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr.1]
    exact damp hr (abs_nonneg _) h1
  · have hd' : DifferentiableAt ℝ (fun x => g.expansion (r • x)) p :=
      hd.comp p ((scale_smooth r p).differentiableAt (by simp))
    rw [expansion_eq,fderiv_const_smul hd',scale_deriv hd,L_eq,smul_apply,
      smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,abs_of_pos hr.1,size_eq hr.1]
    have hr' : r^2 ≤ 1 := by nlinarith [hr.1,hr.2]
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg r),
      mul_le_mul_of_nonneg_left hr' (zero_le_one.trans hc)]

lemma admissible (hr : r ∈ Ioc (0:ℝ) 1) (hg : g.admissible) :
    (zoom g r).admissible := by
  obtain ⟨hg,hn,hx,C,h,hc,hh,ht,hi,hb,hf⟩ := hg
  refine ⟨fun _ hp => regular (hg _ (scale_slab hr hp)),fun _ hp =>
    null (hg _ (scale_slab hr hp)) (hn _ (scale_slab hr hp)),cross hr hx,C,
    fun v => h (r*v),hc,fun _ hv => hh _ (scale_time hr hv),
    ht.comp (continuous_const.mul continuous_id).continuousOn (scale_time hr),
    rescale_integral hr.1.ne' measurableSet_Ico (scale_time hr) hi,fun p hp =>
    bound hr (hg _ (scale_slab hr hp)) (hb _ (scale_slab hr hp)),
    focal hr hg hc hb hf⟩

end zoom

end TruthMines.Results.NullFaceAttachment
