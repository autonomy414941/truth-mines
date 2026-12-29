module

public import TruthMines.Results.NullFaceAttachment.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Localization by simultaneous homotheties -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Optical Chart

variable {g : Optical} {r : ℝ} {p : Event}

lemma rescale_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {A B : Set E} {f : E → ℝ}
    (hr : r ≠ 0) (ha : MeasurableSet A) (hb : MapsTo (fun z => r • z) B A)
    (hf : IntegrableOn f A) : IntegrableOn (fun z => f (r • z)) B := by
  have hi := (integrable_comp_smul_iff volume (A.indicator f) hr).mpr
    ((integrable_indicator_iff ha).mpr hf)
  have hm : MeasurableSet ((fun z => r • z) ⁻¹' A) :=
    ha.preimage (measurable_const.smul measurable_id)
  apply IntegrableOn.mono_set _ (show B ⊆ ((fun z => r • z) ⁻¹' A) from hb)
  exact hi.integrableOn.congr_fun (fun z hz => indicator_of_mem (show r • z ∈ A from hz) f) hm

lemma scaled_norm (hr : 0 < r) (p : Event) : ‖r • p‖ = r*‖p‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]

lemma slab_side : slab = side 1 := by
  ext p
  change (p.1 ∈ Ico (-1:ℝ) 0 ∧ p.2.1 ∈ disc 1 ∧ p.2.2 ∈ seg 1) ↔
    ‖p‖ ≤ 1 ∧ p.1 < 0
  rw [disc_iff,seg_iff,norm_iff,abs_le]
  simp only [mem_Ico]
  grind

lemma capped_side : capped = closedSide 1 := by
  ext p
  change (p.1 ∈ Icc (-1:ℝ) 0 ∧ p.2.1 ∈ disc 1 ∧ p.2.2 ∈ seg 1) ↔
    ‖p‖ ≤ 1 ∧ p.1 ≤ 0
  rw [disc_iff,seg_iff,norm_iff,abs_le]
  simp only [mem_Icc]
  grind

lemma scale_capped (hr : 0 < r) (hp : p ∈ capped) : r • p ∈ closedSide r := by
  rw [capped_side] at hp
  exact ⟨by rw [scaled_norm hr];simpa using mul_le_mul_of_nonneg_left hp.1 hr.le,
    mul_nonpos_of_nonneg_of_nonpos hr.le hp.2⟩

lemma scale_side (hr : 0 < r) (hp : p ∈ slab) : r • p ∈ side r :=
  ⟨(scale_capped hr (slab_capped hp)).1,
    mul_neg_of_pos_of_neg hr (show p ∈ side 1 from slab_side ▸ hp).2⟩

lemma scale_slab (hr : r ∈ Ioc (0:ℝ) 1) (hp : p ∈ slab) : r • p ∈ slab := by
  have h := scale_side hr.1 hp
  rw [slab_side]
  exact ⟨h.1.trans hr.2,h.2⟩

lemma scale_time (hr : r ∈ Ioc (0:ℝ) 1) :
    MapsTo (fun t => r*t) (Ico (-1:ℝ) 0) (Ico (-1:ℝ) 0) := by
  intro t ht
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left ht.1 hr.1.le,hr.2],
    mul_neg_of_pos_of_neg hr.1 ht.2⟩

lemma scale_smooth (r : ℝ) (p : Event) :
    ContDiffAt ℝ ∞ (fun x => r • x) p := contDiffAt_id.const_smul _

lemma scale_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Event → E} (hf : DifferentiableAt ℝ f (r • p)) :
    fderiv ℝ (fun x => f (r • x)) p = r • fderiv ℝ f (r • p) := by
  have h : HasFDerivAt (fun x => r • x) (r • ContinuousLinearMap.id ℝ Event) p :=
    (hasFDerivAt_id p).const_smul r
  refine (hf.hasFDerivAt.comp p h).fderiv.trans ?_
  exact ContinuousLinearMap.ext fun V => map_smul (fderiv ℝ f (r • p)) r V

lemma scale_map {f : Event → Event} (hr : r ≠ 0) (hf : DifferentiableAt ℝ f (r • p)) :
    fderiv ℝ (fun x => r⁻¹ • f (r • x)) p = fderiv ℝ f (r • p) := by
  have h : DifferentiableAt ℝ (fun x => f (r • x)) p :=
    hf.comp p ((scale_smooth r p).differentiableAt (by simp))
  rw [show (fun x => r⁻¹ • f (r • x)) = r⁻¹ • (fun x => f (r • x)) from rfl,
    fderiv_const_smul h,scale_deriv hf,inv_smul_smul₀ hr]

end TruthMines.Results.NullFaceAttachment
