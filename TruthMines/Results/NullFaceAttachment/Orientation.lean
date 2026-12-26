module

public import TruthMines.Results.NullFaceAttachment.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Automatic orientation on the crossing component -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

namespace Overlap

variable {g : Optical} {Y : Chart} {m : Event → Form} {C : ℝ}
  (d : Overlap g Y m) {p : Event}
include d

lemma dt_cont (hp : p ∈ Y.source) : ContinuousAt (fun x => dt Y x U) p :=
  (((d.smooth _ hp).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).fst

lemma dt_ne (hc : 0 < C) (ho : OpticalBounds g C) (ht : Target m C) (hp : p ∈ Y.source) :
    dt Y p U ≠ 0 := left_ne_zero_of_mul (d.sign hc ho ht hp).ne'

/-- No orientation on other components of the overlap is needed.
The time coordinate has the correct sign on the tail of the
crossing because v approaches zero from the negative side. -/
lemma axis_positive (hc : 0 < C) (ho : OpticalBounds g C) (ht : Target m C) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), 0 < dt Y (ray Y 0 s) U := by
  obtain ⟨a,ha,he⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp d.exit.1
  have hi : ∀ᶠ s in 𝓝[<] (0:ℝ), s ∈ Ico a 0 :=
    mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨a,ha,subset_rfl⟩
  have hy (s : ℝ) (hs : s ∈ Ico a 0) : (s,(0:Space)) ∈ Y.target := he hs
  let f := fun s => (ray Y 0 s).1
  let f' := fun s => (vertical Y (ray Y 0 s)).1
  have hd (s : ℝ) (hs : s ∈ Ico a 0) : HasDerivAt f (f' s) s :=
    fstD (d.ray_deriv (hy s hs))
  have hf : Tendsto f (𝓝[<] 0) (𝓝 0) := d.exit.2.fst_nhds
  filter_upwards [hi] with s hs
  have hv : f s < 0 := (d.source (ray_src (hy s hs))).2.1
  obtain ⟨b,hb,hb'⟩ := ((hf.eventually_const_lt hv).and
    (show ∀ᶠ t in 𝓝[<] (0:ℝ), t ∈ Ioo s 0 from Ioo_mem_nhdsLT hs.2)).exists
  have hsub : Icc s b ⊆ Ico a 0 := fun _ h => ⟨hs.1.trans h.1,h.2.trans_lt hb'.2⟩
  obtain ⟨t,hst,ht'⟩ := exists_hasDerivAt_eq_slope f f' hb'.1
    (fun _ h => (hd _ (hsub h)).continuousAt.continuousWithinAt)
    (fun _ h => hd _ (hsub (Ioo_subset_Icc_self h)))
  have hv' : 0 < f' t := ht'.symm ▸ div_pos (sub_pos.mpr hb) (sub_pos.mpr hb'.1)
  have ht0 := hsub (Ioo_subset_Icc_self hst)
  have hpos := pos_of_mul_pos_left (d.sign hc ho ht (ray_src (hy _ ht0))) hv'.le
  by_contra! hn
  have hm : Icc s t ⊆ Ico a 0 := (Icc_subset_Icc le_rfl hst.2.le).trans hsub
  have hh : ContinuousOn (fun r => dt Y (ray Y 0 r) U) (Icc s t) := by
    intro r hr
    have hx := hy _ (hm hr)
    exact ((d.dt_cont (ray_src hx)).comp (d.ray_deriv hx).continuousAt).continuousWithinAt
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hst.1.le hh (show (0:ℝ) ∈ Icc _ _ from ⟨hn,hpos.le⟩)
  exact d.dt_ne hc ho ht (ray_src (hy _ (hm hr))) hr'

omit d in
def positive (Y : Chart) : Set Event := {p ∈ Y.source | 0 < dt Y p U}

lemma positive_open : IsOpen (positive Y) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  exact inter_mem (Y.open_source.mem_nhds hp.1) ((d.dt_cont hp.1).eventually (lt_mem_nhds hp.2))

end Overlap

end TruthMines.Results.NullFaceAttachment
