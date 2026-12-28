module

public import TruthMines.Results.NullFaceAttachment.Orientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Passing to the positively oriented part of the transition -/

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

/-- Restricting to positive time orientation preserves relative
closedness, even for a disconnected overlap. -/
def oriented : Chart where
  toFun := Y
  invFun := Y.symm
  source := positive Y
  target := Y.target ∩ Y.symm ⁻¹' positive Y
  map_source' := by
    intro p hp
    exact ⟨Y.map_source hp.1,show Y.symm (Y p) ∈ positive Y by rw [Y.left_inv hp.1]; exact hp⟩
  map_target' := fun _ h => h.2
  left_inv' := fun _ hp => Y.left_inv hp.1
  right_inv' := fun _ hy => Y.right_inv hy.1
  open_source := d.positive_open
  open_target := Y.isOpen_inter_preimage_symm d.positive_open
  continuousOn_toFun := Y.continuousOn.mono (fun _ hp => hp.1)
  continuousOn_invFun := Y.symm.continuousOn.mono inter_subset_left

lemma orient (hc : 0 < C) (ho : OpticalBounds g C) (ht : Target m C) :
    Overlap g d.oriented m := by
  refine ⟨fun _ h => d.source h.1,fun _ h => d.target h.1,?_,
    fun _ h => d.smooth _ h.1,fun _ h => d.inverse _ h.1,fun _ h => d.metric _ h.1,
    fun _ h => d.isometry _ h.1,?_,d.exit.2⟩
  · intro p hp y hy hh
    have hi : (p,y) ∈ closure {z : Event × Event | z.1 ∈ Y.source ∧ Y z.1 = z.2} :=
      by
        refine closure_mono ?_ hh
        intro z h
        exact ⟨h.1.1,h.2⟩
    obtain ⟨ha,he⟩ := d.graph _ hp _ hy hi
    refine ⟨⟨ha,?_⟩,he⟩
    by_contra! hn
    have hn' := lt_of_le_of_ne hn (d.dt_ne hc ho ht ha)
    have hd : ∀ᶠ z : Event × Event in 𝓝 (p,y), dt Y z.1 U < 0 :=
      (continuousAt_fst (p := (p,y))).eventually ((d.dt_cont ha).eventually (gt_mem_nhds hn'))
    obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp hh).and_eventually hd).exists
    exact hz'.not_ge hz.1.2.le
  · filter_upwards [d.exit.1,d.axis_positive hc ho ht] with s hs hs'
    exact ⟨hs,Y.map_target hs,hs'⟩

lemma orig_attaches (ha : attaches d.oriented) : attaches Y := by
  obtain ⟨r,hr,hh,he⟩ := ha
  exact ⟨r,hr,fun _ h => (hh h).1,he⟩

def crossing (hc : 1 ≤ C) (ho : OpticalBounds g C) (ht : Target m C)
    (hl : longitudinal g) : Crossing g d.oriented m :=
  ⟨C,hc,ho,hl,ht,d.orient (zero_lt_one.trans_le hc) ho ht,fun _ h => h.2⟩

end Overlap

end TruthMines.Results.NullFaceAttachment
