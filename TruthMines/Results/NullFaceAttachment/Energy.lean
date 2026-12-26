module

public import TruthMines.Results.NullFaceAttachment.LocalGeometry
public import TruthMines.Results.NullFaceAttachment.Attachment
import TruthMines.Results.WeakNullPatchEnergy.Solution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finite derivative energy at one crossing forces finite optical patch energy -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

namespace Crossing

variable {g : Optical} {Y : Chart} {m : Event → Form} (d : Crossing g Y m) {p : Event}
include d

lemma patch_of_attaches (ha : attaches Y) (hg : g.admissible)
    (hi : ∃ ε : ℝ, 0 < ε ∧ IntegrableOn
      (fun y => ‖fderiv ℝ m y‖ ^ 2) (Y.target ∩ ball 0 ε)) :
    g.finitePatch := by
  obtain ⟨ε,hε,hi⟩ := hi
  obtain ⟨A⟩ := ha.collar (lt_min hε zero_lt_one)
  obtain ⟨K,hK,hu,hm⟩ := d.comparisons
  have hx : Chart.finiteMetric (zoom g A.r) A.chart 2 := by
    refine ⟨A.attached d,K,fun y => m (A.r • y),hK,
      fun _ hp => A.uniform d hu hp,A.represents d (min_le_right _ _) hm,?_⟩
    have he := derivative_scale A.hr.1 d.hit.metric (hi.mono_set
      (Set.inter_subset_inter_right Y.target (ball_subset_ball (min_le_left ε 1))))
    apply he.mono_set
    rintro _ ⟨p,hp,rfl⟩
    exact A.image_slab hp d.hit.source
  exact zoom.patch A.hr (weak_null_patch_energy.1 _ _ (zoom.admissible A.hr hg) (Or.inl hx)).1

/-- The local obstruction makes no prior assumption about how much
of a neighborhood is visible from the second chart. -/
theorem patch (hg : g.admissible) (hi : ∃ ε : ℝ, 0 < ε ∧ IntegrableOn
      (fun y => ‖fderiv ℝ m y‖ ^ 2) (Y.target ∩ ball 0 ε)) :
    g.finitePatch := d.patch_of_attaches d.attachment hg hi

end Crossing

end TruthMines.Results.NullFaceAttachment
