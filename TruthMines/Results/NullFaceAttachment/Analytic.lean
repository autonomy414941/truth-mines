module

public import TruthMines.Results.NullFaceAttachment.OrientChart
public import TruthMines.Results.NullFaceAttachment.Energy
public import TruthMines.Results.NullFaceAttachment.Cost
public import TruthMines.Results.NullFaceAttachment.Statement.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Applying the two local conclusions without orientation assumptions -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

variable {g : Optical} {Y : Chart} {m : Event → Form} {C K : ℝ}

lemma optical_mono (hg : OpticalBounds g C) (hc : 0 < C) (hk : C ≤ K) :
    OpticalBounds g K := by
  refine ⟨fun p hp => ⟨(one_div_le_one_div_of_le hc hk).trans (hg.lapse _ hp).1,
    (hg.lapse _ hp).2.trans hk⟩,fun _ hp => (hg.shift _ hp).trans hk,?_,hg.symm⟩
  intro p hp x
  have h := hg.angular _ hp x
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hk
    (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h.1) hc)),
    h.2.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))⟩

lemma target_mono (h : Target m C) (hc : 0 < C) (hk : C ≤ K) : Target m K := by
  have hk' := hc.trans_le hk
  refine ⟨h.continuous,h.symm,?_,?_⟩
  · intro y hy V
    apply le_of_mul_le_mul_left _ hc
    linarith only [mul_le_mul_of_nonneg_left (h.spatial _ hy V) hk'.le,
      mul_le_mul_of_nonneg_right hk (sq_nonneg ‖V‖),
      mul_le_mul_of_nonneg_right hk (show 0 ≤ C*K*V.1^2 by positivity)]
  intro y hy V
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left (h.cone _ hy V) hk'.le,
    mul_le_mul_of_nonneg_right hk (sq_nonneg V.1),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ C*K*‖V.2‖^2 by positivity)]

lemma geometry (hc : 1 ≤ C) (ho : OpticalBounds g C) (ht : Target m C)
    (h : Overlap g Y m) (hl : longitudinal g) : attaches Y :=
  h.orig_attaches (h.crossing hc ho ht hl).attachment

lemma patch_energy (hc : 1 ≤ C) (ht : Target m C) (h : Overlap g Y m)
    (ha : g.admissible) : attaches Y ∧ (oneSided Y m → g.finitePatch) := by
  have hl := Longitudinal.cost_control ha
  obtain ⟨hr,_,_,D,_,hd,_,_,_,hb,_⟩ := id ha
  have ho := Longitudinal.bounds hr hb
  let d := h.crossing (hc.trans (le_max_left C D))
    (optical_mono ho (zero_lt_one.trans_le hd) (le_max_right C D))
    (target_mono ht (zero_lt_one.trans_le hc) (le_max_left C D)) hl
  refine ⟨h.orig_attaches d.attachment,?_⟩
  rintro ⟨ε,hε,hh⟩
  exact d.patch ha ⟨ε,hε,hh.mono_set (fun _ hh => ⟨hh.1.1,hh.2⟩)⟩

end TruthMines.Results.NullFaceAttachment
