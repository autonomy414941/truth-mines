module

public import TruthMines.Results.VacuumPastContinuation.Optics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Appending a straight timelike segment -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

namespace Travel

variable {O : Optics} {a b t s : ℝ} {v : ℝ → Space} {x : Space}

def append (v : ℝ → Space) (b : ℝ) (w : Space) (s : ℝ) :=
  if s ≤ b then v s else w

theorem before (_hv : Control a b v) (hs : s ∈ Icc a b) (w : Space) :
    walk a (append v b w) s = walk a v s := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hs.1] at hr
  exact ite_eq_left (hr.2.trans hs.2)

theorem Control.append_left (hv : Control a b v) (w : Space) :
    IntervalIntegrable (append v b w) volume a b := by
  refine IntervalIntegrable.congr (f := v) (fun s hs => ?_) hv.int
  rw [uIoc_of_le hv.le] at hs
  exact (ite_eq_left hs.2).symm

theorem append_right (ht : b ≤ t) (v : ℝ → Space) (w : Space) :
    IntervalIntegrable (append v b w) volume b t := by
  refine IntervalIntegrable.congr (f := fun _ => w) (fun s hs => ?_) intervalIntegrable_const
  rw [uIoc_of_le ht] at hs
  exact (ite_eq_right hs.1.not_ge).symm

theorem after (hv : Control a b v) (ht : b ≤ t) (w : Space) :
    walk a (append v b w) t = walk a v b + (t-b) • w := by
  have he : (∫ r in b..t, append v b w r) = (t-b) • w := by
    rw [← intervalIntegral.integral_const]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le ht] at hs
    exact ite_eq_right hs.1.not_ge
  unfold walk
  rw [← intervalIntegral.integral_add_adjacent_intervals (hv.append_left w) (append_right ht v w),he]
  exact congrArg (· + (t-b) • w) (before hv (right_mem_Icc.mpr hv.le) w)

theorem Control.extend (hv : Control a b v) (ht : b ≤ t) (w : Space) :
    Control a t (append v b w) := by
  obtain ⟨M,hM⟩ := hv.bound
  refine ⟨hv.le.trans ht,(hv.append_left w).trans (append_right ht v w),⟨max M ‖w‖,?_⟩,?_⟩
  · intro s hs
    unfold append
    split
    · exact (hM s ⟨hs.1,by assumption⟩).trans (le_max_left _ _)
    exact le_max_right _ _
  have hn : ∀ᵐ r : ℝ, r ≠ -b := by simp [ae_iff]
  filter_upwards [hv.reg,hn] with r hr hne h
  rcases lt_or_gt_of_ne (show -r ≠ b by exact fun h => hne (neg_eq_iff_eq_neg.mp h)) with l|l
  · refine (hr ⟨h.1,l⟩).congr ?_
    filter_upwards [gt_mem_nhds l] with u hu using (ite_eq_left (le_of_lt hu)).symm
  refine (continuousAt_const (y := w)).congr ?_
  filter_upwards [lt_mem_nhds l] with u hu using (ite_eq_right (not_le.mpr hu)).symm

theorem Hits.forward (h : Hits O a b x) (ht : b ≤ t) (w : Space)
    (hw : ∀ s ∈ Icc b t, O.F s (x + (s-b) • w) w ≤ 1) :
    Hits O a t (x + (t-b) • w) := by
  obtain ⟨v,hv,rfl⟩ := h
  refine ⟨_,⟨hv.1.extend ht w,?_⟩,after hv.1 ht w⟩
  intro s hs
  by_cases l : s ≤ b
  · rw [before hv.1 ⟨hs.1,l⟩,append,ite_eq_left l]
    exact hv.2 s ⟨hs.1,l⟩
  rw [after hv.1 (le_of_not_ge l),append,ite_eq_right l]
  exact hw s ⟨le_of_not_ge l,hs.2⟩

end Travel

end TruthMines.Results.VacuumPastContinuation
