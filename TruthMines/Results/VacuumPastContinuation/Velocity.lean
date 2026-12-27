module

public import TruthMines.Results.VacuumPastContinuation.Statement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Past directed paths with bounded integrable velocities -/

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

def walk (a : ℝ) (v : ℝ → Space) (s : ℝ) := ∫ r in a..s, v r

@[simp] theorem walk_start (a : ℝ) (v : ℝ → Space) : walk a v a = 0 := by
  simp [walk]

/-- Only a.e. continuity in future time is needed to test the atlas curves. -/
structure Control (a b : ℝ) (v : ℝ → Space) : Prop where
  le : a ≤ b
  int : IntervalIntegrable v volume a b
  bound : ∃ M : ℝ, ∀ s ∈ Icc a b, ‖v s‖ ≤ M
  reg : ∀ᵐ r : ℝ, -r ∈ Ioo a b → ContinuousAt v (-r)

variable {a b t s : ℝ} {v : ℝ → Space}

theorem Control.short (hv : Control a b v) (ht : t ∈ Icc a b) :
    Control a t v := by
  obtain ⟨M,hM⟩ := hv.bound
  refine ⟨ht.1,hv.int.mono_set ?_,⟨M, fun s hs => hM s ⟨hs.1,hs.2.trans ht.2⟩⟩,?_⟩
  · rw [uIcc_of_le ht.1,uIcc_of_le hv.le]
    exact Icc_subset_Icc le_rfl ht.2
  filter_upwards [hv.reg] with r hr h using hr ⟨h.1,h.2.trans_le ht.2⟩

theorem Control.traverse (hv : Control a b v) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    walk a v t - walk a v s = ∫ r in s..t, v r := by
  have i : IntervalIntegrable v volume s t := hv.int.mono_set (by
    rw [uIcc_of_le ht.1,uIcc_of_le hv.le]
    exact Icc_subset_Icc hs.1 ht.2)
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals (hv.short hs).int i).symm

theorem Control.distance (hv : Control a b v) {M : ℝ} (hM : ∀ r ∈ Icc a b, ‖v r‖ ≤ M)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    ‖walk a v t - walk a v s‖ ≤ M * (t-s) := by
  rw [hv.traverse hs ht,← abs_of_nonneg (sub_nonneg.mpr ht.1)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => hM r ?_
  rw [uIoc_of_le ht.1] at hr
  exact ⟨hs.1.trans hr.1.le,hr.2.trans ht.2⟩

theorem Control.distance_zero (hv : Control a b v) {M : ℝ} (hM : ∀ r ∈ Icc a b, ‖v r‖ ≤ M)
    (ht : t ∈ Icc a b) : ‖walk a v t‖ ≤ M * (t-a) := by
  simpa only [walk_start,sub_zero] using hv.distance hM (left_mem_Icc.mpr hv.le) ht

theorem Control.cont (hv : Control a b v) : ContinuousOn (walk a v) (Icc a b) := by
  unfold walk
  rw [← uIcc_of_le hv.le]
  exact intervalIntegral.continuousOn_primitive_interval' hv.int left_mem_uIcc

theorem Control.slope (hv : Control a b v) (hs : s ∈ Ioo a b) (hc : ContinuousAt v s) :
    HasDerivAt (walk a v) (v s) s := by
  have hx : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hi : IntegrableOn v (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hv.le).mp hv.int
  exact intervalIntegral.integral_hasDerivAt_right (hv.short hx).int
    ⟨_, Icc_mem_nhds hs.1 hs.2, hi.aestronglyMeasurable⟩ hc

theorem stationary (hab : a ≤ b) : Control a b (fun _ => 0) := by
  exact ⟨hab, intervalIntegrable_const, ⟨0,fun _ _ => by simp⟩,
    Eventually.of_forall fun _ _ => continuousAt_const⟩

theorem stationary_pos (a s : ℝ) : walk a (fun _ => 0) s = 0 := by
  simp [walk]

end Travel

end TruthMines.Results.VacuumPastContinuation
