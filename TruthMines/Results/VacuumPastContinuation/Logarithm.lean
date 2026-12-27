module

public import TruthMines.Results.VacuumPastContinuation.NormalRate
public import TruthMines.Results.VacuumPastContinuation.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integrate the vertical logarithmic estimate up to the initial slice -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

def driftLog (g : Tensor) (q v : V) := changeRate g q v / sizeSq (g q) v

theorem driftLog_le {g : Tensor} {q v : V} {A : ℝ} (h : Block (g q))
    (ha : variationLe g q A) (hv : v ∈ unit) :
    |driftLog g q v| ≤ A := by
  have hp := h.definite (unit_ne hv)
  rw [driftLog,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact changeRate_le h ha v

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} (B : Bounds P S₀ c D A)

include B

theorem Bounds.drift_cont {q v : V} (hq : q 0 < 0) (hv : v ∈ unit) :
    ContinuousAt (fun p => driftLog (form P c.symm) p v) q := by
  have hr (w : V) : ContinuousAt (fun p => rate (form P c.symm) p (event 1 0) w) q :=
    (B.joint (w := event 1 0) (v := w) hq).continuousAt.comp (f := fun p => (p,event 1 0,w))
      (show ContinuousAt (fun p => (p,event 1 0,w)) q by fun_prop)
  have hc : ContinuousAt (fun p => sizeSq (form P c.symm p) v) q :=
    (B.size_smooth contDiffAt_id hq contDiffAt_const).continuousAt
  exact ((hr _).neg.add (continuousAt_const.mul (hr _))).div hc
    ((B.block hq).definite (unit_ne hv)).ne'

theorem Bounds.int01 : IntervalIntegrable A volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr B.int

theorem Bounds.nonnegative : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] A :=
  (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ ht => B.nn _ ht)

theorem Bounds.log_bound {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {x : Space}
    (hx : x ∈ labels c D s) {v : V} (hv : v ∈ unit) :
    |height (form P c.symm (event (-1) x)) v - height (form P c.symm (event (-s) x)) v| ≤
      ∫ r in (0 : ℝ)..1, A r := by
  let f (t : ℝ) := event (-t) x
  let g := form P c.symm
  let d (t : ℝ) := driftLog g (f t) v
  have hpos {t : ℝ} (ht : t ∈ uIcc s 1) : 0 < t := by
    rw [uIcc_of_le hs.2] at ht
    exact hs.1.trans_le ht.1
  have hi : IntervalIntegrable d volume s 1 := by
    have hf : Continuous f := by simp only [f,event_sum]; fun_prop
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((B.drift_cont (q := f t) (neg_lt_zero.mpr (hpos ht)) hv).comp
      hf.continuousAt).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ uIcc s 1) :
      HasDerivAt (fun u => height (g (f u)) v) (d t) t :=
    (B.positive_deriv (hpos ht) x v).log
      ((B.block (q := f t) (neg_lt_zero.mpr (hpos ht))).definite (unit_ne hv)).ne'
  have hI : IntervalIntegrable A volume s 1 := B.int01.mono_set (by
    rw [uIcc_of_le hs.2,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hs.1.le le_rfl)
  have hest (r) (hr : r ∈ Ioc s (1 : ℝ)) : ‖d r‖ ≤ A r := by
    rw [Real.norm_eq_abs]
    have hp := hs.1.trans hr.1
    exact driftLog_le (B.block (q := f r) (neg_lt_zero.mpr hp))
      (B.bound r ⟨hp,hr.2⟩ x (B.vertical hs.1 hr.1.le hx)) hv
  have h := intervalIntegral.norm_integral_le_of_norm_le hs.2 (Eventually.of_forall hest) hI
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,Real.norm_eq_abs] at h
  exact h.trans (intervalIntegral.integral_mono_interval hs.1.le hs.2 le_rfl
    B.nonnegative B.int01)

end Geometry

end TruthMines.Results.VacuumPastContinuation
