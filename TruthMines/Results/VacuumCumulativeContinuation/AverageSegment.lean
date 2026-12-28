module

public import TruthMines.Results.VacuumCumulativeContinuation.AverageInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Averaging over a family of segments and integration of the two singular kernels -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {t : ℝ} {U : Set Vec3} {f G : Vec3 → ℝ}

variable {r a b c : ℝ}

theorem kernel_bound (hr : 0 < r) {F : ℝ → ℝ} (hf : ContinuousOn F (Icc 0 r))
    (hb : -1 < b) (he : ∀ s ∈ Ioo 0 r, F s ≤ c*s^b) :
    (∫ s in (0:ℝ)..r, F s) ≤ c * (r ^ (b+1) / (b+1)) := by
  have hi : IntervalIntegrable (fun s => s^b) volume (0:ℝ) r :=
    intervalIntegral.intervalIntegrable_rpow' hb
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hr.le
    (hf.intervalIntegrable_of_Icc hr.le) (hi.const_mul c) he).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hb),
    Real.zero_rpow (by linarith : b+1 ≠ 0),sub_zero]

theorem integrate_segment (hr : 0 < r) {v : Vec3 → ℝ} {F : Vec3 → ℝ → ℝ}
    (hv : ContinuousOn v (ballAt t)) (hf : ContinuousOn f (ballAt t))
    (hF : ContinuousOn (Function.uncurry F) (ballAt t ×ˢ Icc 0 r))
    (he : ∀ x ∈ ballAt t, v x ≤ a*f x + b*∫ s in (0:ℝ)..r, F x s) :
    (∫ x in ballAt t, v x) ≤
      a * (∫ x in ballAt t, f x) + b * ∫ s in (0:ℝ)..r, ∫ x in ballAt t, F x s := by
  have hi : ContinuousOn (fun x => ∫ s in (0:ℝ)..r, F x s) (ballAt t) :=
    continuousOn_intervalIntegral_compact (isCompact_closedBall _ _) hr.le hF
  have h₁ := (hf.const_mul a).integrableOn_compact (μ := volume) (isCompact_closedBall _ _)
  have h₂ := (hi.const_mul b).integrableOn_compact (μ := volume) (isCompact_closedBall _ _)
  refine (setIntegral_mono_on (hv.integrableOn_compact (μ := volume) (isCompact_closedBall _ _))
    (h₁.add h₂) measurableSet_closedBall he).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,swap_time hr.le hF]

theorem average_segment (hr : 0 < r) {v : ℝ} {F : Vec3 → ℝ → ℝ}
    (hf : ContinuousOn f disk) (hF : ContinuousOn (Function.uncurry F) (disk ×ˢ Icc 0 r))
    (he : ∀ y ∈ disk, v ≤ a*f y + b*∫ s in (0:ℝ)..r, F y s) :
    diskVol * v ≤
      a * (∫ y in disk, f y) + b * ∫ s in (0:ℝ)..r, ∫ y in disk, F y s := by
  rw [← disk_const]
  simpa only [ballAt,neg_neg,disk] using
    integrate_segment (t := -1) (a := a) (b := b) (v := fun _ => v) (f := f)
      (F := F) hr continuousOn_const (by simpa only [ballAt,neg_neg,disk] using hf)
      (by simpa only [ballAt,neg_neg,disk] using hF)
      (by simpa only [ballAt,neg_neg,disk] using he)

end TruthMines.Results.VacuumCumulativeContinuation
