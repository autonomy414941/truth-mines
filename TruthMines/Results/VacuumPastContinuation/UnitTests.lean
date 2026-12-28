module

public import TruthMines.Results.VacuumPastContinuation.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unit sphere tests for weighted variation and metric distortion -/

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

def unit : Set V := Metric.sphere 0 1

theorem unit_compact : IsCompact unit := isCompact_sphere _ _

theorem unit_ne {v : V} (hv : v ∈ unit) : v ≠ 0 :=
  norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv]; norm_num)

theorem unit_factor {v : V} (hv : v ≠ 0) :
    ∃ w ∈ unit, ∃ r : ℝ, 0 < r ∧ v = r • w := by
  have h := norm_pos_iff.mpr hv
  exact ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']),
    ‖v‖,h,(smul_inv_smul₀ h.ne' v).symm⟩

/-- Operator inequality for the first derivative of the metric relative to
the flat connection of the splitting. All slots use the normal observer.
The lapse multiplies the norm. -/
def variationLe (m : Tensor) (q : V) (A : ℝ) : Prop :=
  ∀ w v : V,
    Real.sqrt (-m q 0 0) * |fderiv ℝ (fun y => quad (m y) v) q w| ≤
      A * Real.sqrt (sizeSq (m q) w) * sizeSq (m q) v

/-- A single integrable slice majorant, tested only in the given past
set at and above the initial surface. The variable of integration is
minus the splitting time. -/
def finiteVariation {X : Type*} [TopologicalSpace X] (P : Presentation X)
    (c : Chart X) (D : Set X) : Prop :=
  ∃ A : ℝ → ℝ, ContinuousOn A (Ioc 0 1) ∧ IntegrableOn A (Ioc 0 1) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ A s ∧
      ∀ x : Space, c.symm (event (-s) x) ∈ D →
        variationLe (form P c.symm) (event (-s) x) (A s)

abbrev test := directional

theorem test_iff {g : Tensor} {q w v : V} {A : ℝ}
    (h : Block (g q)) (hw : w ∈ unit) (hv : v ∈ unit) :
    test g q w v ≤ A ↔ Real.sqrt (-g q 0 0) * |fderiv ℝ (fun y => quad (g y) v) q w| ≤
      A * Real.sqrt (sizeSq (g q) w) * sizeSq (g q) v := by
  unfold test directional
  rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (h.definite (unit_ne hw))) (h.definite (unit_ne hv))),
    mul_assoc A]

theorem quad_zero (m : Mat) : quad m 0 = 0 := by simp [quad,dotProduct]

theorem size_zero (m : Mat) : sizeSq m 0 = 0 := by simp [sizeSq,quad_zero]

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

include H

theorem Slice.test_all {q : V} (hq : q 0 < 0) {A : ℝ}
    (h : ∀ w ∈ unit, ∀ v ∈ unit, test (form P c.symm) q w v ≤ A) :
    variationLe (form P c.symm) q A := by
  intro w v
  by_cases hw : w = 0
  · simp [hw,size_zero]
  by_cases hv : v = 0
  · simp [hv,quad_zero,size_zero]
  obtain ⟨w,uw,r,hr,rfl⟩ := unit_factor hw
  obtain ⟨v,uv,s,hs,rfl⟩ := unit_factor hv
  have hh := (test_iff (H.block hq) uw uv).mp (h w uw v uv)
  have hd : DifferentiableAt ℝ (fun y => quad (form P c.symm y) v) q :=
    (H.quad_smooth contDiffAt_id hq contDiffAt_const).differentiableAt (by simp)
  simp only [size_scale,quad_scale,fderiv_const_mul hd,map_smul,smul_apply,
    smul_eq_mul,abs_mul,abs_of_pos hr,abs_of_nonneg (sq_nonneg s),Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr.le]
  convert mul_le_mul_of_nonneg_left hh (show 0 ≤ r * s^2 by positivity) using 1 <;> ring

end Geometry

end TruthMines.Results.VacuumPastContinuation
