module
public import WCCResearch.TrialsByEnd
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coordinate reference balls for arbitrary marked vacuum data

The outward spatial normal is the normalized metric dual of the Euclidean
radial covector. It need not be parallel to the radial coordinate vector.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open Metric

def radialDual (a : Data) (x : Space) : Space :=
  (firstField a.datum x).inverse (innerSL ℝ x)

theorem radialDual_eq (a : Data) (x v : Space) :
    firstField a.datum x (radialDual a x) v = inner ℝ x v := by
  have hi : (firstField a.datum x).IsInvertible := a.datum.metric.form_isInvertible x
  unfold radialDual
  rw [hi.self_apply_inverse]
  rfl

theorem radialDual_ne (a : Data) {x : Space} (hx : x ≠ 0) :
    radialDual a x ≠ 0 := by
  intro h
  have he := radialDual_eq a x x
  rw [h,map_zero,zero_apply] at he
  exact (real_inner_self_pos.mpr hx).ne he

def radialSize (a : Data) (x : Space) : ℝ :=
  Real.sqrt (firstField a.datum x (radialDual a x) (radialDual a x))

theorem radialSize_pos (a : Data) {x : Space} (hx : x ≠ 0) : 0 < radialSize a x :=
  Real.sqrt_pos.mpr (a.datum.positive x _ (radialDual_ne a hx))

def radialNormal (a : Data) (x : Space) : Space := (radialSize a x)⁻¹ • radialDual a x

theorem radialNormal_unit (a : Data) {x : Space} (hx : x ≠ 0) :
    firstField a.datum x (radialNormal a x) (radialNormal a x) = 1 := by
  have h : firstField a.datum x (radialDual a x) (radialDual a x) = radialSize a x ^ 2 :=
    (Real.sq_sqrt (a.datum.positive x _ (radialDual_ne a hx)).le).symm
  have hn := (radialSize_pos a hx).ne'
  unfold radialNormal
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,h]
  field_simp

def definingBall (r : ℝ) (x : Space) : ℝ := ‖x‖^2-r^2

theorem definingBall_derivative (r : ℝ) (x v : Space) :
    fderiv ℝ (definingBall r) x v = 2 * inner ℝ x v := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.sub_const (r^2)).fderiv
  change fderiv ℝ (fun y : Space => ‖id y‖^2-r^2) x v = _
  rw [hd]
  simp [two_smul,two_mul]

theorem radialNormal_outward (a : Data) (r : ℝ) {x : Space} (hx : x ≠ 0) (v : Space) :
    fderiv ℝ (definingBall r) x v =
      (2 * radialSize a x) * firstField a.datum x (radialNormal a x) v := by
  have hn := (radialSize_pos a hx).ne'
  rw [definingBall_derivative, radialNormal, map_smul, smul_apply,
    smul_eq_mul,radialDual_eq]
  field_simp

def coordinateBall (a : Data) (r : ℝ) (hr : 0 < r) : Cut a where
  region := ball 0 r
  connected := (convex_ball (0:Space) r).isConnected ⟨0,mem_ball_self hr⟩
  compact := by rw [closure_ball _ hr.ne']; exact isCompact_closedBall _ _
  edge := by rw [frontier_ball _ hr.ne']; exact NormedSpace.sphere_nonempty.mpr hr.le
  defining := definingBall r
  smooth := (contDiff_id.norm_sq ℝ).sub contDiff_const
  inside := by
    ext x
    simp only [mem_ball,dist_zero_right,mem_ofPred_eq,definingBall,sub_neg,
      sq_lt_sq₀ (norm_nonneg x) hr.le]
  boundary := by
    rw [frontier_ball _ hr.ne']
    ext x
    simp only [mem_sphere,dist_zero_right,mem_ofPred_eq,definingBall,sub_eq_zero,
      sq_eq_sq₀ (norm_nonneg x) hr.le]
  normal := radialNormal a
  outward := by
    intro x hx
    rw [frontier_ball _ hr.ne',mem_sphere,dist_zero_right] at hx
    have h : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ hr.ne' : ‖x‖ ≠ 0)
    exact ⟨radialNormal_unit a h,2 * radialSize a x,
      mul_pos zero_lt_two (radialSize_pos a h),radialNormal_outward a r h⟩

theorem coordinateBall_nested (a : Data) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    closure (coordinateBall a r hr).region ⊆ (coordinateBall a s (hr.trans hrs)).region := by
  change closure (ball (0 : Space) r) ⊆ ball 0 s
  rw [closure_ball _ hr.ne']
  exact closedBall_subset_ball hrs

/-- This menu only restricts the outgoing reference. Enclosing cuts remain general. -/
def roundReferences : References := fun i a =>
  coordinateBall a (i+1) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

theorem round_obstruction (h : ¬ Claim.weakCosmicCensorship) :
    ∃ O : Set Data, IsOpen O ∧ O.Nonempty ∧
      OpenTests.obstructed (stableTrial roundReferences) O :=
  obstruction_of_failure _ h

theorem claim_of_round_byEnd (S : Set Data)
    (h : Dense (OpenTests.covered (byEnd roundReferences S))) :
    Claim.weakCosmicCensorship :=
  claim_of_byEnd _ _ h


end Weighted
end TruthMines.Results.WeakCosmicCensorship
