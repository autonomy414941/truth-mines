module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildSphere
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Global smooth inverse of the exterior Schwarzschild tortoise coordinate

Write r=1+exp q; then r+log(r-1)=1+exp q+q.
The latter is an increasing diffeomorphism of the entire real line.
This avoids assigning a spurious chart at the horizon or introducing
an analytic existence assumption for the exterior strips.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology ContDiff

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

/-- Tortoise coordinate in a globally valid logarithmic parameter. -/
def tortoiseLog (q : ℝ) : ℝ := 1+Real.exp q+q

theorem tortoiseLog_strictMono : StrictMono tortoiseLog := by
  intro a b hab
  unfold tortoiseLog
  linarith [Real.exp_lt_exp.mpr hab]

theorem tortoiseLog_continuous : Continuous tortoiseLog := by
  unfold tortoiseLog
  fun_prop

theorem tortoiseLog_surjective : Function.Surjective tortoiseLog := by
  intro s
  apply mem_range_of_exists_le_of_exists_ge tortoiseLog_continuous
  · let q := min (s-2) 0
    refine ⟨q,?_⟩
    have h₀ : q≤0 := min_le_right _ _
    have hs : q≤s-2 := min_le_left _ _
    unfold tortoiseLog
    linarith [Real.exp_le_one_iff.mpr h₀]
  · refine ⟨s,?_⟩
    unfold tortoiseLog
    linarith [Real.exp_pos s]

/-- Genuine order isomorphism implementing the global inverse. -/
def tortoiseEquiv : ℝ ≃o ℝ :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono tortoiseLog tortoiseLog_strictMono)
    tortoiseLog_surjective

def logRadius (s : ℝ) : ℝ := tortoiseEquiv.symm s

theorem logRadius_eq (s : ℝ) : tortoiseLog (logRadius s)=s := tortoiseEquiv.apply_symm_apply s

theorem logRadius_continuous : Continuous logRadius := tortoiseEquiv.symm.continuous

theorem tortoiseLog_hasDeriv (q : ℝ) :
    HasDerivAt tortoiseLog (1+Real.exp q) q := by
  unfold tortoiseLog
  have h := ((Real.hasDerivAt_exp q).const_add 1).add (hasDerivAt_id q)
  convert h using 1
  · rfl
  · ring

theorem logRadius_hasDeriv (s : ℝ) :
    HasDerivAt logRadius ((1+Real.exp (logRadius s))⁻¹) s :=
  (tortoiseLog_hasDeriv (logRadius s)).of_local_left_inverse logRadius_continuous.continuousAt
    (by positivity) (Eventually.of_forall logRadius_eq)

theorem logRadius_smooth : ContDiff ℝ ∞ logRadius := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => simpa using logRadius_continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun s=>(logRadius_hasDeriv s).differentiableAt,by simp,?_⟩
    rw [show deriv logRadius=(fun s=>(1+Real.exp (logRadius s))⁻¹) from
      funext fun s => (logRadius_hasDeriv s).deriv]
    have hs : ContDiff ℝ n (fun s=>1+Real.exp (logRadius s)) :=
      contDiff_const.add (Real.contDiff_exp.comp ih)
    exact hs.inv fun s=>ne_of_gt (by positivity)

/-- Physical exterior radius as a globally smooth function of tortoise
coordinate s, with r>1 at every finite s. -/
def exteriorRadius (s : ℝ) : ℝ := 1+Real.exp (logRadius s)

theorem exteriorRadius_gt_one (s : ℝ) : 1 < exteriorRadius s := by
  unfold exteriorRadius
  linarith [Real.exp_pos (logRadius s)]

theorem exteriorRadius_tortoise (s : ℝ) :
    exteriorRadius s+Real.log (exteriorRadius s-1)=s := by
  have h : exteriorRadius s-1=Real.exp (logRadius s) := by unfold exteriorRadius; ring
  rw [h,Real.log_exp]
  exact logRadius_eq s

theorem exteriorRadius_inverse {r : ℝ} (hr : 1<r) :
    exteriorRadius (r+Real.log (r-1))=r := by
  let q := Real.log (r-1)
  have hq : tortoiseLog q=r+Real.log (r-1) := by
    unfold q tortoiseLog
    rw [Real.exp_log (by linarith)]
    ring
  have h : logRadius (r+Real.log (r-1))=q :=
    tortoiseLog_strictMono.injective ((logRadius_eq _).trans hq.symm)
  rw [exteriorRadius,h,show q=Real.log (r-1) from rfl,Real.exp_log (by linarith)]
  ring

theorem exteriorRadius_smooth : ContDiff ℝ ∞ exteriorRadius :=
  contDiff_const.add (Real.contDiff_exp.comp logRadius_smooth)

theorem exteriorRadius_hasDeriv (s : ℝ) :
    HasDerivAt exteriorRadius ((exteriorRadius s-1)/exteriorRadius s) s := by
  unfold exteriorRadius
  have h := ((Real.hasDerivAt_exp (logRadius s)).comp s (logRadius_hasDeriv s)).const_add 1
  convert h using 1
  · rfl
  · rw [div_eq_mul_inv]
    ring

theorem exteriorRadius_strictMono : StrictMono exteriorRadius := by
  intro a b hab
  unfold exteriorRadius
  have h := Real.exp_lt_exp.mpr (tortoiseEquiv.symm.strictMono hab)
  change 1+Real.exp (tortoiseEquiv.symm a)<1+Real.exp (tortoiseEquiv.symm b)
  linarith

/-- Very explicit exterior radial bounds on every strip; these are
uniform, not asymptotic statements about each individual chart. -/
theorem exteriorRadius_bounds {R u v : ℝ} (hR : 16≤R)
    (hu : u∈Icc (-Real.sqrt R) (Real.sqrt R)) (hv : v∈Icc R (2*R)) :
    2<exteriorRadius ((v-u)/2) ∧
      3*R/16≤exteriorRadius ((v-u)/2) ∧
      exteriorRadius ((v-u)/2)≤9*R/8 := by
  have hsqrt : Real.sqrt R≤R/4 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · linarith
    · nlinarith [mul_nonneg (show 0≤R by linarith) (show 0≤R-16 by linarith)]
  let s := (v-u)/2
  have hs₁ : 3*R/8≤s := by dsimp [s]; linarith [hu.2,hv.1]
  have hs₂ : s≤9*R/8 := by dsimp [s]; linarith [hu.1,hv.2]
  have hr : 2<exteriorRadius s := by
    have h := exteriorRadius_inverse (r:=2) (by norm_num)
    norm_num at h
    rw [← h]
    exact exteriorRadius_strictMono (by linarith)
  have hlog₀ : 0≤Real.log (exteriorRadius s-1) := Real.log_nonneg (by linarith)
  have hlog₁ := Real.log_le_sub_one_of_pos (show 0<exteriorRadius s-1 by linarith)
  have heq := exteriorRadius_tortoise s
  exact ⟨hr,by linarith,by linarith⟩

/-- Initial radius and strip scale. The anchor is exactly on the
global Cauchy level t=log(r)/2 with v=2R. -/
def anchorRadius (n : ℕ) : ℝ := 64+n
def stripR (n : ℕ) : ℝ := (anchorRadius n+Real.log (anchorRadius n)/2)/2

theorem anchorRadius_ge (n : ℕ) : 64≤anchorRadius n := by unfold anchorRadius; linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem stripR_bounds (n : ℕ) : 32≤stripR n ∧ stripR n≤3*anchorRadius n/4 := by
  have h := anchorRadius_ge n
  have hlog := Real.log_nonneg (show 1≤anchorRadius n by linarith)
  have hlog' := Real.log_le_sub_one_of_pos (show 0<anchorRadius n by linarith)
  unfold stripR
  constructor <;> linarith

theorem anchorRadius_tendsto : Tendsto anchorRadius atTop atTop := by
  apply tendsto_atTop_mono (fun n : ℕ=>?_) (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold anchorRadius
  linarith

theorem stripR_tendsto : Tendsto stripR atTop atTop := by
  apply tendsto_atTop_mono (fun n=>?_) (anchorRadius_tendsto.const_mul_atTop (by norm_num : 0<(1/2:ℝ)))
  have h := Real.log_nonneg (show 1≤anchorRadius n from le_trans (by norm_num) (anchorRadius_ge n))
  change (1/2)*anchorRadius n≤_
  unfold stripR
  linarith

theorem strip_cut_before_anchor (n : ℕ) (u : ℝ)
    (hu : u∈Icc (-Real.sqrt (stripR n)) (Real.sqrt (stripR n))) :
    exteriorRadius ((2*stripR n-u)/2)<anchorRadius n := by
  have hr := stripR_bounds n
  have h := exteriorRadius_bounds (R:=stripR n) (by linarith) hu
    (show 2*stripR n∈Icc (stripR n) (2*stripR n) from ⟨by linarith,le_rfl⟩)
  linarith [h.2.2,hr.2,anchorRadius_ge n]

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
