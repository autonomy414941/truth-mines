module
public import TruthMines.Results.MyersPerryRigidity.FirstVariation
public import TruthMines.Results.MyersPerryRigidity.FramePropagation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differentiating a smoothly parameterized family of maps also differentiates its first jet. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

variable {H : Frame × Vec5 → Vec5} {a v : Frame} {x : Vec5}

def velocity (H : Frame × Vec5 → Vec5) (a v : Frame) (x : Vec5) :=
  fderiv ℝ H (a,x) (v,0)

def differential (H : Frame × Vec5 → Vec5) (p : Frame × Vec5) :=
  (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ Frame Vec5)

def mark (H : Frame × Vec5 → Vec5) (x : Vec5) (a : Frame) : Frame :=
  (H (a,x),differential H (a,x))

theorem mark_eq (h : DifferentiableAt ℝ H (a,x)) :
    mark H x a = jet (fun z => H (a,z)) x := by
  have hi : HasFDerivAt (fun y : Vec5 => (a,y)) (ContinuousLinearMap.inr ℝ Frame Vec5) x :=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id _)
  exact Prod.ext rfl (h.hasFDerivAt.comp x hi).fderiv.symm

theorem smooth_velocity (h : ContDiffAt ℝ ∞ H (a,x)) (v : Frame) :
    ContDiffAt ℝ ∞ (velocity H a v) x :=
  ((h.fderiv_right (m := ∞) (by simp)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

theorem mark_smooth (h : ContDiffAt ℝ ∞ H (a,x)) :
    ContDiffAt ℝ ∞ (mark H x) a := by
  have hi : ContDiffAt ℝ ∞ (fun w => (w,x)) a := contDiffAt_id.prodMk contDiffAt_const
  exact (h.comp (f := fun w => (w,x)) a hi).prodMk
    (((h.fderiv_right (m := ∞) (by simp)).comp (f := fun w => (w,x)) a hi).clm_comp contDiffAt_const)

theorem mark_rate (h : ContDiffAt ℝ ∞ H (a,x)) (v : Frame) :
    fderiv ℝ (mark H x) a v = jet (velocity H a v) x := by
  have h₁ := (h.differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  let i := ContinuousLinearMap.inl ℝ Frame Vec5
  let j := ContinuousLinearMap.inr ℝ Frame Vec5
  have hi : HasFDerivAt (fun w : Frame => (w,x)) i a :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const x a)
  have hj : HasFDerivAt (fun y : Vec5 => (a,y)) j x :=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id _)
  have ha := ((h₂.comp x hj).clm_apply (hasFDerivAt_const (v,(0:Vec5)) x)).fderiv
  have hb := ((h₁.comp a hi).prodMk ((h₂.comp a hi).clm_comp (hasFDerivAt_const j a))).fderiv
  unfold mark jet velocity differential
  simp only [Function.comp_def] at ha hb
  rw [hb,ha]
  refine Prod.ext rfl (ContinuousLinearMap.ext fun u => ?_)
  simp
  exact h.isSymmSndFDerivAt (by simp) (v,0) (0,u)

theorem variation_on {U : Set Vec5} {V : Set Frame} {F : ℕ → VecField5}
    {b : ℕ → Frame} {e : Scale} (hu : IsOpen U) (hv : IsOpen V) (ha : a ∈ V)
    (h : ContDiffOn ℝ ∞ H (V ×ˢ U)) (he : EqOn (fun z => H (a,z)) id U)
    (hd : ∀ᶠ n in atTop, EqOn (fun z => H (b n,z)) (F n) U) (hb : Rise e b a v) :
    ContDiffOn ℝ ∞ (velocity H a v) U ∧
    ∀ x ∈ U, Rise e (fun n => jet (F n) x) (base x) (jet (velocity H a v) x) := by
  have hc {y z} (hy : y ∈ V) (hz : z ∈ U) : ContDiffAt ℝ ∞ H (y,z) :=
    h.contDiffAt ((hv.prod hu).mem_nhds ⟨hy,hz⟩)
  refine ⟨fun x hx => (smooth_velocity (hc ha hx) v).contDiffWithinAt,fun x hx => ?_⟩
  have hm := hb.comp ((mark_smooth (hc ha hx)).differentiableAt (by simp)).hasFDerivAt
  have hj : mark H x a = base x := by
    rw [mark_eq ((hc ha hx).differentiableAt (by simp)),jet,
      (he.eventuallyEq_of_mem (hu.mem_nhds hx)).fderiv_eq,fderiv_id]
    exact Prod.ext (he hx) rfl
  rw [mark_rate (hc ha hx),hj] at hm
  apply hm.congr
  filter_upwards [hd,hb.limit (hv.mem_nhds ha)] with n hn hvn
  rw [mark_eq ((hc hvn hx).differentiableAt (by simp)),jet,jet,
    (hn.eventuallyEq_of_mem (hu.mem_nhds hx)).fderiv_eq]
  exact Prod.ext (hn hx) rfl

end Returns

end TruthMines.Results.MyersPerryRigidity
