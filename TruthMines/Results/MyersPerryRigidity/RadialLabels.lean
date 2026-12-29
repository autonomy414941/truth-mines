module
public import TruthMines.Results.MyersPerryRigidity.RadialSection
public import TruthMines.Results.MyersPerryRigidity.StationaryFlow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Straight radial coordinates used only to label geodesics. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
open Radial
namespace Congruence

def ray (x : Vec5) := (radius x)⁻¹ • zeroTime x
def start (R : ℝ) (x : Vec5) := x - (radius x - R) • ray x

variable {R : ℝ} {x : Vec5}

theorem smooth_ray : ContDiffOn ℝ ∞ ray Ref.domain :=
  (smooth_radius.inv (fun _ hx => (show 0 < radius _ from hx).ne')).smul
    smooth_zero.contDiffOn

theorem smooth_start (R : ℝ) : ContDiffOn ℝ ∞ (start R) Ref.domain :=
  contDiffOn_id.sub ((smooth_radius.sub contDiffOn_const).smul smooth_ray)

theorem ray_time (x : Vec5) : ray x 0 = 0 := by
  simp [ray,time_zero]

theorem time_start (R : ℝ) (x : Vec5) : start R x 0 = x 0 := by
  simp [start,ray_time]

theorem ray_shift (x : Vec5) (t : ℝ) : ray (translate t x) = ray x := by
  rw [ray,radius_translate,zero_tr]
  rfl

theorem start_shift (R : ℝ) (x : Vec5) (t : ℝ) :
    start R (translate t x) = translate t (start R x) := by
  simp only [start,radius_translate,ray_shift]
  simp only [translate,sub_eq_add_neg,add_assoc,add_comm (t • basisVec5 0)]

theorem ray_radius (h : 0 < radius x) : radius (ray x) = 1 := by
  rw [ray,radius_mul (inv_pos.mpr h),zero_radius,inv_mul_cancel₀ h.ne']

theorem split_point (x : Vec5) (h : 0 < radius x) :
    x = translate (x 0) (radius x • ray x) := by
  rw [ray,smul_inv_smul₀ h.ne',undo]

theorem start_at (hx : radius x = R) : start R x = x := by simp [start,hx]

def line (x : Vec5) (s : ℝ) := x + s • ray x

theorem displacement (x : Vec5) {s : ℝ} (h : 0 < radius x) :
    line x s = translate (x 0) ((radius x + s) • ray x) := by
  rw [line,add_smul]
  conv_lhs => lhs; rw [split_point x h]
  simp only [translate,add_assoc]
  rw [add_comm (x 0 • basisVec5 0)]

theorem line_radius {s : ℝ} (h : 0 < radius x) (hs : 0 < radius x + s) :
    radius (line x s) = radius x + s := by
  rw [displacement x h,radius_translate,radius_mul hs,ray_radius h,mul_one]

theorem line_ray {s : ℝ} (h : 0 < radius x) (hs : 0 < radius x + s) :
    ray (line x s) = ray x := by
  rw [ray,line_radius h hs,displacement x h,zero_tr]
  have he : zeroTime ((radius x+s) • ray x) = (radius x+s) • ray x := by
    simp [zeroTime,translate,ray_time]
  rw [he,inv_smul_smul₀ hs.ne']

theorem line_start {s : ℝ} (h : 0 < radius x) (hs : 0 < radius x + s) :
    start (radius x) (line x s) = x := by
  rw [start,line_radius h hs,line_ray h hs,add_sub_cancel_left,line,add_sub_cancel_right]

theorem start_radius (h : 0 < radius x) (hR : 0 < R) :
    radius (start R x) = R := by
  have he : start R x = line x (-(radius x-R)) := by rw [start,line,neg_smul,sub_eq_add_neg]
  rw [he,line_radius h (by linarith)]
  ring

theorem ray_speed (h : 0 < radius x) : fderiv ℝ radius x (ray x) = 1 := by
  have hl : HasDerivAt (line x) (ray x) 0 := by
    have h' := ((hasDerivAt_id' (0:ℝ)).smul_const (ray x)).const_add x
    rw [one_smul] at h'
    exact h'
  have h₀ : line x 0 = x := by simp [line]
  have hd := (radius_diff (show 0 < radius (line x 0) by rwa [h₀])).hasFDerivAt.comp_hasDerivAt 0 hl
  have he : (fun s => radius x + s) =ᶠ[𝓝 (0:ℝ)] radius ∘ line x := by
    filter_upwards [lt_mem_nhds (neg_lt_zero.mpr h)] with s hs
    exact (line_radius h (by linarith : 0 < radius x+s)).symm
  rw [h₀] at hd
  exact (hd.congr_of_eventuallyEq he).unique ((hasDerivAt_id' (0:ℝ)).const_add _)

end Congruence

end TruthMines.Results.MyersPerryRigidity
