module
public import TruthMines.Results.MyersPerryRigidity.RadialLabels
public import TruthMines.Results.MyersPerryRigidity.LevelCompleteness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differential of the projection to the unit sphere at time zero. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
namespace Cylinder

variable {x : Vec5}

theorem stable (t : ℝ) : MapsTo (translate t) Ref.domain Ref.domain := by
  intro y hy
  change 0 < radius (translate t y)
  rwa [radius_translate]

theorem on_sphere (hx : x ∈ Ref.domain) : ray x ∈ Section.level 1 :=
  ⟨ray_time x,ray_radius hx⟩

theorem sphere_mem {x : Vec5} (hx : x ∈ horizon) : x ∈ Ref.domain :=
  zero_lt_one.trans_le (show radius x = 1 from hx).ge

theorem ray_fixed (hx : x ∈ Section.level 1) : ray x = x := by
  simp [ray,hx.2,zeroTime,hx.1,translate]

theorem ray_diff (hx : x ∈ Ref.domain) : DifferentiableAt ℝ ray x :=
  (smooth_ray.contDiffAt (Ref.open_ref.mem_nhds hx)).differentiableAt (by simp)

theorem dr_time (hx : x ∈ Ref.domain) (t : ℝ) :
    fderiv ℝ radius (translate t x) = fderiv ℝ radius x := by
  have he : radius ∘ translate t = radius := funext (radius_translate t)
  have ht : HasFDerivAt (translate t) (ContinuousLinearMap.id ℝ Vec5) x :=
    (hasFDerivAt_id x).add_const _
  have hd := (radius_diff (stable t hx)).hasFDerivAt.comp x ht
  rw [ContinuousLinearMap.comp_id,he] at hd
  exact hd.fderiv.symm

theorem dr_ray (hx : x ∈ Ref.domain) (v : Vec5) :
    fderiv ℝ radius (ray x) v = fderiv ℝ radius x v := by
  have he : ray x = translate ((radius x)⁻¹ * -(x 0)) (project x) :=
    by simp only [ray,zeroTime,translate,project,smul_add,smul_smul]
  rw [he,dr_time (sphere_mem (project_mem hx)),evaluate,evaluate]
  exact Finset.sum_congr rfl fun i _ => congrArg (v i * ·) (congrFun (projected_cov hx) i)

theorem ray_split (hx : x ∈ Ref.domain) (v : Vec5) :
    radius x • fderiv ℝ ray x v + fderiv ℝ radius x v • ray x +
      v 0 • basisVec5 0 = v := by
  have he : (fun y => radius y • ray y + (proj5CLM 0 y) • basisVec5 0) =ᶠ[𝓝 x] id := by
    filter_upwards [Ref.open_ref.mem_nhds hx] with y hy
    exact (split_point y hy).symm
  have h₁ := (radius_diff hx).hasFDerivAt.smul (ray_diff hx).hasFDerivAt
  have h₂ := (proj5CLM 0).hasFDerivAt (x := x) |>.smul_const (basisVec5 0)
  have hd := (h₁.add h₂).unique ((hasFDerivAt_id x).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun hd v

theorem time_slot (hx : x ∈ Ref.domain) (v : Vec5) :
    fderiv ℝ ray x v 0 = 0 := by
  have hh := (proj5CLM 0).hasFDerivAt.comp x (ray_diff hx).hasFDerivAt
  have he : proj5CLM 0 ∘ ray = fun _ => (0:ℝ) := funext ray_time
  rw [he] at hh
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_const _ _)) v

theorem tangent (hx : x ∈ Ref.domain) (v : Vec5) :
    fderiv ℝ radius (ray x) (fderiv ℝ ray x v) = 0 := by
  have hd := (radius_diff (sphere_mem (ray_radius hx))).hasFDerivAt.comp x (ray_diff hx).hasFDerivAt
  have he : radius ∘ ray =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [Ref.open_ref.mem_nhds hx] with y hy
    exact ray_radius hy
  exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)) v

end Cylinder

end TruthMines.Results.MyersPerryRigidity
