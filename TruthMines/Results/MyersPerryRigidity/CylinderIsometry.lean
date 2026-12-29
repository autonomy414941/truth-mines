module
public import TruthMines.Results.MyersPerryRigidity.CylinderMetric
public import TruthMines.Results.MyersPerryRigidity.IsometryEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tangential isometries of the horizon give Riemannian isometries on an open product. -/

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

variable {g : MetricField} {G : Set E} {V : VecField5} {x : Vec5}

def tangential (m : Sym2Field5) (Z : VecField5) :=
  ∀ x ∈ horizon, ∀ u v : Vec5, fderiv ℝ radius x u = 0 → fderiv ℝ radius x v = 0 →
    (∑ i, ∑ j, u i * v j * lieDerivMetric5 Z m x i j) = 0

namespace Field
variable (d : Field V)
include d

theorem slice (s : ℝ) : ContDiffOn ℝ ∞ (action V s) Ref.domain :=
  d.complete.joint.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨mem_univ s,hx⟩)

theorem diff_action (s : ℝ) (hx : x ∈ Ref.domain) :
    DifferentiableAt ℝ (action V s) x :=
  ((d.slice s).contDiffAt (Ref.open_ref.mem_nhds hx)).differentiableAt (by simp)

theorem radius_action (s : ℝ) (hx : x ∈ Ref.domain) (v : Vec5) :
    fderiv ℝ radius (action V s x) (fderiv ℝ (action V s) x v) = fderiv ℝ radius x v := by
  have he : EqOn (radius ∘ action V s) radius Ref.domain := fun _ hy => d.radial hy s
  have hd := (he.eventuallyEq_of_mem (Ref.open_ref.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (radius_diff (d.complete.maps s hx)) (d.diff_action s hx)] at hd
  exact DFunLike.congr_fun hd v

theorem pair (h : StationaryVacuum g G) (hk : tangential (g ∘ coords) (extend V))
    (s : ℝ) (hx : x ∈ horizon) {u v : Vec5}
    (hu : fderiv ℝ radius x u = 0) (hv : fderiv ℝ radius x v = 0) :
    bilinForm5 ((g ∘ coords) (action V s x)) (fderiv ℝ (action V s) x u)
      (fderiv ℝ (action V s) x v) = bilinForm5 ((g ∘ coords) x) u v := by
  have hm := sphere_mem hx
  apply d.complete.isometry_pair (region_patch h) hm
    (fun t => covers h (d.horizon_mem t hx)) s u v
  exact fun t => hk _ (d.horizon_mem t hx) _ _
    ((d.radius_action t hm u).trans hu) ((d.radius_action t hm v).trans hv)

theorem preserves (h : StationaryVacuum g G) (ht : ∀ p ∈ horizon, V p 0 = 0)
    (hk : tangential (g ∘ coords) (extend V)) (t : ℝ) :
    Rigid.Preserves (metric (g ∘ coords)) Ref.domain (action V t) := by
  refine ⟨d.slice t,d.complete.maps t,fun y hy u v => ?_⟩
  have ha := d.complete.maps t hy
  have he : (proj5CLM 0) ∘ action V t =ᶠ[𝓝 y] proj5CLM 0 := by
    filter_upwards [Ref.open_ref.mem_nhds hy] with z hz
    exact d.space_time ht hz t
  have hr : ray ∘ action V t =ᶠ[𝓝 y] action V t ∘ ray := by
    filter_upwards [Ref.open_ref.mem_nhds hy] with z hz
    exact (d.ray_commute ht hz t).symm
  have he' := he.fderiv_eq (𝕜 := ℝ)
  have hr' := hr.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (proj5CLM 0).differentiableAt (d.diff_action t hy),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv] at he'
  rw [fderiv_comp _ (ray_diff ha) (d.diff_action t hy),
    fderiv_comp _ (d.diff_action t (sphere_mem (ray_radius hy))) (ray_diff hy)] at hr'
  have hd₁ (w) : fderiv ℝ (action V t) y w 0 = w 0 := DFunLike.congr_fun he' w
  have hd₂ (w) : fderiv ℝ ray (action V t y) (fderiv ℝ (action V t) y w) =
      fderiv ℝ (action V t) (ray y) (fderiv ℝ ray y w) :=
    DFunLike.congr_fun hr' w
  rw [pair_metric,pair_metric,pairing,pairing,d.radius_action t hy,d.radius_action t hy,
    hd₁,hd₁,hd₂,hd₂,← d.ray_commute ht hy,
    d.pair h hk t (ray_radius hy) (Cylinder.tangent hy u) (Cylinder.tangent hy v)]

end Field

end Cylinder

end TruthMines.Results.MyersPerryRigidity
