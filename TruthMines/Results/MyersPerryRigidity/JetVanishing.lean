module
public import TruthMines.Results.MyersPerryRigidity.TransportedTensor
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Global vanishing of each leading deformation coefficient by complete damped transport. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
open LC Surface
namespace Tube.Affine
variable {g : MetricField} {G : Set E} {H : Sym2Field5} {N Z : VecField5}
  {T : Affine (g ∘ coords) G N} {x : Vec5}

theorem Adapted.preserves (d : T.Adapted Z) : Cylinder.tangential (g ∘ coords) (Cylinder.extend Z) := by
  intro p hp u v hu hv
  have hc := regular Ref.open_ref (Cylinder.sphere_mem hp) d.seed.field.smooth_extension
  rw [← lie_apply,tangent_congr _ hp hc (d.seed.at_face hp) d.seed.field.agrees hu hv]
  exact d.initial hp u v

namespace Factor
variable {k : ℕ} (a : T.Factor Z (k+1) H) (d : T.Adapted Z) (h : StationaryVacuum g G)
include a d h

theorem diagonal (hx : x ∈ horizon) {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    bilinForm5 (H x) u u = 0 := by
  let V := Cylinder.action Z
  let w := fun t => fderiv ℝ (V t) x u
  let f := fun t => bilinForm5 (H (V t x)) (w t) (w t)
  have hv : ∀ y ∈ T.region, ∀ i j, ricci5 (g ∘ coords) y i j = 0 :=
    fun _ hy => h.toIK.ricci_zero _ (T.inside hy).1
  have D := d.seed.field
  have hr := Cylinder.sphere_mem hx
  have hm (t : ℝ) : V t x ∈ horizon := D.horizon_mem t hx
  have ht (t : ℝ) : fderiv ℝ radius (V t x) (w t) = 0 := (D.radius_action t hr u).trans hu
  have hd (t : ℝ) : HasDerivAt f (-((k:ℝ)+1) * f t) t := by
    have he := tensor_rate D.complete T.open_region a.smooth hr t (T.contains (hm t)) u u
    refine he.congr_deriv ?_
    have hc := regular Ref.open_ref (Cylinder.sphere_mem (hm t)) D.smooth_extension
    rw [tangent_congr H (hm t) hc (d.seed.at_face (hm t)) D.agrees (ht t) (ht t)]
    exact a.recursion d hv (hm t) (ht t) (ht t)
  obtain ⟨C,hC⟩ := a.bound d h
  have hb (t : ℝ) : |f t| ≤ C * bilinForm5 ((g ∘ coords) x) u u := by
    have he := hC _ (hm t) _ (ht t)
    rw [D.pair h d.preserves t hx hu hu] at he
    exact he
  have hs := damped (by positivity) hd hb
  have hi : fderiv ℝ (Cylinder.action Z 0) x = ContinuousLinearMap.id ℝ Vec5 :=
    (D.complete.variational hr 0).1
  simpa only [f,w,V,D.complete.initial x hr,hi,ContinuousLinearMap.id_apply] using hs

theorem tangent_pair (hx : x ∈ horizon) {u v : Vec5} (hu : fderiv ℝ radius x u = 0)
    (hw : fderiv ℝ radius x v = 0) : bilinForm5 (H x) u v = 0 := by
  have he := a.diagonal d h hx (u := u+v) (by rw [map_add,hu,hw,zero_add])
  rw [bilinForm5_add_left,bilinForm5_add_right,bilinForm5_add_right,a.diagonal d h hx hu,
    a.diagonal d h hx hw,bilinForm5_symm (a.symmetric d.seed.patch (T.contains hx)) v u] at he
  linarith only [he]

theorem face (hx : x ∈ horizon) (u v : Vec5) : bilinForm5 (H x) u v = 0 := by
  have hy := T.contains hx
  obtain ⟨b,X,hX,hu⟩ := T.split hy u
  obtain ⟨c,Y,hY,hw⟩ := T.split hy v
  rw [hu,bilinForm5_add_left,bilinForm5_smul_left,a.cross d hy,mul_zero,zero_add,hw,
    bilinForm5_add_right,bilinForm5_smul_right,bilinForm5_symm (a.symmetric d.seed.patch hy)
      (X x) (T.L x),a.cross d hy,a.tangent_pair d h hx (hX.tangent _ hx) (hY.tangent _ hx),
    mul_zero,zero_add]

end Factor

theorem Adapted.arbitrary_order (d : T.Adapted Z) (h : StationaryVacuum g G) (k : ℕ) :
    ∃ H, T.Factor Z (k+1) H := by
  induction k with
  | zero => exact d.order_zero.increase d.seed.patch (fun _ hp => d.initial hp)
  | succ k ih =>
    obtain ⟨H,a⟩ := ih
    exact a.increase d.seed.patch (fun _ hx => a.face d h hx)

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
