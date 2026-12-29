module
public import TruthMines.Results.MyersPerryRigidity.AdaptedFrame
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Propagation of the mixed deformation components using the horizon constraint. -/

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
namespace Adapted
variable {m : Sym2Field5} {G : Set E} {N Z X : VecField5} {x : Vec5}
  {T : Affine m G N} (d : T.Adapted Z)
include d

theorem inverse_order (hx : x ∈ T.region) : bracket Z T.L x = 0 := by
  have he := d.carried.commutes _ hx
  rw [bracket,sub_eq_zero] at he
  exact sub_eq_zero.mpr he.symm

theorem cross_on_face (hX : T.Transported X) (hx : x ∈ horizon) :
    fderiv ℝ (LC.inner m T.L X) x (Z x) = LC.inner m T.L (bracket Z X) x := by
  have h := d.seed
  have hy := T.contains hx
  have he : EqOn (LC.inner m T.L X) (fun y => omega m Z y (X y)) horizon := by
    intro y hp
    rw [LC.inner,T.initial hp,d.conormal _ hp _ (hX.tangent _ hp)]
  have h₁ := regular T.open_region hy (smooth_inner h.patch.hg T.smooth hX.smooth)
  have h₂ := regular T.open_region hy hX.smooth
  have hb := (T.bracket_closed d.carried hX).tangent x hx
  rw [congr_tangent hx h₁ ((h.form_diff hx).clm_apply h₂) he (h.tangent _ hx),
    apply_deriv (h.form_diff hx) h₂,LC.inner,T.initial hx,d.conormal _ hx _ hb,
    bracket,map_sub]
  linarith only [h.invariant hx (d.vacuum _ hx) (hX.tangent _ hx)]

theorem cross (hX : T.Transported X) (hx : x ∈ T.region) :
    LC.inner (lie m Z) T.L X x = 0 := by
  have M := d.seed.patch
  have hY := T.bracket_closed d.carried hX
  have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (LC.inner m T.L X) y (Z y)) T.region :=
    ((smooth_inner M.hg T.smooth hX.smooth).fderiv_of_isOpen T.open_region (by simp)).clm_apply
      d.carried.smooth
  have h₀ : LC.inner m (bracket Z T.L) X x = 0 := by
    rw [LC.inner,d.inverse_order hx,zero_left]
  rw [lie_formula T.open_region hx M.hg d.carried.smooth T.smooth hX.smooth,
    T.constant hd (fun _ hy => T.cross_constant M d.null hX d.carried hy) hx,
    d.cross_on_face hX (T.base hx),h₀,
    sub_zero,T.constant (smooth_inner M.hg T.smooth hY.smooth)
      (fun _ hy => T.geodesic_pair M d.null hY hy) hx,sub_self]

theorem cross_self (hx : x ∈ T.region) :
    LC.inner (lie m Z) T.L T.L x = 0 := by
  have he := zero_rate (F := LC.inner m T.L T.L) T.open_region hx
    (fun _ hy => T.nullity d.seed.patch d.null hy)
  rw [lie_formula T.open_region hx d.seed.patch.hg d.carried.smooth T.smooth T.smooth,
    he,_root_.zero_apply,LC.inner,LC.inner,d.inverse_order hx,zero_left,zero_right,sub_zero,sub_zero]

theorem all_cross (hx : x ∈ T.region) (v : Vec5) :
    bilinForm5 (lie m Z x) (T.L x) v = 0 := by
  obtain ⟨a,Y,hY,he⟩ := T.split hx v
  have h₁ : bilinForm5 (lie m Z x) (T.L x) (T.L x) = 0 := d.cross_self hx
  have h₂ : bilinForm5 (lie m Z x) (T.L x) (Y x) = 0 := d.cross hY hx
  rw [he,bilinForm5_add_right,bilinForm5_smul_right,h₁,h₂,mul_zero,add_zero]

theorem transverse (hx : x ∈ T.region) (j : I) :
    ∑ i, T.L x i * lieDerivMetric5 Z m x i j = 0 := by
  have he := d.all_cross hx (basisVec5 j)
  rw [at_right] at he
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans he

theorem reverse_cross (hx : x ∈ T.region) (u : Vec5) :
    bilinForm5 (lie m Z x) u (T.L x) = 0 := by
  have hd := regular T.open_region hx d.carried.smooth
  have he := d.all_cross hx u
  rw [lie_metric d.seed.patch hx hd] at he
  rw [lie_metric d.seed.patch hx hd,add_comm,he]

theorem initial (hx : x ∈ horizon) (u v : Vec5) : bilinForm5 (lie m Z x) u v = 0 := by
  have hy := T.contains hx
  obtain ⟨a,A,hA,ha⟩ := T.split hy u
  obtain ⟨b,B,hB,hb⟩ := T.split hy v
  rw [ha,bilinForm5_add_left,bilinForm5_smul_left,d.all_cross hy,mul_zero,zero_add,
    hb,bilinForm5_add_right,bilinForm5_smul_right,d.reverse_cross hy,mul_zero,zero_add,
    lie_metric d.seed.patch hy (d.seed.at_face hx),
    d.seed.geodesic _ hx _ _ (hA.tangent _ hx) (hB.tangent _ hx),
    d.seed.geodesic _ hx _ _ (hB.tangent _ hx) (hA.tangent _ hx),add_zero]

end Adapted

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
