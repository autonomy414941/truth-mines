module
public import TruthMines.Results.MyersPerryRigidity.TransverseGauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first mixed normal jet without a commuting horizontal frame. -/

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

theorem one (hx : x ∈ T.region) : LC.inner m Z T.L x = 1 := by
  rw [LC.inner,bilinForm5_symm (d.seed.patch.hs _ hx)]
  exact (T.gauss d.seed.patch d.null d.carried hx).trans
    ((d.conormal _ (T.base hx) _ (d.carried.tangent _ (T.base hx))).trans
      (d.seed.unit_form (T.base hx)))

theorem mixed_rate (hX : T.Transported X) (hx : x ∈ horizon) :
    fderiv ℝ (LC.inner m Z X) x (T.L x) = -2 * LC.inner m T.L X x := by
  have hy := T.contains hx
  have M := d.seed.patch
  have hp := d.carried.smooth
  have h₁ := d.all_cross hy (X x)
  rw [lie_metric M hy (d.seed.at_face hx)] at h₁
  have he : LC.inner m Z T.L =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [T.open_region.mem_nhds hy] with y h
    exact d.one h
  have h₂ := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (X x)
  rw [metric_deriv M hy hp T.smooth,fderiv_const_apply,_root_.zero_apply] at h₂
  have h₃ := hX.commutes _ hy
  rw [torsion M hy,sub_eq_zero] at h₃
  have ht : bilinForm5 (m x) (nabla m Z x (X x)) (T.L x) = LC.inner m T.L X x := by
    have hc : bilinForm5 (m x) (Z x) (T.L x) = 1 := d.one hy
    rw [d.seed.recurrent hx (hX.tangent _ hx),bilinForm5_smul_left,hc,mul_one,
      LC.inner,T.initial hx,d.conormal _ hx _ (hX.tangent _ hx)]
  rw [metric_deriv M hy hp hX.smooth,h₃]
  linarith only [h₁,h₂,ht]

/-- Commutators are kept. In particular the last term of the Lie derivative
cancels the derivative of the rotation form on the bracket. -/
theorem first_mixed (hX : T.Transported X) (hx : x ∈ horizon) :
    fderiv ℝ (LC.inner (lie m Z) Z X) x (T.L x) = 0 := by
  have hy := T.contains hx
  have M := d.seed.patch
  have hZ := d.carried.smooth
  have hB := T.bracket_closed d.carried hX
  let f := LC.inner m Z X
  let a := LC.inner m Z (bracket Z X)
  have hf : ContDiffOn ℝ ∞ f T.region := smooth_inner M.hg hZ hX.smooth
  have ha : ContDiffOn ℝ ∞ a T.region := smooth_inner M.hg hZ hB.smooth
  have he : LC.inner (lie m Z) Z X =ᶠ[𝓝 x] fun y => fderiv ℝ f y (Z y) - a y := by
    filter_upwards [T.open_region.mem_nhds hy] with y h
    rw [lie_formula T.open_region h M.hg hZ hZ hX.smooth]
    have h₀ : LC.inner m (bracket Z Z) X y = 0 := by rw [LC.inner,LC.self,zero_left]
    rw [h₀,sub_zero]
  have hd := diff_map T.open_region hy hf
  have hu := regular T.open_region hy (smooth_inner M.hg T.smooth hX.smooth)
  have hh : EqOn (fun y => fderiv ℝ f y (T.L y)) (fun y => -2 * LC.inner m T.L X y) horizon :=
    fun _ hp => d.mixed_rate hX hp
  have hq := congr_tangent hx (hd.clm_apply (regular T.open_region hy T.smooth))
    ((differentiableAt_const (-2:ℝ)).fun_mul hu) hh (d.carried.tangent _ hx)
  have h₁ : fderiv ℝ a x (T.L x) = -2 * LC.inner m T.L (bracket Z X) x := d.mixed_rate hB hx
  have h₂ : fderiv ℝ (fun y => -2 * LC.inner m T.L X y) x (Z x) =
      -2 * LC.inner m T.L (bracket Z X) x := by
    rw [fderiv_fun_mul (differentiableAt_const (-2:ℝ)) hu]
    simp only [fderiv_const_apply,_root_.add_apply,_root_.smul_apply,_root_.zero_apply,
      smul_eq_mul,mul_zero,add_zero,d.cross_on_face hX hx]
  rw [he.fderiv_eq,fderiv_fun_sub (hd.clm_apply (d.seed.at_face hx)) (regular T.open_region hy ha),
    _root_.sub_apply,deriv_switch T.open_region hy hf T.smooth hZ,d.carried.commutes _ hy,
    map_zero,add_zero,hq,h₂,h₁,sub_self]

end Adapted

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
