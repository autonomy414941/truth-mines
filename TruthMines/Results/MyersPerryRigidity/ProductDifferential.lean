module
public import TruthMines.Results.MyersPerryRigidity.HorizonGerm
public import TruthMines.Results.MyersPerryRigidity.PeriodPropagation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The signed product separates first derivatives on the ambient tube. -/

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
namespace SignedTube

variable (T : SignedTube) {x v : Vec5}

theorem diff_param (hx : x ∈ T.region) : DifferentiableAt ℝ T.param x :=
  (T.param_smooth.contDiffAt (T.open_region.mem_nhds hx)).differentiableAt (by simp)

theorem diff_foot (hx : x ∈ T.region) : DifferentiableAt ℝ T.foot x :=
  (T.foot_smooth.contDiffAt (T.open_region.mem_nhds hx)).differentiableAt (by simp)

theorem foot_tangent (hx : x ∈ T.region) (v : Vec5) :
    fderiv ℝ radius (T.foot x) (fderiv ℝ T.foot x v) = 0 := by
  have hr := radius_diff (x := T.foot x) (zero_lt_one.trans_eq (show radius (T.foot x) = 1
    from T.base hx).symm)
  have he : radius ∘ T.foot =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    filter_upwards [T.open_region.mem_nhds hx] with y hy
    exact T.base hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hr (T.diff_foot hx)] at hd
  simp only [fderiv_fun_const] at hd
  exact DFunLike.congr_fun hd v

theorem separated (hx : x ∈ T.region) (hs : fderiv ℝ T.param x v = 0)
    (hp : fderiv ℝ T.foot x v = 0) : v = 0 := by
  have hi := ((T.diff_param hx).hasFDerivAt).prodMk (T.diff_foot hx).hasFDerivAt
  have hc := (T.smooth_chart.differentiableOn (by simp) _ (T.inverse_mem hx)).hasFDerivWithinAt
  have hd := hc.comp_hasFDerivAt x hi (by
    filter_upwards [T.open_region.mem_nhds hx] with y hy
    exact T.inverse_mem hy)
  have he : T.chart ∘ (fun y => (T.param y,T.foot y)) =ᶠ[𝓝 x] id := by
    filter_upwards [T.open_region.mem_nhds hx] with y hy
    exact T.recover_point hy
  have he' := hd.fderiv.symm.trans (he.fderiv_eq.trans fderiv_id)
  have hh := DFunLike.congr_fun he' v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,hs,hp,
    show ((0:ℝ),(0:Vec5)) = 0 from rfl,map_zero,ContinuousLinearMap.id_apply] at hh
  exact hh.symm

theorem time_foot (hx : x ∈ T.region) (t : ℝ) :
    T.foot (translate t x) = translate t (T.foot x) := by
  rw [T.time hx t]
  exact congrArg Prod.snd (T.left (show (T.param x,translate t (T.foot x)) ∈
    Ioo (-T.width) T.width ×ˢ horizon from ⟨T.valid hx,translate_horizon _ (T.base hx)⟩))

end SignedTube

theorem NormalFlow.flow_foot {m : Sym2Field5} {V : VecField5} (D : NormalFlow m V)
    (t : ℝ) {x : Vec5} (hx : x ∈ D.region) :
    D.foot (D.flow t x) = D.flow t (D.foot x) := by
  have he := D.product t _ (D.valid hx) _ (D.base hx)
  rw [D.recover_point hx] at he
  rw [he]
  exact congrArg Prod.snd (D.left (show (D.param x,D.flow t (D.foot x)) ∈
    Ioo (-D.width) D.width ×ˢ horizon from ⟨D.valid hx,D.preserves_horizon t (D.base hx)⟩))

end TruthMines.Results.MyersPerryRigidity
