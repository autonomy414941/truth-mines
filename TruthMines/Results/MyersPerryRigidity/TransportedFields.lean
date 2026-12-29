module
public import TruthMines.Results.MyersPerryRigidity.NormalAction
public import TruthMines.Results.MyersPerryRigidity.BracketCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth fields transported by the null congruence, with arbitrary tangential values on the face. -/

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
open LC
namespace Tube.Affine
variable {m : Sym2Field5} {G : Set E} {N V X Y : VecField5} {x : Vec5} (T : Affine m G N)

structure Transported (X : VecField5) : Prop where
  smooth : ContDiffOn ℝ ∞ X T.region
  tangent : ∀ p ∈ horizon, fderiv ℝ radius p (X p) = 0
  commutes : ∀ y ∈ T.region, bracket T.L X y = 0

theorem radial : T.region ⊆ Ref.domain := T.inside.trans inter_subset_right

theorem moves (d : Cylinder.Field V) (t : ℝ) (hx : x ∈ T.region) :
    fderiv ℝ (T.action V t) x (T.L x) = T.L (T.action V t x) := by
  have hv := T.valid hx
  have hp := T.base hx
  have hd : ContDiffOn ℝ ∞ (T.action V t) T.region :=
    (T.solves d).joint.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨mem_univ t,hy⟩)
  have ha := regular T.open_region (T.coordinates ⟨hv,hp⟩) hd
  have hf := ha.hasFDerivAt.comp_hasDerivAt (T.param x) (T.travels _ hp _ hv)
  have he : T.action V t ∘ (fun s => T.chart (s,T.foot x)) =ᶠ[𝓝 (T.param x)]
      fun s => T.chart (s,Cylinder.action V t (T.foot x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
    exact T.action_chart hp hs t
  have hh := hf.unique ((T.travels _ (d.horizon_mem t hp) _ hv).congr_of_eventuallyEq he)
  rw [T.recover_point hx,T.right hx] at hh
  exact hh

theorem transported (d : Cylinder.Field V) : T.Transported (T.extend V) := by
  refine ⟨T.extend_smooth d,fun y hy => ?_,fun y hy => ?_⟩
  · rw [T.agrees d hy]
    exact d.tangent _ hy
  have f := T.solves d
  obtain ⟨hi,hr⟩ := f.variational hy 0
  have h₁ := hr.clm_apply (hasDerivAt_const 0 (T.L y))
  have h₂ := (regular T.open_region (f.maps 0 hy) T.smooth).hasFDerivAt.comp_hasDerivAt 0
    (f.ode _ hy 0)
  have he := h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall fun t => T.moves d t hy))
  simp only [f.initial _ hy,hi,map_zero,add_zero,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] at he
  exact sub_eq_zero.mpr he

theorem bracket_closed (hX : T.Transported X) (hY : T.Transported Y) :
    T.Transported (bracket X Y) :=
  ⟨smooth_bracket T.open_region hX.smooth hY.smooth,
   fun _ hx => tangent_bracket T.open_region T.radial T.contains hX.smooth hY.smooth
     hX.tangent hY.tangent hx,
   fun _ hx => commute_bracket T.open_region hx T.smooth hX.smooth hY.smooth
     hX.commutes hY.commutes⟩

def screen (u : Vec5) (y : Vec5) := u - fderiv ℝ radius y u • ray y

theorem projected (u : Vec5) : Cylinder.Field (screen u) := by
  have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ radius y u) Ref.domain :=
    (smooth_radius.fderiv_of_isOpen Ref.open_ref (by simp)).clm_apply contDiffOn_const
  refine ⟨(contDiffOn_const.sub (hd.smul smooth_ray)).mono (fun _ hy => Cylinder.sphere_mem hy),
    fun y hy t => ?_,fun y hy => ?_⟩
  · simp only [screen,ray_shift,Cylinder.dr_time (Cylinder.sphere_mem hy)]
  · rw [screen,map_sub,map_smul,ray_speed (Cylinder.sphere_mem hy),smul_eq_mul,mul_one,sub_self]

theorem extend_tangent (hx : x ∈ horizon) {v : Vec5} (hv : fderiv ℝ radius x v = 0) :
    T.extend (screen v) x = v := by
  rw [T.agrees (projected v) hx,screen,hv,zero_smul,sub_zero]

theorem split (hx : x ∈ T.region) (u : Vec5) :
    ∃ a : ℝ, ∃ X : VecField5, T.Transported X ∧ u = a • T.L x + X x := by
  let p := T.foot x
  let s := T.param x
  let v := fderiv ℝ T.foot x u
  let a := fderiv ℝ T.param x u
  let D := fderiv ℝ T.chart (s,p)
  have hd := T.chart_deriv hx
  have ht : D (1,0) = T.L x := by
    have hh : HasDerivAt (fun t => (t,p)) (1,0) s :=
      HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const _ p)
    have ha : DifferentiableAt ℝ T.chart (s,p) := hd
    have hb := ha.hasFDerivAt.comp_hasDerivAt s hh
    have he := hb.unique (T.travels _ (T.base hx) _ (T.valid hx))
    rw [T.recover_point hx] at he
    exact he
  have hi := (T.diff_param hx).hasFDerivAt.prodMk (T.diff_foot hx).hasFDerivAt
  have hc := hd.hasFDerivAt.comp (f := fun y => (T.param y,T.foot y)) x hi
  have he : T.chart ∘ (fun y => (T.param y,T.foot y)) =ᶠ[𝓝 x] id := by
    filter_upwards [T.open_region.mem_nhds hx] with y hy
    exact T.recover_point hy
  have h₁ : D (a,v) = u :=
    DFunLike.congr_fun (hc.unique ((hasFDerivAt_id x).congr_of_eventuallyEq he)) u
  have h₂ : screen v p = v := by
    change v - fderiv ℝ radius (T.foot x) (fderiv ℝ T.foot x u) • ray p = v
    rw [T.foot_tangent hx,zero_smul,sub_zero]
  refine ⟨a,T.extend (screen v),T.transported (projected v),?_⟩
  change u = a • T.L x + D (0,screen v p)
  rw [h₂,← ht,← map_smul,← map_add,show a • ((1,0) : ℝ × Vec5) + (0,v) = (a,v) by simp]
  exact h₁.symm

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
