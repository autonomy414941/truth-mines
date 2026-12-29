module
public import TruthMines.Results.MyersPerryRigidity.GeodesicSpray
public import TruthMines.Results.MyersPerryRigidity.SectionInverse
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The geodesic map has identity derivative at the central level. -/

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
namespace Congruence.Launch

variable {R : ℝ} {m : Sym2Field5} (P : Launch m R) {x : Vec5}

def position (x : Vec5) := (P.path (radius x-R,start R x)).1
def velocity (x : Vec5) := (P.path (radius x-R,start R x)).2

include P in
theorem positive : 0 < R := P.pos.trans P.small

theorem regular : ContDiffOn ℝ ∞ (fun x => P.path (radius x-R,start R x)) (zone R P.width) := by
  have hi := shrink P.small
  refine P.smooth.comp (((smooth_radius.mono hi).sub contDiffOn_const).prodMk
    ((smooth_start R).mono hi)) ?_
  intro x hx
  exact ⟨abs_lt.mp (Radial.mem.mp hx),center P.pos (start_radius (hi hx) P.positive)⟩

theorem fixed (hx : radius x = R) : P.position x = x := by
  simp only [position,start_at hx,hx,sub_self,P.starts x (center P.pos hx)]

theorem initial (hx : radius x = R) : P.velocity x = ray x := by
  simp only [velocity,start_at hx,hx,sub_self,P.starts x (center P.pos hx)]

theorem position_tr (x : Vec5) (t : ℝ) :
    P.position (translate t x) = translate t (P.position x) := by
  simp only [position,radius_translate,start_shift,P.time,Flow.shiftPhase]

theorem velocity_tr (x : Vec5) (t : ℝ) :
    P.velocity (translate t x) = P.velocity x := by
  simp only [velocity,radius_translate,start_shift,P.time,Flow.shiftPhase]

include P in
private theorem start_rate (hx : radius x = R) :
    HasFDerivAt (start R)
      (ContinuousLinearMap.id ℝ Vec5 - (fderiv ℝ radius x).smulRight (ray x)) x := by
  have hr : 0 < radius x := P.positive.trans_eq hx.symm
  have hv := (smooth_ray.contDiffAt (Ref.open_ref.mem_nhds hr)).differentiableAt (by simp)
  have hs := (hasFDerivAt_id (𝕜 := ℝ) x).sub
    (((radius_diff hr).hasFDerivAt.sub_const R).smul hv.hasFDerivAt)
  simp only [hx,sub_self,zero_smul,zero_add] at hs
  exact hs

theorem identity_rate (hx : radius x = R) :
    HasFDerivAt P.position (ContinuousLinearMap.id ℝ Vec5) x := by
  let f := fun z : ℝ × Vec5 => (P.path z).1
  have hi := center P.pos hx
  have h0 : (0:ℝ) ∈ Ioo (-P.width) P.width := ⟨neg_lt_zero.mpr P.pos,P.pos⟩
  have dh : DifferentiableAt ℝ f (0,x) :=
    (P.smooth.fst.contDiffAt ((isOpen_Ioo.prod (open_zone _ _)).mem_nhds
      (show (0,x) ∈ Ioo (-P.width) P.width ×ˢ zone R P.width from ⟨h0,hi⟩))).differentiableAt
      (by simp)
  let D := fderiv ℝ f (0,x)
  have hd : HasFDerivAt f D (0,x) := dh.hasFDerivAt
  have htime : D (1,0) = ray x := by
    have h : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const _ x)
    have h₁ := hd.comp_hasDerivAt (0:ℝ) h
    have h₂ := (ContinuousLinearMap.fst ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt _
      (P.ode _ hi 0 h0)
    have he := h₁.unique h₂
    rw [P.starts x hi] at he
    exact he
  have hspace (u : Vec5) : D (0,u) = u := by
    have h₁ := hd.comp x ((hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id x))
    have he : f ∘ (fun z => ((0:ℝ),z)) =ᶠ[𝓝 x] id := by
      filter_upwards [(open_zone R P.width).mem_nhds hi] with z hz
      simp only [Function.comp_apply,f,P.starts _ hz,id_eq]
    have hi' := (h₁.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (𝕜 := ℝ) x)
    exact DFunLike.congr_fun hi' u
  have hF : HasFDerivAt f D (radius x-R,start R x) := by
    rw [hx,sub_self,start_at hx]
    exact hd
  have hc := hF.comp x (((radius_diff (P.positive.trans_eq hx.symm)).hasFDerivAt.sub_const R).prodMk
    (P.start_rate hx))
  apply hc.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  let t := fderiv ℝ radius x u
  change D (t,u - t • ray x) = u
  have hsplit : (t,u - t • ray x) = t • ((1,0) : ℝ × Vec5) + (0,u-t • ray x) := by simp
  rw [hsplit,map_add,map_smul,htime,hspace,add_sub_cancel]

end Congruence.Launch

end TruthMines.Results.MyersPerryRigidity
