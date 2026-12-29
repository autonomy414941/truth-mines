module
public import TruthMines.Results.MyersPerryRigidity.HorizonSpray
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Invertible differential of the transverse exponential map on the null face. -/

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
namespace Tube.Spray
variable {m : Sym2Field5} {G : Set E} {N : VecField5} (P : Spray m G N) {x : Vec5}

def position (x : Vec5) := P.chart (radius x - 1,x)
def span := min P.width (1/2)

theorem span_pos : 0 < P.span := lt_min P.pos (by norm_num)
theorem span_small : P.span < 1 := (min_le_right _ _).trans_lt (by norm_num)
theorem span_le : P.span ≤ P.width := min_le_left _ _

theorem regular :
    ContDiffOn ℝ ∞ (fun y => P.path (radius y - 1,y)) (zone 1 P.span) :=
  P.smooth.comp (((smooth_radius.mono (shrink P.span_small)).sub contDiffOn_const).prodMk
    contDiffOn_id) (fun _ hy => ⟨P.interval (Radial.sub P.span_le hy),shrink P.span_small hy⟩)

theorem fixed_position (hx : x ∈ horizon) : P.position x = x := by
  rw [position,show radius x = 1 from hx,sub_self,P.fixed hx]

theorem position_time (hx : x ∈ Ref.domain) (t : ℝ) :
    P.position (translate t x) = translate t (P.position x) := by
  simp only [position,chart,radius_translate,P.time _ hx,Flow.shiftPhase]

private theorem start_rate (hx : x ∈ horizon) :
    HasFDerivAt (start 1)
      (ContinuousLinearMap.id ℝ Vec5 - (fderiv ℝ radius x).smulRight (ray x)) x := by
  have hr := Cylinder.sphere_mem hx
  have hv := (smooth_ray.contDiffAt (Ref.open_ref.mem_nhds hr)).differentiableAt (by simp)
  have hs := (hasFDerivAt_id (𝕜 := ℝ) x).sub
    (((radius_diff hr).hasFDerivAt.sub_const 1).smul hv.hasFDerivAt)
  simp only [show radius x = 1 from hx,sub_self,zero_smul,zero_add] at hs
  exact hs

theorem differential (hx : x ∈ horizon) (u : Vec5) :
    fderiv ℝ P.position x u =
      fderiv ℝ radius x u • N x + (u - fderiv ℝ radius x u • ray x) := by
  have hm := Cylinder.sphere_mem hx
  let D := fderiv ℝ P.chart (0,x)
  have hd : HasFDerivAt P.chart D (0,x) :=
    ((P.smooth.fst.contDiffAt ((isOpen_Ioo.prod Ref.open_ref).mem_nhds
      (show (0,x) ∈ Ioo (-P.width) P.width ×ˢ Ref.domain from
        ⟨P.center_time,hm⟩))).differentiableAt (by simp)).hasFDerivAt
  have htime : D (1,0) = N x := by
    have h : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const _ x)
    have hc := hd.comp_hasDerivAt (0:ℝ) h
    exact (hc.unique (P.travel P.center_time hm)).trans (P.start_velocity hx)
  have hspace : D (0,u) = u - fderiv ℝ radius x u • ray x := by
    have h₁ := hd.comp x ((hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id x))
    have he : P.chart ∘ (fun z => ((0:ℝ),z)) =ᶠ[𝓝 x] start 1 := by
      filter_upwards [Ref.open_ref.mem_nhds hm] with y hy
      simp only [Function.comp_apply,chart,P.initial _ hy]
    exact DFunLike.congr_fun ((h₁.congr_of_eventuallyEq he.symm).unique (start_rate hx)) u
  have hf : HasFDerivAt P.chart D (radius x - 1,x) := by
    rw [show radius x = 1 from hx,sub_self]
    exact hd
  have hc := hf.comp (f := fun y => (radius y - 1,y)) x (((radius_diff hm).hasFDerivAt.sub_const 1).prodMk (hasFDerivAt_id x))
  let t := fderiv ℝ radius x u
  have h : fderiv ℝ P.position x u = D (t,u) := DFunLike.congr_fun hc.fderiv u
  rw [h,show (t,u) = t • ((1,0) : ℝ × Vec5) + (0,u) by simp,
    map_add,map_smul,htime,hspace]

theorem invertible (hx : x ∈ horizon) (hn : 0 < fderiv ℝ radius x (N x)) :
    (fderiv ℝ P.position x).IsInvertible := by
  let L := fderiv ℝ P.position x
  have hj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    change fderiv ℝ P.position x u = 0 at hu
    rw [P.differential hx] at hu
    have he := congrArg (fderiv ℝ radius x) hu
    rw [map_add,map_smul,map_sub,map_smul,ray_speed (Cylinder.sphere_mem hx),smul_eq_mul,
      smul_eq_mul,mul_one,sub_self,add_zero,map_zero] at he
    rw [(mul_eq_zero.mp he).resolve_right hn.ne',zero_smul,zero_smul,zero_add,sub_zero] at hu
    exact hu
  have bij : Function.Bijective L.toLinearMap :=
    ⟨hj,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hj⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv,rfl⟩

end Tube.Spray

end TruthMines.Results.MyersPerryRigidity
