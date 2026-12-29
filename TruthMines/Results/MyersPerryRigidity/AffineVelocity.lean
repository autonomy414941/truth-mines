module
public import TruthMines.Results.MyersPerryRigidity.LaunchDerivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Push the affine velocity to the fixed time slice and extend by translations. -/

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

theorem along_line (hx : x ∈ zone R P.width) :
    HasDerivAt (fun t => (P.position (line x t),P.velocity (line x t)))
      (P.velocity x,force m (P.position x) (P.velocity x)) 0 := by
  let u := radius x-R
  have hr : 0 < radius x := shrink P.small hx
  have h₁ := center P.pos (start_radius hr P.positive)
  have h₂ : u ∈ Ioo (-P.width) P.width := abs_lt.mp (Radial.mem.mp hx)
  have ht : HasDerivAt (fun s => u+s) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add _
  have hd := (show HasDerivAt (fun t => P.path (t,start R x))
      (spray m (P.path (u,start R x))) (u+0) by rw [add_zero]; exact P.ode _ h₁ _ h₂).scomp 0 ht
  rw [one_smul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hr)] with t ht
  have ht' : 0 < radius x+t := by linarith
  have he : start R (line x t) = start R x := by
    rw [start,line_radius hr ht',line_ray hr ht',start,line,
      show radius x+t-R = (radius x-R)+t by ring,add_smul]
    abel
  simp only [position,velocity,Function.comp_apply,line_radius hr ht',he,
    show radius x+t-R = u+t by unfold u; ring]

def liftField (G : Vec5 → Vec5) (x : Vec5) := P.velocity (G (zeroTime x))

theorem invariant (G : Vec5 → Vec5) (x : Vec5) (s : ℝ) :
    P.liftField G (translate s x) = P.liftField G x := by
  simp only [liftField,zero_tr]

theorem local_lift {G : Vec5 → Vec5} {V : Set Vec5}
    (ho : IsOpen V) (hi : V ⊆ zone R P.width) (hg : LeftInvOn G P.position V)
    (hx : x ∈ V) (ht : P.position x 0 = 0) :
    P.liftField G ∘ P.position =ᶠ[𝓝 x] P.velocity := by
  have h₁ : ContinuousAt P.position x :=
    P.regular.fst.continuousOn.continuousAt ((open_zone _ _).mem_nhds (hi hx))
  have h₂ : ContinuousAt (fun y => translate (-(P.position y 0)) y) x :=
    continuousAt_id.add (((proj5CLM 0).continuous.continuousAt.comp h₁).neg.smul continuousAt_const)
  have h₃ : translate (-(P.position x 0)) x ∈ V := by simpa [translate,ht] using hx
  filter_upwards [h₂.preimage_mem_nhds (ho.mem_nhds h₃)] with y hy
  change P.velocity (G (translate (-(P.position y 0)) (P.position y))) = _
  rw [← P.position_tr,hg hy,P.velocity_tr]

theorem affine_rate {G : Vec5 → Vec5} {V : Set Vec5}
    (ho : IsOpen V) (hi : V ⊆ zone R P.width) (hg : LeftInvOn G P.position V)
    {U : Set Vec5} (hoU : IsOpen U) (ht : TimeInvariant U m)
    (hy : zeroTime x ∈ P.position '' V) (hx : x ∈ U)
    (hL : DifferentiableAt ℝ (P.liftField G) x) :
    fderiv ℝ (P.liftField G) x (P.liftField G x) =
      force m x (P.liftField G x) := by
  obtain ⟨y,hv,he⟩ := hy
  have he' : P.position y 0 = 0 := by rw [he,time_zero]
  have hf := P.local_lift ho hi hg hv he'
  have hh : P.liftField G x = P.velocity y := by rw [liftField,← he,hg hv]
  let z := fun s => translate (x 0) (P.position (line y s))
  have h₀ : z 0 = x := by simp only [z,line,zero_smul,add_zero,he,undo]
  have hd := P.along_line (hi hv)
  have hpos : HasDerivAt (fun t => P.position (line y t)) (P.velocity y) 0 :=
    (ContinuousLinearMap.fst ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt _ hd
  have hvel : HasDerivAt (fun t => P.velocity (line y t))
      (force m (P.position y) (P.velocity y)) 0 :=
    (ContinuousLinearMap.snd ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt _ hd
  have hZ : HasDerivAt z (P.velocity y) 0 := hpos.add_const _
  have hL' : HasFDerivAt (P.liftField G) (fderiv ℝ (P.liftField G) x) (z 0) := by
    rw [h₀]
    exact hL.hasFDerivAt
  have hline : Tendsto (line y) (𝓝 0) (𝓝 y) := by
    have hc : Continuous (line y) := by unfold line; fun_prop
    simpa only [line,zero_smul,add_zero] using hc.tendsto (0:ℝ)
  have hlocal : P.liftField G ∘ z =ᶠ[𝓝 (0:ℝ)] fun t => P.velocity (line y t) := by
    filter_upwards [hf.comp_tendsto hline] with t h
    simp only [Function.comp_apply,z,P.invariant]
    exact h
  have hD := (hL'.comp_hasDerivAt _ hZ).unique (hvel.congr_of_eventuallyEq hlocal)
  rw [hh,hD,he]
  simp only [force,zeroTime,ht.gamma hoU _ hx]

theorem zero_acceleration {L : VecField5} (hL : DifferentiableAt ℝ L x)
    (hd : fderiv ℝ L x (L x) = force m x (L x)) : covDerivVec5 m L L x = 0 := by
  ext i
  have he := congrArg (fun v : Vec5 => v i) hd
  change fderiv ℝ L x (L x) i = -(∑ j, L x j * (∑ k, christoffel5 m x i j k * L x k)) at he
  rw [Flow.component hL] at he
  change (∑ j, L x j * covDerivVec10_5 m L x j i) = 0
  simp only [covDerivVec10_5,Coordinate.covariant,mul_add,Finset.sum_add_distrib,he,neg_add_cancel]

end Congruence.Launch

end TruthMines.Results.MyersPerryRigidity
