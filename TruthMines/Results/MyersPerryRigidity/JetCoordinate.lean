module
public import TruthMines.Results.MyersPerryRigidity.FirstMixedJet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The signed affine parameter, its regular points and division to first order. -/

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
variable {m : Sym2Field5} {G : Set E} {N : VecField5} {x : Vec5} (T : Affine m G N)

theorem ds (hx : x ∈ T.region) : fderiv ℝ T.param x (T.L x) = 1 := by
  rw [evaluate]
  exact T.unit_speed T.travels hx

theorem tangent_zero (hx : x ∈ horizon) {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    fderiv ℝ T.param x u = 0 := by
  have he : EqOn T.param (fun _ => (0 : ℝ)) horizon := fun _ hp => T.param_zero hp
  rw [congr_tangent hx (regular T.open_region (T.contains hx) T.param_smooth)
    (differentiableAt_const _) he hu,fderiv_const_apply,_root_.zero_apply]

theorem by_density {f g : Scalar} (hx : x ∈ T.region)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : ∀ y ∈ T.region, T.param y ≠ 0 → f y = g y) : f x = g x := by
  by_cases ha : T.param x = 0
  · have hp : x ∈ horizon := (T.face hx).mp ha
    have h₀ : (0 : ℝ) ∈ Ioo (-T.width) T.width := ⟨neg_lt_zero.mpr T.pos,T.pos⟩
    have hu := (T.travels x hp _ h₀).continuousAt
    have ht : Tendsto (fun t => T.chart (t,x)) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
      simpa only [ContinuousWithinAt,T.zero x hp] using hu.continuousWithinAt (s := {(0:ℝ)}ᶜ)
    refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hg.tendsto.comp ht) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h₀),
      self_mem_nhdsWithin] with t h hne
    apply he _ (T.coordinates ⟨h,hp⟩)
    rw [T.read h hp]
    exact hne
  exact he _ hx ha

theorem divide_on_rays (M : Patch m T.region) {f : Scalar} (hf : ContDiffOn ℝ ∞ f T.region)
    (h₀ : ∀ y ∈ horizon, f y = 0) :
    ∃ a : Scalar, ContDiffOn ℝ ∞ a T.region ∧
      ∀ y ∈ T.region, f y = T.param y * a y := by
  obtain ⟨P⟩ := NormalRays.of_product T.open_region T.param_smooth
    (fun _ hx => abs_lt.mpr (T.valid hx)) T.foot_smooth (fun _ hx => T.base hx)
    T.smooth_chart T.coordinates T.zero (fun _ hx => T.recover_point hx) T.travels
  exact ⟨_,P.smooth_moment 0 (Transport.cd_along M T.smooth hf),
    fun _ hx => P.initial_moment M T.smooth hf h₀ hx⟩

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
