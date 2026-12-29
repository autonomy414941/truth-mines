module
public import TruthMines.Results.MyersPerryRigidity.OpticalFlux
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth compactly supported radial cutoff and its exact divergence. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Multiplier
open Filter Topology
namespace Optics

variable {g : MetricField} {U : Set E} {x : Vec5}

def bump : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def localized (m : Sym2Field5) (x : Vec5) (i : I) := bump (radius x) * angular m x i

theorem bump_inner {t : ℝ} (ht : t < 1/2) : bump t = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/2 ≤ |t-1|
  linarith [neg_le_abs (t-1)]

theorem bump_outer {t : ℝ} (ht : 2 ≤ t) : bump t = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/2 ≤ |t-1|
  linarith [le_abs_self (t-1)]

theorem localized_zero (m : Sym2Field5) (hx : radius x < 1/2) (i : I) :
    (fun y => localized m y i) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [cont_radius.continuousAt.eventually (Iio_mem_nhds hx)] with y hy
  rw [localized,bump_inner hy,zero_mul]

theorem cd_localized (h : StationaryVacuum g U) (i : I) :
    ContDiff ℝ ∞ (fun y => localized (g ∘ coords) y i) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : 0 < radius y
  · have H := (bump.contDiff.comp_contDiffOn smooth_radius).mul (cd_angular h i)
    exact H.contDiffAt (Ref.open_ref.mem_nhds hy)
  exact contDiffAt_const.congr_of_eventuallyEq (localized_zero _ (by linarith) _)

theorem localized_stationary (h : StationaryVacuum g U) (x : Vec5) (t : ℝ) (i : I) :
    localized (g ∘ coords) (translate t x) i = localized (g ∘ coords) x i := by
  rw [localized,localized,radius_translate]
  by_cases hx : 0 < radius x
  · have hu := covers h (project_mem hx)
    have he : project (translate t x) = translate ((radius x)⁻¹ * t) (project x) := by
      rw [project,radius_translate,translate,translate,project,smul_add,smul_smul]
    simp only [angular,he,flux,nativeScalarFlux5,nativeMetricDensity5,
      invariant_dr h hu,invariant_metric h hu]
  rw [bump_inner (show radius x < 1/2 by linarith),zero_mul,zero_mul]

theorem pd_bump (hx : 0 < radius x) (i : I) :
    pderiv5 i (bump ∘ radius) x =
      fderiv ℝ bump (radius x) 1 * pderiv5 i radius x := by
  have hd : DifferentiableAt ℝ bump (radius x) :=
    (bump.contDiffAt (n := 1)).differentiableAt (by simp)
  unfold pderiv5 Coordinate.partialAlong
  rw [fderiv_comp _ hd (radius_diff hx),ContinuousLinearMap.comp_apply]
  simp [smul_eq_mul,mul_comm]

/-- The derivative of the cutoff is multiplied by the null norm and
vanishes identically. No angular boundary terms occur. -/
theorem localized_div (h : StationaryVacuum g U) (hx : 0 < radius x) :
    let m := g ∘ coords
    div (localized m) x = bump (radius x) *
      ((radius x)⁻¹ * (nativeMetricDensity5 m (project x) * expansion m (project x))) := by
  let m := g ∘ coords
  have ht : (∑ i, pderiv5 i radius x * angular m x i) = 0 := by
    have hw (i : I) : pderiv5 i radius x = pderiv5 i radius (project x) :=
      (congrFun (projected_cov hx) i).symm
    simp only [angular,hw]
    rw [radial_component,null h (project_mem hx),mul_zero]
  have hd : DifferentiableAt ℝ (bump ∘ radius) x :=
    ((bump.contDiffAt (n := 1)).differentiableAt (by simp)).comp _ (radius_diff hx)
  have ha (i) := ((cd_angular h i).contDiffAt (Ref.open_ref.mem_nhds hx)).differentiableAt
    (by simp)
  have he (i : I) : pderiv5 i (fun z => localized m z i) x =
      fderiv ℝ bump (radius x) 1 * (pderiv5 i radius x * angular m x i) +
      bump (radius x) * pderiv5 i (fun z => angular m z i) x := by
    exact (pd_prod hd (ha i) i).trans (by rw [pd_bump hx,mul_assoc]; rfl)
  change div (localized m) x = _
  rw [div]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,ht,mul_zero,zero_add]
  exact congrArg (bump (radius x) * ·) (angular_div h hx)

theorem localized_nonneg (h : StationaryVacuum g U) (hi : Comparison.horizonInput (g ∘ coords))
    (x : Vec5) : 0 ≤ div (localized (g ∘ coords)) x := by
  by_cases hx : 0 < radius x
  · rw [localized_div h hx]
    exact mul_nonneg bump.nonneg (mul_nonneg (inv_pos.mpr hx).le
      (mul_nonneg (nativeMetricDensity_pos5 ((region_patch h).hd _ (covers h (project_mem hx)))).le
        (nonneg h hi (project_mem hx))))
  refine Finset.sum_nonneg fun i _ => ?_
  unfold pderiv5 Coordinate.partialAlong
  rw [(localized_zero _ (show radius x < 1/2 by linarith) i).fderiv_eq]
  simp

end Optics

end TruthMines.Results.MyersPerryRigidity
