module
public import TruthMines.Results.MyersPerryRigidity.OpticalMinimum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Angular divergence of the homogeneous extension of the horizon flux. -/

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

/-- The ambient density current. Its radial component is d F. -/
def flux (m : Sym2Field5) : Current := nativeScalarFlux5 m radius

theorem cd_current (h : StationaryVacuum g U) (i : I) :
    ContDiffOn ℝ ∞ (fun y => flux (g ∘ coords) y i) (region U) :=
  cd_flux (region_patch h) (region_radius _) i

theorem radial_component (m : Sym2Field5) (x : Vec5) :
    ∑ i, pderiv5 i radius x * flux m x i = nativeMetricDensity5 m x * normSq m x := by
  unfold normSq pair
  rw [Finset.mul_sum]
  unfold flux nativeScalarFlux5 grad
  exact Finset.sum_congr rfl fun i _ => by ring

theorem euler (hx : radius x = 1) : fderiv ℝ radius x x = 1 := by
  have hn := unit_cov (zero_lt_one.trans_le hx.ge)
  rw [Multiplier.evaluate,← hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i * cov radius x i = cov radius x i * cov radius x i
  rw [cov_radius (zero_lt_one.trans_le hx.ge)]
  have hr : r (coords x) = 1 := hx
  by_cases hi : i = 0
  · simp [hi]
  simp only [Ref.n,ite_eq_right hi,hr,div_one]
  rfl

theorem ray_cov (hx : radius x = 1) (i : I) : fderiv ℝ (pderiv5 i radius) x x = 0 := by
  have hr := zero_lt_one.trans_le hx.ge
  have he : pderiv5 i radius =ᶠ[𝓝 x] (pderiv5 i radius) ∘ project := by
    filter_upwards [Ref.open_ref.mem_nhds hr] with y hy
    exact (congrFun (projected_cov hy) i).symm
  have hd : DifferentiableAt ℝ (pderiv5 i radius) (project x) := by
    rw [project_eq hx]
    have hc : ContDiffOn ℝ ∞ (pderiv5 i radius) Ref.domain :=
      (smooth_radius.fderiv_of_isOpen Ref.open_ref (by simp)).clm_apply contDiffOn_const
    exact (hc.contDiffAt (Ref.open_ref.mem_nhds hr)).differentiableAt (by simp)
  rw [he.fderiv_eq,fderiv_comp _ hd (project_diff hr),ContinuousLinearMap.comp_apply,
    project_deriv hr,euler hx,project_eq hx,one_smul,sub_self,smul_zero,map_zero]

theorem ray_flux (h : StationaryVacuum g U) (hx : radius x = 1) :
    let m := g ∘ coords
    (∑ i, pderiv5 i radius x * fderiv ℝ (fun y => flux m y i) x x) =
      nativeMetricDensity5 m x * speed m x := by
  let m := g ∘ coords
  have hp := region_patch h
  have hu := covers h hx
  let B := fun _ : I => x
  let J := fun i y => pderiv5 i radius y * flux m y i
  have hd (i) := diff hp hu (cd_deriv hp (region_radius U) i)
  have hj (i) := diff hp hu (cd_current h i)
  have hs (i) : Coordinate.partialAlong B 0 (J i) x =
      pderiv5 i radius x * fderiv ℝ (fun y => flux m y i) x x := by
    unfold J m
    rw [Coordinate.partialAlong_mul B (hd i) (hj i)]
    simp only [Coordinate.partialAlong,B,ray_cov hx,zero_mul,zero_add]
  have he : (fun y => ∑ i, J i y) = (fun y => nativeMetricDensity5 m y * normSq m y) :=
    funext (radial_component m)
  have hdens := diff hp hu (nativeMetricDensity_smooth5 hp.hg hp.hd)
  have ht : Coordinate.partialAlong B 0 (normSq m) x = speed m x := by
    change fderiv ℝ (normSq m) x x = _
    have hw := euler hx
    rw [Multiplier.evaluate] at hw ⊢
    unfold m
    simp only [proportional hx (diff hp hu (cd_norm h)) (fun _ hy => null h hy),
      mul_left_comm (x _) (radial _ _),← Finset.mul_sum]
    rw [show (∑ i, x i * cov radius x i) = 1 from hw,mul_one]
    rfl
  have hf := Coordinate.partialAlong_sum B Finset.univ (f := J) (fun i _ => (hd i).mul (hj i)) 0
  rw [he] at hf
  unfold m at hf
  rw [Coordinate.partialAlong_mul B hdens (diff hp hu (cd_norm h)),ht,null h hx,mul_zero,zero_add] at hf
  refine Eq.trans (Finset.sum_congr rfl fun i _ => (hs i).symm) hf.symm

def angular (m : Sym2Field5) (x : Vec5) := flux m (project x)

theorem cd_angular (h : StationaryVacuum g U) (i : I) :
    ContDiffOn ℝ ∞ (fun y => angular (g ∘ coords) y i) Ref.domain :=
  (cd_current h i).comp smooth_project (fun _ hy => covers h (project_mem hy))

theorem angular_slot (h : StationaryVacuum g U) (hx : 0 < radius x) (i : I) :
    let m := g ∘ coords
    pderiv5 i (fun z => angular m z i) x =
      (radius x)⁻¹ * (pderiv5 i (fun z => flux m z i) (project x) -
      pderiv5 i radius (project x) * fderiv ℝ (fun z => flux m z i) (project x) (project x)) := by
  have hd := diff (region_patch h) (covers h (project_mem hx)) (cd_current h i)
  have ht : pderiv5 i radius (project x) = pderiv5 i radius x := congrFun (projected_cov hx) i
  change fderiv ℝ ((fun z => flux (g ∘ coords) z i) ∘ project) x (basisVec5 i) = _
  rw [fderiv_comp _ hd (project_diff hx),ContinuousLinearMap.comp_apply,project_deriv hx,
    map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,ht]
  rfl

theorem angular_div (h : StationaryVacuum g U) (hx : 0 < radius x) :
    let m := g ∘ coords
    div (angular m) x =
      (radius x)⁻¹ * (nativeMetricDensity5 m (project x) * expansion m (project x)) := by
  have he := ray_flux h (project_mem hx)
  have hw := wave_div (region_patch h) (covers h (project_mem hx)) (region_radius _)
  dsimp only at he ⊢
  unfold div
  simp only [angular_slot h hx,← Finset.mul_sum,Finset.sum_sub_distrib,he]
  change (radius x)⁻¹ * (div (nativeScalarFlux5 (g ∘ coords) radius) (project x) - _) = _
  rw [hw,expansion,← mul_sub]

end Optics

end TruthMines.Results.MyersPerryRigidity
