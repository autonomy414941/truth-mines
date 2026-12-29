module
public import TruthMines.Results.MyersPerryRigidity.OpticalBochner
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tangent differentiation on the null cylinder and the homogeneous projection. -/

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

variable {x : Vec5} {u : Scalar}

def cov (u : Scalar) (x : Vec5) : E := fun i => pderiv5 i u x

def radial (u : Scalar) (x : Vec5) : ℝ := cov radius x ⬝ᵥ cov u x

def project (x : Vec5) := (radius x)⁻¹ • x

theorem cont_radius : Continuous radius := Ref.continuous_r.comp coords.continuous

theorem smooth_radius : ContDiffOn ℝ ∞ radius Ref.domain :=
  Ref.smooth_r.comp coords.contDiff.contDiffOn (fun _ hx => hx)

theorem radius_diff (hx : 0 < radius x) : DifferentiableAt ℝ radius x :=
  (smooth_radius.contDiffAt (Ref.open_ref.mem_nhds hx)).differentiableAt (by simp)

theorem radius_mul {c : ℝ} (hc : 0 < c) (x : Vec5) :
    radius (c • x) = c * radius x := by
  simp only [radius,map_smul,r,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]

theorem project_mem (hx : 0 < radius x) : radius (project x) = 1 :=
  (radius_mul (inv_pos.mpr hx) x).trans (inv_mul_cancel₀ hx.ne')

theorem project_eq (hx : radius x = 1) : project x = x := by simp [project,hx]

theorem cov_radius (hx : 0 < radius x) : cov radius x = Ref.n (coords x) := by
  ext i
  exact (Ref.radial_D x i).trans (Ref.D_r hx i)

theorem unit_cov (hx : 0 < radius x) : cov radius x ⬝ᵥ cov radius x = 1 := by
  rw [cov_radius hx]
  exact Comparison.unit_n hx

theorem projected_cov (hx : 0 < radius x) : cov radius (project x) = cov radius x := by
  rw [cov_radius (by rw [project_mem hx]; exact zero_lt_one), cov_radius hx]
  ext i
  have hr : r (coords (project x)) = 1 := project_mem hx
  simp only [Ref.n,hr,div_one]
  simp only [project,map_smul,Pi.smul_apply,smul_eq_mul]
  simp [radius,div_eq_mul_inv,mul_comm]

theorem smooth_project : ContDiffOn ℝ ∞ project Ref.domain :=
  (smooth_radius.inv (fun _ hy => (show 0 < radius _ from hy).ne')).smul contDiffOn_id

theorem project_diff (hx : 0 < radius x) : DifferentiableAt ℝ project x :=
  (smooth_project.contDiffAt (Ref.open_ref.mem_nhds hx)).differentiableAt (by simp)

theorem project_deriv (hx : 0 < radius x) (X : Vec5) :
    fderiv ℝ project x X = (radius x)⁻¹ • (X - (fderiv ℝ radius x X) • project x) := by
  have he : (fun y => radius y • project y) =ᶠ[𝓝 x] id := by
    filter_upwards [Ref.open_ref.mem_nhds hx] with y hy
    exact smul_inv_smul₀ (show 0 < radius y from hy).ne' y
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_smul (radius_diff hx) (project_diff hx),fderiv_id] at hd
  have he' := DFunLike.congr_fun hd X
  simp only [_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply] at he'
  rw [← eq_sub_iff_add_eq.mpr he',inv_smul_smul₀ hx.ne']

theorem min_tangent (hx : radius x = 1) (hu : DifferentiableAt ℝ u x)
    (hmin : ∀ z, radius z = 1 → u x ≤ u z) (X : Vec5) (ht : fderiv ℝ radius x X = 0) :
    fderiv ℝ u x X = 0 := by
  have hp := zero_lt_one.trans_le hx.ge
  have hm : IsLocalMin (u ∘ project) x := by
    filter_upwards [Ref.open_ref.mem_nhds hp] with y hy
    simpa only [Function.comp_apply,project_eq hx] using hmin (project y) (project_mem hy)
  have hd := hm.fderiv_eq_zero
  rw [fderiv_comp x (show DifferentiableAt ℝ u (project x) by rwa [project_eq hx])
    (project_diff hp)] at hd
  simpa only [ContinuousLinearMap.comp_apply,project_deriv hp,ht,zero_smul,sub_zero,hx,
    inv_one,one_smul,project_eq hx,_root_.zero_apply] using DFunLike.congr_fun hd X

theorem proportional (hx : radius x = 1) (hu : DifferentiableAt ℝ u x)
    (hz : ∀ y, radius y = 1 → u y = 0) (i : I) :
    pderiv5 i u x = radial u x * cov radius x i := by
  let N := coords.symm (cov radius x)
  have hn : fderiv ℝ radius x N = 1 := by
    rw [Multiplier.evaluate]
    exact unit_cov (zero_lt_one.trans_le hx.ge)
  have hd : fderiv ℝ u x N = radial u x := Multiplier.evaluate u x N
  have ht : fderiv ℝ radius x (basisVec5 i - cov radius x i • N) = 0 := by
    rw [map_sub,map_smul,hn,smul_eq_mul,mul_one]
    exact sub_self _
  have he := min_tangent hx hu (fun y hy => by rw [hz _ hy,hz _ hx]) _ ht
  rw [map_sub,map_smul,hd,smul_eq_mul,mul_comm,sub_eq_zero] at he
  exact he

end Optics

end TruthMines.Results.MyersPerryRigidity
