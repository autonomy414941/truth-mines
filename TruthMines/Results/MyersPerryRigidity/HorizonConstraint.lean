module
public import TruthMines.Results.MyersPerryRigidity.HorizonCurvature
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The vacuum constraint preserves the horizon one-form along the generator. -/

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
namespace Surface
/-- Compute the full trace using one transverse vector, without a choice of null frame. -/
theorem trace_restriction (F : Vec5 →ₗ[ℝ] Vec5) (a : Vec5 →ₗ[ℝ] ℝ)
    (n : Vec5 →L[ℝ] ℝ) (p z : Vec5) (hp : n p = 1) (hz : n z = 0)
    (hf : n (F p) = 0) (ht : ∀ u, n u = 0 → F u = a u • z) :
    (∑ i, F (basisVec5 i) i) = a z := by
  have he (u : Vec5) : F u = a u • z - (n u * a p) • z + n u • F p := by
    have h := ht (u - n u • p) (by rw [map_sub,map_smul,hp,smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,sub_smul,sub_eq_iff_eq_add] at h
    exact h
  have sum₁ (v : Vec5) : ∑ i, n (basisVec5 i) * v i = n v := by
    conv_rhs => rw [vec5_eq_sum_proj_basis v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  have sum₂ : ∑ i, a (basisVec5 i) * z i = a z := by
    conv_rhs => rw [vec5_eq_sum_proj_basis z]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  have sum₃ : ∑ i, n (basisVec5 i) * a p * z i = 0 := by
    simp only [mul_right_comm _ (a p),← Finset.sum_mul,sum₁,hz,zero_mul]
  have hi (i : I) := he (basisVec5 i)
  simp only [hi,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,sum₁,sum₂,sum₃,hf,sub_zero,add_zero]

namespace Seed
variable {m : Sym2Field5} {U : Set Vec5} {V : VecField5} {x : Vec5} (d : Seed m U V)
include d

theorem curl_zero (hx : x ∈ horizon) (hr : ∀ i j, ricci5 m x i j = 0)
    {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    curl (omega m V) x (V x) u = 0 := by
  let a : Vec5 →ₗ[ℝ] ℝ :=
    ((fderiv ℝ (omega m V) x).flip u - fderiv ℝ (omega m V) x u).toLinearMap
  have ha (w : Vec5) : a w = curl (omega m V) x w u := rfl
  have he' (w : Vec5) (hw : fderiv ℝ radius x w = 0) :
      ((curvatureMap m V x).flip u) w = a w • V x := by
    rw [LinearMap.flip_apply,ha]
    exact d.curvature_restriction hx hw hu
  have hf := (d.tangent_iff hx _).mpr (perpendicular d.patch (d.contains hx) d.smooth x u)
  have he := trace_restriction ((curvatureMap m V x).flip u) a (fderiv ℝ radius x)
    x (V x) (euler hx) (d.tangent x hx) hf he'
  simp only [LinearMap.flip_apply,ha,trace_zero d.patch (d.contains hx) d.smooth hr] at he
  exact he.symm

/-- The Lie derivative of the connection one-form vanishes on tangents. -/
theorem invariant (hx : x ∈ horizon) (hr : ∀ i j, ricci5 m x i j = 0)
    {u : Vec5} (hu : fderiv ℝ radius x u = 0) :
    fderiv ℝ (omega m V) x (V x) u + omega m V x (fderiv ℝ V x u) = 0 := by
  have he := congr_tangent hx ((d.form_diff hx).clm_apply (d.at_face hx))
    (differentiableAt_const (1 : ℝ)) (fun _ hy => d.unit_form hy) hu
  rw [apply_deriv (d.form_diff hx) (d.at_face hx),fderiv_const_apply,_root_.zero_apply] at he
  have ha := d.curl_zero hx hr hu
  unfold curl at ha
  linarith only [he,ha]

end Seed

end Surface

end TruthMines.Results.MyersPerryRigidity
