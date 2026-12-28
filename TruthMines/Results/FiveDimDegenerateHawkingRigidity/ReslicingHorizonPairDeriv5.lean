/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingKoszul5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {U : Set Vec5}

lemma radialCovector_hessian_symm {x : Vec5} (hx : x∈S.collarDomain5) (u v : Vec5) :
    fderiv ℝ (radialCovector5 S) x u v=fderiv ℝ (radialCovector5 S) x v u := by
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => S.r_fn (proj4 z)) x :=
    ((S.smooth_r.comp contDiff_proj4.contDiffOn (fun _ h => h)).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx))
  exact (hs.isSymmSndFDerivAt (by simp)).eq u v

lemma horizonKPair_deriv_tangent (hg : SatisfiesEinsteinVacuum5 g U)
    (hU : S.horizonSet5⊆U)
    (hK : ∀ x∈S.horizonSet5, ∀ v : Vec5, bilinForm5 (g x) (horizonNullGen5 x) v=radialCovector5 S x v)
    {x u : Vec5} (hx : x∈S.horizonSet5) (hu : radialCovector5 S x u=0) (v : Vec5) :
    metricDirectional5 g x u (horizonNullGen5 x) v=fderiv ℝ (radialCovector5 S) x u v := by
  obtain ⟨γ,hγ0,hγ,hH⟩ := exists_horizon_tangent_path hx hu
  let f := fun z => bilinForm5 (g z) (horizonNullGen5 x) v
  have hf : DifferentiableAt ℝ f (γ 0) := by
    rw [hγ0]
    exact (((metricPair_smooth hg (horizonNullGen5 x) v).contDiffAt
      (hg.isOpen_domain.mem_nhds (hU hx))).differentiableAt (by simp))
  have hc : DifferentiableAt ℝ (fun z => radialCovector5 S z v) (γ 0) := by
    rw [hγ0]
    exact ((((radialCovector5_smooth S).clm_apply contDiffOn_const).contDiffAt
      (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp))
  have h := hf.hasFDerivAt.comp_hasDerivAt 0 hγ
  have he : (fun t => f (γ t))=ᶠ[𝓝 (0:ℝ)] fun t => radialCovector5 S (γ t) v := by
    filter_upwards [hH] with t ht
    exact hK _ ht v
  have hcv : DifferentiableAt ℝ (radialCovector5 S) (γ 0) := by
    rw [hγ0]
    exact (((radialCovector5_smooth S).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp))
  have h1 := (hcv.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (x:=γ 0) (c:=v))).comp_hasDerivAt 0 hγ
  have hh := (h.congr_of_eventuallyEq he.symm).unique h1
  rw [hγ0] at hh
  rw [metricDirectional_eq_fderiv hg (hU hx)]
  simpa [ContinuousLinearMap.comp_apply] using hh

lemma radialCovector_radial_deriv_zero {x : Vec5} (hx : x∈S.horizonSet5) (v : Vec5) :
    fderiv ℝ (radialCovector5 S) x (S.radialDir5 x) v=0 := by
  let q := proj4 x
  let γ := fun t : ℝ => x+t • S.radialDir5 x
  have hγ0 : γ 0=x := by simp [γ]
  have hγ : HasDerivAt γ (S.radialDir5 x) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const (S.radialDir5 x)
    rw [one_smul] at h
    exact h.const_add x
  have hproj (t : ℝ) : proj4 (γ t)=radialRay S t q := by
    unfold γ radialRay
    rw [←spatialProj45CLM_apply,map_add,map_smul,spatialProj45CLM_apply,spatialProj45CLM_apply]
    exact congr_arg (fun v => proj4 x+t • v) (proj4_embed4_5 _ _)
  have hcv : DifferentiableAt ℝ (radialCovector5 S) (γ 0) := by
    rw [hγ0]
    exact (((radialCovector5_smooth S).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx.1)).differentiableAt (by simp))
  have h := (hcv.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (x:=γ 0) (c:=v))).comp_hasDerivAt 0 hγ
  have he : (fun t => radialCovector5 S (γ t) v)=ᶠ[𝓝 (0:ℝ)] fun _ => radialCovector5 S x v := by
    have h0 : (0:ℝ)∈Ioo (-S.r₀) S.r₀ := ⟨by linarith [S.hr₀],S.hr₀⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    have hm : γ t∈S.collarDomain5 := by
      change proj4 (γ t)∈S.U_shell
      rw [hproj]
      exact radialRay_mem S hx ht
    rw [radialCovector5_eval hm,radialCovector5_eval hx.1,hproj]
    exact congr_arg (fun n => @inner ℝ Vec4 _ n (proj4 v)) (S.gradR4_ray_eq hx.1 hx.2 ht)
  have hh := (h.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)
  rw [hγ0] at hh
  simpa [ContinuousLinearMap.comp_apply] using hh

lemma radialCovector_time_deriv_zero {x : Vec5} (hx : x∈S.collarDomain5) (v : Vec5) :
    fderiv ℝ (radialCovector5 S) x (horizonNullGen5 x) v=0 := by
  let γ := fun t : ℝ => x+t • basisVec5 0
  have hγ0 : γ 0=x := by simp [γ]
  have hγ : HasDerivAt γ (horizonNullGen5 x) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const (basisVec5 0)
    rw [one_smul] at h
    exact h.const_add x
  have hproj (t : ℝ) : proj4 (γ t)=proj4 x := by
    unfold γ
    rw [←spatialProj45CLM_apply,map_add,map_smul,spatialProj45CLM_apply,spatialProj45CLM_apply]
    have h : proj4 (basisVec5 0)=0 := by ext i; fin_cases i <;> simp [basisVec5,EuclideanSpace.single,proj4]
    rw [h,smul_zero,add_zero]
  have hcv : DifferentiableAt ℝ (radialCovector5 S) (γ 0) := by
    rw [hγ0]
    exact (((radialCovector5_smooth S).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have h := (hcv.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (x:=γ 0) (c:=v))).comp_hasDerivAt 0 hγ
  have he : (fun t => radialCovector5 S (γ t) v)=fun _ => radialCovector5 S x v := by
    funext t
    have hm : γ t∈S.collarDomain5 := by change proj4 (γ t)∈S.U_shell; rw [hproj]; exact hx
    rw [radialCovector5_eval hm,radialCovector5_eval hx,hproj]
  change HasDerivAt (fun t => radialCovector5 S (γ t) v) _ 0 at h
  rw [he,hγ0] at h
  simpa [ContinuousLinearMap.comp_apply] using h.unique (hasDerivAt_const _ _)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
