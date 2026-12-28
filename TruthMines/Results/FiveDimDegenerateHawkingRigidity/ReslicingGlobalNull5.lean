/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRadialGeodesic5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing
namespace ReslicingOrbitChart

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}
    (B : ReslicingOrbitChart T)

lemma stationaryFlow_deriv_time (Ω₁ Ω₂ t : ℝ) (x v : Vec5) :
    fderiv ℝ (stationaryFlow5 Ω₁ Ω₂ t) x v 0=v 0 := by
  have hd : DifferentiableAt ℝ (stationaryFlow5 Ω₁ Ω₂ t) x :=
    ((stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  have h := (proj5CLM 0).hasFDerivAt.comp x hd.hasFDerivAt
  have he : ((proj5CLM 0 : Vec5→ℝ) ∘ stationaryFlow5 Ω₁ Ω₂ t)=fun y => y 0+t := by
    funext y
    change embed4_5 (y 0+t) (rotT2_4 (t*Ω₁) (t*Ω₂) (proj4 y)) 0=y 0+t
    exact embed4_5_zero _ _
  rw [he] at h
  exact DFunLike.congr_fun (h.unique ((proj5CLM 0).hasFDerivAt.add_const t)) v

lemma stationaryFlow_deriv_radial (Ω₁ Ω₂ t : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    fderiv ℝ (stationaryFlow5 Ω₁ Ω₂ t) x (S.radialDir5 x)=S.radialDir5 (stationaryFlow5 Ω₁ Ω₂ t x) := by
  let u := S.radialDir5 x
  let γ := fun s : ℝ => x+s • u
  have hγ : HasDerivAt γ u 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const u
    rw [one_smul] at h
    exact h.const_add x
  have hd : DifferentiableAt ℝ (stationaryFlow5 Ω₁ Ω₂ t) (γ 0) :=
    ((stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have h := hd.hasFDerivAt.comp_hasDerivAt 0 hγ
  have h0 : γ 0=x := by simp [γ]
  rw [h0] at h
  let y := stationaryFlow5 Ω₁ Ω₂ t x
  let u' := S.radialDir5 y
  have he : (fun s => stationaryFlow5 Ω₁ Ω₂ t (γ s))=fun s => y+s • u' := by
    funext s
    have hs := S.gradR4_rotT2_4 (t*Ω₁) (t*Ω₂) hx
    -- The flow is an affine map with spatial rotations.
    have hp : proj4 (γ s)=proj4 x+s • S.gradR4 (proj4 x) := by
      change proj4 (x+s • u)=_
      rw [←spatialProj45CLM_apply,map_add,map_smul,spatialProj45CLM_apply,spatialProj45CLM_apply]
      exact congr_arg (fun v => proj4 x+s • v) (proj4_embed4_5 _ _)
    have ht : γ s 0=x 0 := by simp [γ,u,CompactT2HorizonShell3.radialDir5]
    unfold stationaryFlow5
    rw [ht,hp,rotT2_4_linear_add,rotT2_4_linear_smul]
    have hpy : proj4 y=rotT2_4 (t*Ω₁) (t*Ω₂) (proj4 x) := proj4_embed4_5 _ _
    rw [←hs,←hpy]
    ext i; fin_cases i <;> simp [y,u',stationaryFlow5,CompactT2HorizonShell3.radialDir5,embed4_5,
      mkVec5,PiLp.add_apply,PiLp.smul_apply,proj4]
  change HasDerivAt (fun s => stationaryFlow5 Ω₁ Ω₂ t (γ s)) _ 0 at h
  rw [he] at h
  have hh := (hasDerivAt_id (0:ℝ)).smul_const u'
  rw [one_smul] at hh
  exact h.unique (hh.const_add y)

lemma source_radial_representation {x : Vec5} (hx : x∈B.source) :
    ∃ q∈S.crossSectionSet3, ∃ r∈Ioo (-B.ε) B.ε,
      x=stationaryFlow5 Ω₁ Ω₂ (x 0) (radialPath S q r) := by
  let p := stationaryQuotient5 Ω₁ Ω₂ x
  have hp : p∈B.spatialSource := B.quotient_source hx
  let q := retractSection S p
  let r := S.r_fn p
  refine ⟨q,retractSection_mem S hp.1,r,abs_lt.mp hp.2,?_⟩
  have he : radialRay S r q=p := S.retract_ray_eq p hp.1
  unfold radialPath
  rw [he]
  exact (stationaryQuotient5_inverse Ω₁ Ω₂ x).symm

lemma adaptedNullRadial (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈B.source) : quadForm5 (B.adaptedMetric x) (S.radialDir5 x)=0 := by
  obtain ⟨q,hq,r,hr,he⟩ := B.source_radial_representation hx
  let z := radialPath S q r
  let F := stationaryFlow5 Ω₁ Ω₂ (x 0)
  have hz : z∈B.source := B.radialPath_source hq hr
  have hF : DifferentiableAt ℝ F z :=
    ((stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have ha := B.adaptedStationaryIsometry D (x 0) hz
  have hb := bilinForm5_pullback hF B.adaptedMetric (S.radialDir5 z) (S.radialDir5 z)
  rw [ha,stationaryFlow_deriv_radial Ω₁ Ω₂ (x 0) hz.1,←he] at hb
  have he' : F z=x := he.symm
  rw [he'] at hb
  change quadForm5 (B.adaptedMetric z) (S.radialDir5 z)=quadForm5 (B.adaptedMetric x) (S.radialDir5 x) at hb
  rw [←hb,B.radialPath_direction hq hr]
  exact B.radialPath_null D hq hr

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
