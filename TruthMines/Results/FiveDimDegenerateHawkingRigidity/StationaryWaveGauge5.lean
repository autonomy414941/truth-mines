/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryWaveFields5

@[expose] public noncomputable section

open Filter Finset Set Function Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- The original null field in the stationary chart; its Killing
equation is the desired conclusion rather than an input. -/
def stationaryChartNullGen5 (Ω₁ Ω₂ : ℝ) (x : Vec5) : Vec5 :=
  horizonNullGen5 x-torusLinGen5 Ω₁ Ω₂ x

lemma stationaryChart5_push_time (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x (horizonNullGen5 x)=stationaryGen5 Ω₁ Ω₂ (stationaryChart5 Ω₁ Ω₂ x) := by
  have hγ : HasDerivAt (fun t : ℝ=>x+t • basisVec5 0) (horizonNullGen5 x) 0 := by
    simpa [horizonNullGen5] using (((hasDerivAt_id (0:ℝ)).smul_const (basisVec5 0)).const_add x)
  have h := ((stationaryChart5_smooth Ω₁ Ω₂).differentiable (by simp) (x+(0:ℝ) • basisVec5 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  simp only [zero_smul,add_zero] at h
  change HasDerivAt (fun t=>stationaryChart5 Ω₁ Ω₂ (x+t • basisVec5 0)) _ 0 at h
  rw [funext (fun t => stationaryChart5_translation Ω₁ Ω₂ t x)] at h
  exact h.unique (stationaryFlow5_deriv_vector Ω₁ Ω₂ (stationaryChart5 Ω₁ Ω₂ x))

lemma stationaryChart5_rot (Ω₁ Ω₂ a b : ℝ) (x : Vec5) :
    stationaryChart5 Ω₁ Ω₂ (rotT2_5 a b x)=rotT2_5 a b (stationaryChart5 Ω₁ Ω₂ x) := by
  unfold stationaryChart5 rotT2_5
  simp only [proj4_embed4_5,embed4_5_zero,←rotT2_4_add]
  rw [add_comm (x 0*Ω₁),add_comm (x 0*Ω₂)]

lemma stationaryChart5_push_torus (Ω₁ Ω₂ a b : ℝ) (x : Vec5) :
    fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x (torusLinGen5 a b x)=
      torusLinGen5 a b (stationaryChart5 Ω₁ Ω₂ x) := by
  have hpath (q : Vec5) : HasDerivAt (fun t=>torusLinFlow5 a b t q) (torusLinGen5 a b q) 0 :=
    hasDerivAt_vec5_of_coords fun i=>hasDerivAt_torusLinFlow5_zero a b q i
  have hz : torusLinFlow5 a b 0 x=x := by simp [torusLinFlow5,rotT2_5_zero]
  have hd : DifferentiableAt ℝ (stationaryChart5 Ω₁ Ω₂) (torusLinFlow5 a b 0 x) :=
    (stationaryChart5_smooth Ω₁ Ω₂).differentiable (by simp) _
  have h := hd.hasFDerivAt.comp_hasDerivAt 0 (hpath x)
  rw [hz] at h
  have he : (fun t=>stationaryChart5 Ω₁ Ω₂ (torusLinFlow5 a b t x))=
      fun t=>torusLinFlow5 a b t (stationaryChart5 Ω₁ Ω₂ x) :=
    funext fun t=>stationaryChart5_rot Ω₁ Ω₂ _ _ x
  change HasDerivAt (fun t=>stationaryChart5 Ω₁ Ω₂ (torusLinFlow5 a b t x)) _ 0 at h
  rw [he] at h
  exact h.unique (hpath _)

lemma stationaryChart5_push_null (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x (stationaryChartNullGen5 Ω₁ Ω₂ x)=
      horizonNullGen5 (stationaryChart5 Ω₁ Ω₂ x) := by
  unfold stationaryChartNullGen5
  rw [map_sub,stationaryChart5_push_time,stationaryChart5_push_torus]
  unfold stationaryGen5 torusLinGen5
  abel

lemma stationaryChart5_radial_path (S : CompactT2HorizonShell3) (Ω₁ Ω₂ : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) (t : ℝ) :
    stationaryChart5 Ω₁ Ω₂ (x+t • S.radialDir5 x)=
      stationaryChart5 Ω₁ Ω₂ x+t • S.radialDir5 (stationaryChart5 Ω₁ Ω₂ x) := by
  have h0 : (x+t • S.radialDir5 x) 0=x 0 := by simp [CompactT2HorizonShell3.radialDir5]
  have hproj : proj4 (x+t • S.radialDir5 x)=proj4 x+t • S.gradR4 (proj4 x) := by
    rw [←spatialProj45CLM_apply,map_add,map_smul,spatialProj45CLM_apply,spatialProj45CLM_apply]
    simp [CompactT2HorizonShell3.radialDir5]
  unfold stationaryChart5
  rw [h0,hproj,rotT2_4_linear_add,rotT2_4_linear_smul]
  have hg : S.gradR4 (proj4 (embed4_5 (x 0) (rotT2_4 (x 0*Ω₁) (x 0*Ω₂) (proj4 x))))=
    rotT2_4 (x 0*Ω₁) (x 0*Ω₂) (S.gradR4 (proj4 x)) := by
    rw [proj4_embed4_5,S.gradR4_rotT2_4 _ _ hx]
  unfold CompactT2HorizonShell3.radialDir5
  rw [hg]
  ext i; fin_cases i <;> simp [embed4_5,mkVec5]

lemma stationaryChart5_push_radial (S : CompactT2HorizonShell3) (Ω₁ Ω₂ : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x (S.radialDir5 x)=
      S.radialDir5 (stationaryChart5 Ω₁ Ω₂ x) := by
  have hγ : HasDerivAt (fun t : ℝ=>x+t • S.radialDir5 x) (S.radialDir5 x) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (S.radialDir5 x)).const_add x)
  have h := ((stationaryChart5_smooth Ω₁ Ω₂).differentiable (by simp) (x+(0:ℝ) • S.radialDir5 x)).hasFDerivAt.comp_hasDerivAt 0 hγ
  simp only [zero_smul,add_zero] at h
  change HasDerivAt (fun t=>stationaryChart5 Ω₁ Ω₂ (x+t • S.radialDir5 x)) _ 0 at h
  rw [funext (stationaryChart5_radial_path S Ω₁ Ω₂ hx)] at h
  exact h.unique (by simpa using (((hasDerivAt_id (0:ℝ)).smul_const (S.radialDir5
    (stationaryChart5 Ω₁ Ω₂ x))).const_add (stationaryChart5 Ω₁ Ω₂ x)))

lemma stationaryChart5_time_derivative (Ω₁ Ω₂ : ℝ) (x v : Vec5) :
    fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x v 0=v 0 := by
  have h := DFunLike.congr_fun ((proj5CLM 0).hasFDerivAt.comp x
    ((stationaryChart5_smooth Ω₁ Ω₂).differentiable (by simp) x).hasFDerivAt).fderiv v
  change fderiv ℝ (fun z=>proj5CLM 0 (stationaryChart5 Ω₁ Ω₂ z)) x v=
    fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x v 0 at h
  have he : (fun z=>proj5CLM 0 (stationaryChart5 Ω₁ Ω₂ z))=proj5CLM 0 := rfl
  rw [he,ContinuousLinearMap.fderiv] at h
  exact h.symm

/-- Affine Gaussian-null gauge survives the actual stationary chart.
It is essential that the radial field and time covector were verified
as true differentials of the chart. -/
lemma stationaryChartMetric5_gaussian_null
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.collarDomain5) (v : Vec5) :
    bilinForm5 (stationaryChartMetric5 Ω₁ Ω₂ g x) (S.radialDir5 x) v=v 0 := by
  unfold stationaryChartMetric5
  rw [bilinForm5_pullback ((stationaryChart5_smooth Ω₁ Ω₂).differentiable (by simp) x),
    stationaryChart5_push_radial S Ω₁ Ω₂ hx,
    D.gaussian_null_gauge _ (stationaryChart5_maps S Ω₁ Ω₂ hx),
    stationaryChart5_time_derivative]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
