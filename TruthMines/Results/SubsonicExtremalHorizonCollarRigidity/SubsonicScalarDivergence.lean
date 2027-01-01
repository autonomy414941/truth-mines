/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicKillingDensity
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeScalarDivergence5

/-!
# The literal normalized scalar wave in fixed density

Transport the actual scalar-divergence identity through the
coordinate norm equivalence, then divide by the positive
radial-radial inverse coefficient. The fixed section density
differs from the spacetime density by an explicit first-order
derivative of their density ratio; no second-order remainder is
introduced.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

def coordinateScalarWave (G:MetricField) (f:E→ℝ) (z:E) : ℝ :=
  ∑ i:I,∑ j:I,(G z)⁻¹ i j*
    (D i (D j f) z-∑ k:I,Coordinate.christoffel D G z k i j*D k f z)

lemma coordinateDensity_smooth {U:Set E} {G:MetricField}
    (hG:∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (hd:∀ z∈U,(G z).det≠0) :
    ContDiffOn ℝ ∞ (cylMetricDensity G) U := by
  unfold cylMetricDensity
  exact (Coordinate.smooth_det hG |>.abs fun z hz=>hd z hz).sqrt
    (fun z hz=>abs_ne_zero.mpr (hd z hz))

/-- The actual coordinate scalar wave is the true metric-density
divergence of its inverse-metric flux. -/
theorem coordinateScalarWave_divergence {U:Set E} (hU:IsOpen U)
    {G:MetricField} (hG:∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (hs:∀ z∈U,(G z).IsSymm) (hd:∀ z∈U,(G z).det≠0)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f U) {z:E} (hz:z∈U) :
    coordinateScalarWave G f z=cylDivergenceOperator (cylMetricDensity G) (fun y=>(G y)⁻¹) f z := by
  let V:=euclideanCoordinates5 ⁻¹' U
  let x:=euclideanCoordinates5.symm z
  let g:=G∘euclideanCoordinates5
  let u:=f∘euclideanCoordinates5
  let ρ:=cylMetricDensity G
  let M:=fun y=>(G y)⁻¹
  have hx:x∈V:=by change euclideanCoordinates5 x∈U;simpa [x] using hz
  have hV:IsOpen V:=hU.preimage euclideanCoordinates5.continuous
  have he:euclideanCoordinates5 x=z:=ContinuousLinearEquiv.apply_symm_apply _ _
  have hg (i j:I):ContDiffOn ℝ ∞ (fun y=>g y i j) V :=
    (hG i j).comp euclideanCoordinates5.contDiff.contDiffOn (fun _ b=>b)
  have hu:ContDiffOn ℝ ∞ u V:= hf.comp euclideanCoordinates5.contDiff.contDiffOn (fun _ b=>b)
  have hsd (y:Vec5) (hy:y∈V):(g y).IsSymm:=hs _ hy
  have hdd (y:Vec5) (hy:y∈V):(g y).det≠0:=hd _ hy
  have h:=nativeScalarWave_divergence5 hV hg hu hsd hdd hx
  have hpartial (q:E→ℝ) (hq:ContDiffOn ℝ ∞ q U) (i:I) {y:Vec5} (hy:y∈V) :
      pderiv5 i (q∘euclideanCoordinates5) y=D i q (euclideanCoordinates5 y) :=
    pderiv5_comp_euclideanCoordinates5
      (((hq.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))) i
  have hΓ (a i j:I):christoffel5 g x a i j=Coordinate.christoffel D G z a i j := by
    unfold christoffel5 Coordinate.christoffel
    simp_rw [show g x=G z from congrArg G he,show ∀ i j:I,(fun y=>g y i j)=(fun y=>G y i j)∘euclideanCoordinates5 from fun _ _=>rfl,
      hpartial _ (hG _ _) _ hx,he]
  have hsecond (i j:I):pderiv5 i (pderiv5 j u) x=D i (D j f) z := by
    have heq:pderiv5 j u=ᶠ[𝓝 x] D j f∘euclideanCoordinates5 := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact hpartial f hf j hy
    rw [pderiv5_congr_nhds heq i,hpartial (D j f) (D_smooth hU hf j) i hx,he]
  have hw:nativeScalarWave5 g u x=coordinateScalarWave G f z := by
    have hfirst (i:I):pderiv5 i u x=D i f z := by
      change pderiv5 i (f∘euclideanCoordinates5) x=_
      rw [hpartial f hf i hx,he]
    unfold nativeScalarWave5 coordinateScalarWave
    simp only [hΓ,hsecond,show g x=G z from congrArg G he,hfirst]
  have hρ:nativeMetricDensity5 g x=ρ z:=by unfold nativeMetricDensity5 ρ cylMetricDensity; rw [show g x=G z from congrArg G he]
  have hM (i j:I):ContDiffOn ℝ ∞ (fun y=>M y i j) U:=Coordinate.smooth_inv hG hd i j
  have hρs:=coordinateDensity_smooth hG hd
  have hflux (i:I):ContDiffOn ℝ ∞ (fun y=>ρ y*cylFlux M f y i) U :=
    hρs.mul (cylFlux_smooth hU hM hf i)
  have hphi (i:I): pderiv5 i (fun y=>nativeScalarFlux5 g u y i) x=
      D i (fun y=>ρ y*cylFlux M f y i) z := by
    have heq:(fun y=>nativeScalarFlux5 g u y i)=ᶠ[𝓝 x]
        (fun y=>ρ y*cylFlux M f y i)∘euclideanCoordinates5 := by
      filter_upwards [hV.mem_nhds hx] with y hy
      have hfirst (j:I):pderiv5 j u y=D j f (euclideanCoordinates5 y) := hpartial f hf j hy
      change nativeMetricDensity5 g y*(∑ j:I,(g y)⁻¹ i j*pderiv5 j u y)=
        ρ (euclideanCoordinates5 y)*∑ j:I,M (euclideanCoordinates5 y) i j*D j f (euclideanCoordinates5 y)
      simp only [hfirst]
      rfl
    rw [pderiv5_congr_nhds heq i,hpartial _ (hflux i) i hx,he]
  rw [hw,hρ] at h
  simp_rw [hphi] at h
  have hpos:∀ y∈U,0<ρ y:=fun y hy=>Real.sqrt_pos.mpr (abs_pos.mpr (hd y hy))
  have hdiv:=cylDiv_eq hU hρs hpos (cylFlux_smooth hU hM hf) hz
  unfold cylDivergenceOperator
  rw [hdiv]
  change coordinateScalarWave G f z= (ρ z)⁻¹*(∑ i:I,D i (fun y=>ρ y*cylFlux M f y i) z)
  rw [←h,←mul_assoc,inv_mul_cancel₀ (hpos z hz).ne',one_mul]

/-- Normalization by the actual inverse radial coefficient and
replacement by any fixed positive smooth density retain only a
first-order term. -/
theorem normalizedCoordinateScalarWave {U:Set E} (hU:IsOpen U)
    {G:MetricField} (hG:∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (hs:∀ z∈U,(G z).IsSymm) (hd:∀ z∈U,(G z).det≠0)
    (hc:∀ z∈U,0<(G z)⁻¹ 1 1)
    {μ:E→ℝ} (hμ:ContDiffOn ℝ ∞ μ U) (hμp:∀ z∈U,0<μ z)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f U) {z:E} (hz:z∈U) :
    let M:=fun y=>(G y)⁻¹
    let c:=fun y=>M y 1 1
    let ρ:=cylMetricDensity G
    let J:=fun y=>(c y)⁻¹ • M y
    coordinateScalarWave G f z/c z=
      cylDivergenceOperator μ J f z+
      cylDirection (cylFlux J f) (fun y=>Real.log (ρ y*c y/μ y)) z := by
  intro M c ρ J
  have hM (i j:I):ContDiffOn ℝ ∞ (fun y=>M y i j) U:=Coordinate.smooth_inv hG hd i j
  have hcs:ContDiffOn ℝ ∞ c U:=hM 1 1
  have hJ (i j:I):ContDiffOn ℝ ∞ (fun y=>J y i j) U :=
    (hcs.inv (fun y hy=>(hc y hy).ne')).mul (hM i j)
  have hρs:ContDiffOn ℝ ∞ ρ U:=coordinateDensity_smooth hG hd
  have hρp (y:E) (hy:y∈U):0<ρ y:=Real.sqrt_pos.mpr (abs_pos.mpr (hd y hy))
  have hflux (y:E) (hy:y∈U):cylFlux M f y=c y • cylFlux J f y := by
    funext i
    unfold cylFlux J
    simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _=>by
      rw [←mul_assoc (c y),←mul_assoc (c y),mul_inv_cancel₀ (hc y hy).ne',one_mul]
  have h:=coordinateScalarWave_divergence hU hG hs hd hf hz
  change coordinateScalarWave G f z=cylDiv ρ (cylFlux M f) z at h
  rw [cylDiv_congr hU hflux hz,
    cylDiv_smul hU (cylFlux_smooth hU hJ hf) hcs hz] at h
  have hlog:∀ y∈U,Real.log (ρ y*c y/μ y)=Real.log (ρ y)+Real.log (c y)-Real.log (μ y):=by
    intro y hy
    rw [Real.log_div (mul_ne_zero (hρp y hy).ne' (hc y hy).ne') (hμp y hy).ne',
      Real.log_mul (hρp y hy).ne' (hc y hy).ne']
  have hdir (i:I):D i (fun y=>Real.log (c y)) z=(c z)⁻¹*D i c z := by
    unfold D Coordinate.partialAlong
    rw [(((hcs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.log
      (hc z hz).ne').fderiv]
    rfl
  have hlogD:cylDirection (cylFlux J f) (fun y=>Real.log (ρ y*c y/μ y)) z=
      cylDirection (cylFlux J f) (fun y=>Real.log (ρ y)) z+
      (c z)⁻¹*cylDirection (cylFlux J f) c z-
      cylDirection (cylFlux J f) (fun y=>Real.log (μ y)) z := by
    have heq:(fun y=>Real.log (ρ y*c y/μ y))=ᶠ[𝓝 z]
      (fun y=>Real.log (ρ y)+Real.log (c y)-Real.log (μ y)) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact hlog y hy
    have hD (i:I):D i (fun y=>Real.log (ρ y*c y/μ y)) z=
        D i (fun y=>Real.log (ρ y)+Real.log (c y)-Real.log (μ y)) z:=D_congr_nhds heq i
    have hEq:cylDirection (cylFlux J f) (fun y=>Real.log (ρ y*c y/μ y)) z=
        cylDirection (cylFlux J f) (fun y=>Real.log (ρ y)+Real.log (c y)-Real.log (μ y)) z := by
      unfold cylDirection
      exact Finset.sum_congr rfl fun i _=>by rw [hD]
    rw [hEq,cylDirection_sub hU
      ((hρs.log (fun y hy=>(hρp y hy).ne')).add (hcs.log (fun y hy=>(hc y hy).ne')))
      (hμ.log (fun y hy=>(hμp y hy).ne')) hz,
      cylDirection_add hU (hρs.log (fun y hy=>(hρp y hy).ne')) (hcs.log (fun y hy=>(hc y hy).ne')) hz]
    congr 1
    congr 1
    unfold cylDirection
    simp_rw [hdir,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>by ring

  rw [h,hlogD]
  unfold cylDivergenceOperator cylDiv
  have hcz:c z≠0:=(hc z hz).ne'
  field_simp [hcz] <;> ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
