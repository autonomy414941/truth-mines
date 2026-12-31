/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPeriodicCurvatureFlatnessBoost

/-!
# Signed regular extensions of the generator derivative of curvature
The exact rank-(1,3) boost allows at most four inverse radius
factors. Multiplying by the fourth signed radius gives a smooth
flat numerator, and the genuine repeated radial division removes
that factor on both punctured sides.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset Matrix
open scoped ContDiff Topology BigOperators

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian
namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

def boostLowerNumerator (Γ:E4→ℝ) (z:E) (i:I) : ℝ :=
  if i=0 then c.projectedCalibration Γ z else if i=1 then (z 1)^2 else z 1

def boostUpperNumerator (Γ:E4→ℝ) (z:E) (i:I) : ℝ :=
  if i=0 then (z 1)^2/c.projectedCalibration Γ z else if i=1 then 1 else z 1

def boostTensorNumerator (Γ:E4→ℝ) (z:E) (k:I) (j:Fin 3→I) : ℝ :=
  c.boostUpperNumerator Γ z k * ∏ t,c.boostLowerNumerator Γ z (j t)

lemma boostLowerNumerator_eq {Γ:E4→ℝ} {z:E} (hr:z 1≠0) (i:I) :
    c.boostLowerNumerator Γ z i=z 1*c.signedBoostScale Γ z i := by
  unfold boostLowerNumerator signedBoostScale
  split
  · field_simp
  · split <;> ring

lemma boostUpperNumerator_eq {Γ:E4→ℝ} {z:E} (hr:z 1≠0)
    (hG:c.projectedCalibration Γ z≠0) (i:I) :
    c.boostUpperNumerator Γ z i=z 1*(c.signedBoostScale Γ z i)⁻¹ := by
  unfold boostUpperNumerator signedBoostScale
  split
  · field_simp
  · split
    · field_simp
    · simp

def signedBoostTensorScale (Γ:E4→ℝ) (z:E) (k:I) (j:Fin 3→I) : ℝ :=
  (c.signedBoostScale Γ z k)⁻¹ * ∏ t,c.signedBoostScale Γ z (j t)

lemma boostTensorNumerator_eq {Γ:E4→ℝ} {z:E} (hr:z 1≠0)
    (hG:c.projectedCalibration Γ z≠0) (k:I) (j:Fin 3→I) :
    c.boostTensorNumerator Γ z k j=(z 1)^4*c.signedBoostTensorScale Γ z k j := by
  simp only [boostTensorNumerator,signedBoostTensorScale,c.boostUpperNumerator_eq hr hG,
    c.boostLowerNumerator_eq hr,Fin.prod_univ_three]
  ring

lemma boostTensorNumerator_smooth {Γ:E4→ℝ} {W:Set E}
    (hG:ContDiffOn ℝ ∞ (c.projectedCalibration Γ) W)
    (hGn:∀ z∈W,c.projectedCalibration Γ z≠0) (k:I) (j:Fin 3→I) :
    ContDiffOn ℝ ∞ (fun z=>c.boostTensorNumerator Γ z k j) W := by
  have hr:ContDiffOn ℝ ∞ (fun z:E=>z 1) W :=
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.contDiffOn
  have hl (i:I):ContDiffOn ℝ ∞ (fun z=>c.boostLowerNumerator Γ z i) W := by
    by_cases h0:i=0
    · simpa [boostLowerNumerator,h0] using hG
    · by_cases h1:i=1
      · simpa [boostLowerNumerator,h0,h1] using hr.pow 2
      · simpa [boostLowerNumerator,h0,h1] using hr
  have hu (i:I):ContDiffOn ℝ ∞ (fun z=>c.boostUpperNumerator Γ z i) W := by
    by_cases h0:i=0
    · rw [show (fun z=>c.boostUpperNumerator Γ z i) =
        (fun z:E=>z 1 ^ 2) / c.projectedCalibration Γ by funext z; simp [boostUpperNumerator,h0]]
      exact (hr.pow 2).div hG hGn
    · by_cases h1:i=1
      · simpa only [boostUpperNumerator,ite_eq_right h0,ite_eq_left h1] using
          (contDiffOn_const : ContDiffOn ℝ ∞ (fun _:E=>(1:ℝ)) W)
      · simpa [boostUpperNumerator,h0,h1] using hr
  unfold boostTensorNumerator
  simp only [Fin.prod_univ_three]
  exact (hu k).mul (((hl (j 0)).mul (hl (j 1))).mul (hl (j 2)))

lemma signedBoostTensorScale_smooth {Γ:E4→ℝ} {W:Set E}
    (hG:ContDiffOn ℝ ∞ (c.projectedCalibration Γ) W)
    (hGn:∀ z∈W,c.projectedCalibration Γ z≠0) (hrn:∀ z∈W,z 1≠0) (k:I) (j:Fin 3→I) :
    ContDiffOn ℝ ∞ (fun z=>c.signedBoostTensorScale Γ z k j) W := by
  have hr:ContDiffOn ℝ ∞ (fun z:E=>z 1) W :=
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.contDiffOn
  have hs (i:I):ContDiffOn ℝ ∞ (fun z=>c.signedBoostScale Γ z i) W := by
    by_cases h0:i=0
    · rw [show (fun z=>c.signedBoostScale Γ z i) =
        c.projectedCalibration Γ / (fun z:E=>z 1) by funext z; simp [signedBoostScale,h0]]
      exact hG.div hr hrn
    · by_cases h1:i=1
      · simpa [signedBoostScale,h0,h1] using hr
      · simpa only [signedBoostScale,ite_eq_right h0,ite_eq_right h1] using
          (contDiffOn_const : ContDiffOn ℝ ∞ (fun _:E=>(1:ℝ)) W)
  unfold signedBoostTensorScale
  simp only [Fin.prod_univ_three]
  exact ((hs k).inv (fun z hz=>c.signedBoostScale_ne_zero (hGn z hz) (hrn z hz) k)).mul
    (((hs (j 0)).mul (hs (j 1))).mul (hs (j 2)))

lemma signedBoostTensorScale_translate (Γ:E4→ℝ) (t:ℝ) (z:E) (k:I) (j:Fin 3→I) :
    c.signedBoostTensorScale Γ (HorizonShell4.vTranslationFlow t z) k j =
      c.signedBoostTensorScale Γ z k j := by
  have hr:HorizonShell4.vTranslationFlow t z 1=z 1:=rfl
  simp [signedBoostTensorScale,signedBoostScale,c.projectedCalibration_translate,hr]

lemma signedBoostTensorScale_D0 {Γ:E4→ℝ} {z:E} (k:I) (j:Fin 3→I)
    (h: DifferentiableAt ℝ (fun z=>c.signedBoostTensorScale Γ z k j) z) :
    D 0 (fun z=>c.signedBoostTensorScale Γ z k j) z=0 := by
  let T:E→I→(Fin 3→I)→ℝ:=fun z _ _=>c.signedBoostTensorScale Γ z k j
  have hd:=ordinaryGeneratorDerivative_hasDerivAt (T:=T) (k:=k) (i:=j) h
  have he:(fun t:ℝ=>T (HorizonShell4.vTranslationFlow t z) k j)=
      (fun _=>c.signedBoostTensorScale Γ z k j):=
    funext fun t=>c.signedBoostTensorScale_translate Γ t z k j
  rw [he] at hd
  exact hd.unique (hasDerivAt_const (x:=0) _)

def regularGeneratorCurvature (Γ:E4→ℝ) (g:MetricField) (B:E→Matrix I I ℝ)
    (k:I) (j:Fin 3→I) : E→ℝ :=
  radialDivision^[4] (fun z=>D 0 (fun y=>c.affineFrameRiemann g (B y) y k j) z *
    c.boostTensorNumerator Γ z k j)

/-- The regularized field extends the actual generator derivative of
mixed curvature in the signed boosted frame across the horizon. -/
theorem regularGeneratorCurvature_spec {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k₀:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k₀ δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {B:E→Matrix I I ℝ} (hT:∀ k j,AllGeneratorFlat (radialCylinder U R)
      (fun z=>c.affineFrameRiemann g (B z) z k j)) (k:I) (j:Fin 3→I) :
    AllRadialFlat (radialCylinder U R) (c.regularGeneratorCurvature Γ g B k j) ∧
      ∀ z∈radialCylinder U R,z 1≠0→c.regularGeneratorCurvature Γ g B k j z=
        ordinaryGeneratorDerivative
          (fun y=>c.affineFrameRiemann g (B y*c.calibratedBoost Γ y) y) z k j := by
  let W:=radialCylinder U R
  have hW:IsOpen W:=radialCylinder_open hU R
  let f:E→ℝ:=fun z=>c.affineFrameRiemann g (B z) z k j
  have hf:AllGeneratorFlat W f:=hT k j
  have hG:ContDiffOn ℝ ∞ (c.projectedCalibration Γ) W:=(c.projectedCalibration_smooth hg.smooth_Γ).mono hsub
  have hGn:∀ z∈W,c.projectedCalibration Γ z≠0:=fun z hz=>(c.projectedCalibration_pos hg (hsub hz)).ne'
  let N:E→ℝ:=fun z=>D 0 f z*c.boostTensorNumerator Γ z k j
  have hN:AllRadialFlat W N:=(hf.D0_radialFlat hW).mul_smooth hW
    (c.boostTensorNumerator_smooth hG hGn k j)
  refine ⟨hN.iterate_radialDivision hU 4,?_⟩
  intro z hz hr
  let W':Set E:=W∩{y|y 1≠0}
  have hW':IsOpen W':=hW.inter (isOpen_ne_fun (continuous_apply (1:I)) continuous_const)
  have hz':z∈W':=⟨hz,hr⟩
  let A:E→ℝ:=fun z=>c.signedBoostTensorScale Γ z k j
  have hA:ContDiffOn ℝ ∞ A W':=c.signedBoostTensorScale_smooth (hG.mono inter_subset_left)
    (fun y hy=>hGn y hy.1) (fun y hy=>hy.2) k j
  have hdA: DifferentiableAt ℝ A z:=(hA.contDiffAt (hW'.mem_nhds hz')).differentiableAt (by simp)
  have hdf: DifferentiableAt ℝ f z:=(((allGeneratorFlat_iff hW).mp hf).1.contDiffAt
    (hW.mem_nhds hz)).differentiableAt (by simp)
  have heq:(fun y=>c.affineFrameRiemann g (B y*c.calibratedBoost Γ y) y k j)=ᶠ[𝓝 z]
      (fun y=>A y*f y):=by
    filter_upwards [hW'.mem_nhds hz'] with y hy
    exact c.affineFrameRiemann_signedBoost g Γ (B y) y (hGn y hy.1) hy.2 k j
  have hD : D 0 (fun y=>A y*f y) z=A z*D 0 f z := by
    unfold D Coordinate.partialAlong
    change fderiv ℝ (A*f) z (e 0)=_
    rw [fderiv_mul hdA hdf]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    have hzero:fderiv ℝ A z (e 0)=0:=c.signedBoostTensorScale_D0 k j hdA
    rw [hzero]
    ring
  rw [ordinaryGeneratorDerivative,D_congr_nhds heq 0,hD]
  have hp:=hN.factor_power hU 4 hz
  change N z=(z 1)^4*c.regularGeneratorCurvature Γ g B k j z at hp
  unfold N at hp
  rw [c.boostTensorNumerator_eq hr (hGn z hz)] at hp
  apply (mul_left_cancel₀ (pow_ne_zero 4 hr))
  rw [←hp]
  ring

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
