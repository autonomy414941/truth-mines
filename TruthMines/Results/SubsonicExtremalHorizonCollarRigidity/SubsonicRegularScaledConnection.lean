/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScaledBracket
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualFrameGram
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRegularCoefficientJets
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFrameMetricKoszul

/-!
# Smooth connection coefficients in the calibrated moving frame

The genuine scaled frame has constant brackets but is singular
in affine coordinates at the horizon. Its Gram is a smooth
nondegenerate matrix. The metric Koszul identity expresses all
its connection coefficients using the regular scaled derivatives,
the actual Gram, and the constant brackets. The resulting finite
matrix expression extends smoothly across the horizon with all
generator jets vanishing there.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S:HorizonShell4} (c:NormalChart4 S)

lemma scaledFrameMatrix_det_ne_zero {Γ:E4→ℝ} {z:E}
    (hr:z 1≠0) (hΓ:c.chartCalibration Γ z≠0) :
    (c.scaledFrameMatrix Γ z).det≠0 := by
  let M:=c.scaledFrameMatrix Γ z
  let N:Matrix I I ℝ:=fun a i=>c.scaledCoordinateComponents Γ z (e i) a
  have hMN:M*N=1 := by
    ext i j
    have he:=congrFun (c.scaledCoordinateComponents_reconstruct Γ hr hΓ (e j)) i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    change (∑ k:I,c.chartScaledFrame Γ z k i*c.scaledCoordinateComponents Γ z (e j) k)=_
    rw [show (∑ k:I,c.chartScaledFrame Γ z k i*c.scaledCoordinateComponents Γ z (e j) k)=
      ∑ k:I,c.scaledCoordinateComponents Γ z (e j) k*c.chartScaledFrame Γ z k i from
        Finset.sum_congr rfl fun k _=>mul_comm _ _,he]
    simp [e,Matrix.one_apply,Pi.single_apply,eq_comm]
  have h:=congrArg Matrix.det hMN
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact left_ne_zero_of_mul (by rw [h];norm_num)

lemma scaledFrameMatrix_smooth {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hsub:radialCylinder U R⊆c.spacetimeDomain) (hU:IsOpen U)
    (a i:I) :
    ContDiffOn ℝ ∞ (fun z=>c.scaledFrameMatrix Γ z a i) (radialCylinder U R∩{z:E|z 1≠0}) := by
  let W:=radialCylinder U R
  let V:=W∩{z:E|z 1≠0}
  have ho:=radialCylinder_open hU R
  have hG:ContDiffOn ℝ ∞ (c.chartCalibration Γ) W:=c.chartCalibration_smooth hg.smooth_Γ hsub
  have hGV:=hG.mono (show V⊆W from inter_subset_left)
  have hr:ContDiffOn ℝ ∞ (fun z:E=>z 1) V:=
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.contDiffOn
  change ContDiffOn ℝ ∞ (fun z=>c.chartScaledFrame Γ z i a) V
  by_cases hi:i=0
  · subst i
    simp only [chartScaledFrame,if_true,Pi.smul_apply,smul_eq_mul]
    exact (hGV.div hr (fun _ hy=>hy.2)).mul contDiffOn_const
  · by_cases hj:i=1
    · subst i
      simp only [chartScaledFrame,hi,if_false,if_true,Pi.smul_apply,smul_eq_mul]
      exact hr.neg.mul contDiffOn_const
    · simp only [chartScaledFrame,hi,hj,if_false,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact contDiffOn_const.add (((hr.div hGV (fun z hz=>(c.chartCalibration_pos hg hsub hz.1).ne')).mul
        ((D_smooth ho hG i).mono inter_subset_left)).mul contDiffOn_const)

lemma scaledFrame_bracket_components {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i j:I) :
    frameComponents (c.scaledFrameMatrix Γ)
      (cylBracket (frameColumn (c.scaledFrameMatrix Γ) i)
        (frameColumn (c.scaledFrameMatrix Γ) j)) z=scaledStructure i j := by
  have h:=c.chartScaledFrame_bracket hg hU hsub hz hr i j
  change (c.scaledFrameMatrix Γ z)⁻¹ *ᵥ
    cylBracket (fun y=>c.chartScaledFrame Γ y i) (fun y=>c.chartScaledFrame Γ y j) z=_
  rw [h]
  have he:(∑ l:I,scaledStructure i j l • c.chartScaledFrame Γ z l)=
      c.scaledFrameMatrix Γ z *ᵥ scaledStructure i j := by
    funext a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,scaledFrameMatrix]
    exact Finset.sum_congr rfl fun l _=>mul_comm _ _
  rw [he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (c.scaledFrameMatrix_det_ne_zero hr (c.chartCalibration_pos hg hsub hz).ne')),
    Matrix.one_mulVec]

def regularScaledConnection (g:MetricField) (Γ:E4→ℝ) (i:I) (z:E) : Matrix I I ℝ :=
  (c.chartScaledBlock g Γ z)⁻¹*frameKoszulLower (c.chartScaledBlock g Γ)
    (fun j z a b=>c.regularScaledDerivative Γ j (fun y=>c.chartScaledBlock g Γ y a b) z)
    (fun a b _=>scaledStructure a b) i z

/-- The smooth matrix expression is the full true Levi-Civita
connection in the singular scaled frame at every nonzero radius. -/
theorem regularScaledConnection_eq {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i:I) :
    directionalMovingConnection (c.metric g) (c.scaledFrameMatrix Γ) i z=
      c.regularScaledConnection g Γ i z := by
  let W:=radialCylinder U R
  let V:=W∩{z:E|z 1≠0}
  let F:=c.scaledFrameMatrix Γ
  let G:=c.chartScaledBlock g Γ
  let g0:=c.metric g
  have ho:=radialCylinder_open hU R
  have hVo:IsOpen V:=ho.inter (isOpen_ne.preimage
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)
  have hzV:z∈V:=⟨hz,hr⟩
  have hF:∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) V :=
    c.scaledFrameMatrix_smooth hg hsub hU
  have hG (y:E)(hy:y∈V):movingGram g0 F y=G y :=
    c.scaledFrameMatrix_gram hg hU hsub hy.1 hy.2
  have hdetF:∀ y∈V,(F y).det≠0:=fun y hy=>
    c.scaledFrameMatrix_det_ne_zero hy.2 (c.chartCalibration_pos hg hsub hy.1).ne'
  have hgg:∀ a b,ContDiffOn ℝ ∞ (fun y=>g0 y a b) V:=fun a b=>
    (c.metric_smooth hg.toGaussianNullVacuumData4 a b).mono fun _ hy=>hsub hy.1
  have he:=directionalMovingConnection_koszul hVo hgg
    (fun y hy=>c.metric_symmetric hg.toGaussianNullVacuumData4 (hsub hy.1))
    (fun y hy=>c.metric_det_ne_zero hg.toGaussianNullVacuumData4 (hsub hy.1))
    hF hdetF hzV i
  have hEder (j a b:I):matrixDirection (frameColumn F j) (movingGram g0 F) z a b=
      c.regularScaledDerivative Γ j (fun y=>G y a b) z := by
    rw [c.regularScaledDerivative_eq hU (c.chartScaledBlock_allGeneratorFlat hg hΩ hU hsub a b) hz hr]
    unfold matrixDirection cylDirection
    apply Finset.sum_congr rfl
    intro l _
    have hh:(fun y=>movingGram g0 F y a b)=ᶠ[𝓝 z] (fun y=>G y a b) := by
      filter_upwards [hVo.mem_nhds hzV] with y hy
      rw [hG y hy]
    rw [D_congr_nhds hh]
    rfl
  have hbr (a b:I):frameComponents F (cylBracket (frameColumn F a) (frameColumn F b)) z=
      scaledStructure a b:=c.scaledFrame_bracket_components hg hU hsub hz hr a b
  rw [he,hG z hzV]
  unfold regularScaledConnection
  congr 1
  unfold frameKoszulLower
  ext a b
  simp only [hEder,hbr,hG z hzV]
  rfl

/-- No singular affine coordinate coefficient is needed to bound
the connection or its first two scaled derivatives. -/
theorem regularScaledConnection_allGeneratorFlat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (i a b:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.regularScaledConnection g Γ i z a b) := by
  let W:=radialCylinder U R
  have ho:=radialCylinder_open hU R
  have hG:=c.chartScaledBlock_allGeneratorFlat hg hΩ hU hsub
  have hdet:∀ y∈W,(c.chartScaledBlock g Γ y).det≠0:=fun y hy=>
    (c.chartScaledBlock_det_neg hg hsub hy).ne
  have hI:=allGeneratorFlat_matrix_inverse ho hG hdet
  have hD (j a b:I):AllGeneratorFlat W
      (c.regularScaledDerivative Γ j (fun y=>c.chartScaledBlock g Γ y a b)) :=
    c.regularScaledDerivative_flat hg hU hsub (hG a b) j
  have hC (j a b:I):AllGeneratorFlat W (fun z=>frameKoszulLower (c.chartScaledBlock g Γ)
    (fun j z a b=>c.regularScaledDerivative Γ j (fun y=>c.chartScaledBlock g Γ y a b) z)
    (fun a b _=>scaledStructure a b) j z a b) := by
    unfold frameKoszulLower
    apply (AllGeneratorFlat.const ho (1/2)).mul ho
    apply AllGeneratorFlat.add ho
    · exact ((hD j b a).add ho (hD b j a)).sub ho (hD a j b)
    · apply AllGeneratorFlat.sum ho univ
      intro l _
      exact (((hG a l).mul ho (AllGeneratorFlat.const ho (scaledStructure j b l))).sub ho
        ((hG j l).mul ho (AllGeneratorFlat.const ho (scaledStructure b a l)))).add ho
        ((hG b l).mul ho (AllGeneratorFlat.const ho (scaledStructure a j l)))
  unfold regularScaledConnection
  change AllGeneratorFlat W (fun z=>∑ l:I,(c.chartScaledBlock g Γ z)⁻¹ a l*
    frameKoszulLower (c.chartScaledBlock g Γ)
      (fun j z a b=>c.regularScaledDerivative Γ j (fun y=>c.chartScaledBlock g Γ y a b) z)
      (fun a b _=>scaledStructure a b) i z l b)
  exact AllGeneratorFlat.sum ho univ (fun l _=>(hI a l).mul ho (hC i l b))

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

