/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAffineCoefficientJets
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScaledDerivativeJets
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualFrameGram
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLeadingGeometry

/-!
# The actual regular coefficient fields have all generator jets

The affine metric and connection have the previously proved
all-order generator jet property. The scaled metric and
transported regular frame coefficients preserve it under signed
division, finite algebra and genuine matrix inversion. This
supplies the smooth extensions needed to control scaled
derivatives on compact chart strips, including at the horizon.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartCalibration_allGeneratorFlat {Γ:E4→ℝ} (hΓ:ContDiffOn ℝ ∞ Γ S.U_shell)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain) :
    AllGeneratorFlat (radialCylinder U R) (c.chartCalibration Γ) := by
  have ho:=radialCylinder_open hU R
  have hs:=c.chartCalibration_smooth hΓ hsub
  exact allGeneratorFlat_of_stationary ho hs (fun z hz=>
    c.chartCalibration_time_derivative Γ z
      ((hs.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)))

theorem chartScaledBlock_allGeneratorFlat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain) (i j:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.chartScaledBlock g Γ z i j) := by
  let W:=radialCylinder U R
  have ho:=radialCylinder_open hU R
  let hg':=hg.toGaussianNullVacuumData4
  have hG:=c.chartCalibration_allGeneratorFlat hg.smooth_Γ hU hsub
  have hf (i j:I):AllGeneratorFlat W (fun z=>c.metric g z i j):=
    (c.chartMetric_allGeneratorFlat hg' hΩ i j).mono c.spacetimeDomain_open ho hsub
  have hb (a:Fin 3):AllGeneratorFlat W (radialDivision (fun z=>c.metric g z 0 (angularIndex a))) :=
    (hf 0 (angularIndex a)).radialDivision hU (fun z hz hr=>c.metric_horizon_time_angular hg' (hsub hz) hr a)
  have hF₀:AllGeneratorFlat W (radialDivision (fun z=>c.metric g z 0 0)) :=
    (hf 0 0).radialDivision hU (fun z hz hr=>c.metric_horizon_time_time hg' (hsub hz) hr)
  have hF:AllGeneratorFlat W (radialDivision (radialDivision (fun z=>c.metric g z 0 0))) :=
    hF₀.radialDivision hU (fun z hz hr=>by
      rw [radialDivision_horizon hr]
      exact c.metric_horizon_radial_lapse_zero hg' (hsub hz) hr)
  have hF' : AllGeneratorFlat W (c.chartScaledLapse g Γ) := by
    unfold chartScaledLapse
    simpa only [pow_two] using (hG.mul ho hG).mul ho hF
  have hb' (a:Fin 3) : AllGeneratorFlat W (fun z=>c.chartScaledMixed g Γ z a) :=
    (hG.mul ho (hb a)).add ho (hG.D ho (angularIndex a))
  have hq (a b:Fin 3) : AllGeneratorFlat W (fun z=>c.angularMetric g z a b) :=
    hf (angularIndex a) (angularIndex b)
  fin_cases i <;> fin_cases j <;>
    simp [chartScaledBlock,Matrix.diagonal_mul,Matrix.mul_diagonal,gncBlockMat5] <;>
    first | exact hF' | exact hb' _ | exact hq _ _ | exact hG.neg ho | exact AllGeneratorFlat.const ho _

/-- The actual smooth regularized frame change preserves the same
jet property whenever its underlying affine parallel solution
does. -/
theorem regularParallelBasis_allGeneratorFlat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {F:E→FrameColumns} (hF:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun z=>F z i j))
    (h0:∀ z∈radialCylinder U R,z 1=0→F z=e)
    (h1:∀ z∈radialCylinder U R,z 1=0→D 1 (fun y=>F y 0 1) z=0) (i j:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.regularParallelBasis Γ F z j i) := by
  let W:=radialCylinder U R
  have ho:=radialCylinder_open hU R
  let G:=c.chartCalibration Γ
  let r:=fun z:E=>z 1
  have hG:=c.chartCalibration_allGeneratorFlat hg.smooth_Γ hU hsub
  have hGi:=hG.inv ho (fun z hz=>(c.chartCalibration_pos hg hsub hz).ne')
  have hr:AllGeneratorFlat W r:=allGeneratorFlat_of_stationary ho
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.contDiffOn (fun z _=>D0_radial_coordinate z)
  have hd (a:Fin 3):AllGeneratorFlat W (D (angularIndex a) G):=hG.D ho _
  have hzero (i j:I) (hij:i≠j) : ∀ z∈W,z 1=0→F z i j=0 := by
    intro z hz hr
    rw [h0 z hz hr]
    simp [e,hij,Ne.symm hij]
  have hq (i j:I) (hij:i≠j):AllGeneratorFlat W (radialDivision (fun z=>F z i j)) :=
    (hF i j).radialDivision hU (hzero i j hij)
  have hqq:AllGeneratorFlat W (radialDivision (radialDivision (fun z=>F z 0 1))) :=
    (hq 0 1 (by decide)).radialDivision hU (fun z hz hr=>by rw [radialDivision_horizon hr];exact h1 z hz hr)
  unfold regularParallelBasis regularParallelComponents
  by_cases hi:i=0
  · subst i
    by_cases hj:j=0
    · subst j;simpa using hF 0 0
    · by_cases hj':j=1
      · subst j
        simp only [if_true,show (1:I)≠0 by decide,if_false]
        exact ((hG.neg ho).mul ho hqq).add ho
          (AllGeneratorFlat.sum ho univ fun a _=>(hd a).mul ho (hq 0 (angularIndex a) (by fin_cases a <;> decide)))
      · simp only [if_true,hj,hj',if_false]
        exact hG.mul ho (hq 0 j (Ne.symm hj))
  · by_cases hi':i=1
    · subst i
      by_cases hj:j=0
      · subst j
        simp only [hi,if_false,if_true,pow_two,div_eq_mul_inv]
        exact ((hr.mul ho hr).mul ho hGi).mul ho (hF 1 0)
      · by_cases hj':j=1
        · subst j
          simp only [hi,hj,if_false,if_true,div_eq_mul_inv]
          exact (hF 1 1).neg ho |>.add ho
            (AllGeneratorFlat.sum ho univ fun a _=>((hr.mul ho (hd a)).mul ho hGi).mul ho (hF 1 (angularIndex a)))
        · simp only [hi,hj,hj',if_false,if_true]
          exact hr.mul ho (hF 1 j)
    · by_cases hj:j=0
      · subst j
        simp only [hi,hi',if_false,if_true,div_eq_mul_inv]
        exact (hr.mul ho hGi).mul ho (hF i 0)
      · by_cases hj':j=1
        · subst j
          simp only [hi,hi',hj,if_false,if_true,div_eq_mul_inv]
          exact (hq i 1 hi').neg ho |>.add ho
            (AllGeneratorFlat.sum ho univ fun a _=>((hd a).mul ho hGi).mul ho (hF i (angularIndex a)))
        · simp only [hi,hi',hj,hj',if_false]
          exact hF i j

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
