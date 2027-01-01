/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAllGeneratorJets
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCoordinates
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAffineCoefficientJets
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicDivergenceCommutator

/-!
# Regularity of scaled frame derivatives from genuine generator jets

Only the scaled generator direction has a singular coefficient.
Its numerator has actual all-order zero radial jets. Dividing it
smoothly once therefore gives the true derivative away from the
horizon, and preserves the generator jet property. Iterating the
construction supplies all the bounded scaled derivatives used in
the curvature and radial-transport estimates.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma allGeneratorFlat_of_stationary {U:Set E} (hU:IsOpen U) {f:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f U) (hzero:∀ z∈U,D 0 f z=0) :
    AllGeneratorFlat U f := by
  refine (allGeneratorFlat_iff hU).mpr ⟨hf,?_⟩
  have he:∀ n:ℕ,∀ z∈U,(D 1)^[n] (D 0 f) z=0 := by
    intro n
    induction n with
    | zero=>exact hzero
    | succ n ih=>
      intro z hz
      rw [Function.iterate_succ_apply']
      exact D_const_on_open hU ih hz 1
  exact fun n z hz _=>he n z hz

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

def regularScaledDerivative (Γ:E4→ℝ) (i:I) (f:E→ℝ) (z:E) : ℝ :=
  if i=0 then c.chartCalibration Γ z*radialDivision (D 0 f) z
  else if i=1 then -z 1*D 1 f z
  else D i f z+(z 1/c.chartCalibration Γ z*D i (c.chartCalibration Γ) z)*D 1 f z

lemma regularScaledDerivative_eq {U:Set E} {R:ℝ} (hU:IsOpen U)
    {Γ:E4→ℝ} {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1≠0) (i:I) :
    c.regularScaledDerivative Γ i f z=
      cylDirection (fun y=>c.chartScaledFrame Γ y i) f z := by
  have ho:=radialCylinder_open hU R
  have ⟨hsm,hflat⟩:=(allGeneratorFlat_iff ho).mp hf
  have he:=radialDivision_eq hU (D_smooth ho hsm 0) hz
  rw [show D 0 f (radialScale 0 z)=0 from hflat 0 _
    (radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩) (by simp),sub_zero] at he
  have hdiv : radialDivision (D 0 f) z=D 0 f z/z 1 :=
    (eq_div_iff_mul_eq hr).mpr (by linarith only [he])
  unfold regularScaledDerivative cylDirection chartScaledFrame
  by_cases hi:i=0
  · subst i
    simp only [ite_true,hdiv,Pi.smul_apply,smul_eq_mul,e,Pi.single_apply,
      mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
    rw [Finset.sum_eq_single 0]
    · simp only [ite_true];ring
    · intro j _ hj;simp [hj,Ne.symm hj]
    · simp
  · by_cases hj:i=1
    · subst i
      simp only [hi,ite_false,ite_true,Pi.smul_apply,smul_eq_mul,e,Pi.single_apply,
        mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro j _ hj;simp [hj,Ne.symm hj]
      · simp
    · simp only [hi,hj,ite_false,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        add_mul,Finset.sum_add_distrib,e,Pi.single_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,one_mul]

/-- The actual chart scale and its reciprocal are stationary, and
the coordinate radius is stationary. -/
theorem regularScaledDerivative_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f) (i:I) :
    AllGeneratorFlat (radialCylinder U R) (c.regularScaledDerivative Γ i f) := by
  let W:=radialCylinder U R
  let G:=c.chartCalibration Γ
  let r:=fun z:E=>z 1
  have ho:=radialCylinder_open hU R
  have hsG:ContDiffOn ℝ ∞ G W:=c.chartCalibration_smooth hg.smooth_Γ hsub
  have hp:∀ z∈W,G z≠0:=fun z hz=>(c.chartCalibration_pos hg hsub hz).ne'
  have hGzero:∀ z∈W,D 0 G z=0:=fun z hz=>
    c.chartCalibration_time_derivative Γ z
      ((hsG.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
  have hGflat:=allGeneratorFlat_of_stationary ho hsG hGzero
  have hinv:AllGeneratorFlat W (fun z=>(G z)⁻¹) := hGflat.inv ho hp
  have hr:AllGeneratorFlat W r :=
    allGeneratorFlat_of_stationary ho (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.contDiffOn
      (fun z _=>D0_radial_coordinate z)
  have hnr:AllGeneratorFlat W (fun z=> -r z) := hr.neg ho

  by_cases hi:i=0
  · subst i
    change AllGeneratorFlat W (fun z=>G z*radialDivision (D 0 f) z)
    exact hGflat.mul ho ((hf.D ho 0).radialDivision hU
      (fun z hz hr=>((allGeneratorFlat_iff ho).mp hf).2 0 z hz hr))
  · by_cases hj:i=1
    · subst i
      change AllGeneratorFlat W (fun z=>-r z*D 1 f z)
      exact hnr.mul ho (hf.D ho 1)
    · rw [show c.regularScaledDerivative Γ i f=(fun z=>D i f z+r z/G z*D i G z*D 1 f z) by
        funext z; simp [regularScaledDerivative,hi,hj,r,G]]
      simp only [div_eq_mul_inv]
      exact (hf.D ho i).add ho (((hr.mul ho hinv).mul ho (hGflat.D ho i)).mul ho (hf.D ho 1))

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
