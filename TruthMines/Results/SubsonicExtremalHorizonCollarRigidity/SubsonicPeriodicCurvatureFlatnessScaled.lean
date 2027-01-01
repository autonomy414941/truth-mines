/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPeriodicCurvatureFlatnessExtension

/-!
# All-order flat curvature derivative in the actual scaled frame
For an arbitrary smooth flat extension, the true scaled vector field
derivative has a flat extension as well. Only the one inverse
radius in its generator direction requires a further signed division.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian
namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

/-- Every genuine scaled directional derivative of a flat smooth
field admits a smooth extension with all horizon jets zero. -/
theorem flat_chartScaledFrame_derivative {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k₀:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k₀ δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f:E→ℝ} (hf:AllRadialFlat (radialCylinder U R) f) (i:I) :
    ∃ v:E→ℝ,AllRadialFlat (radialCylinder U R) v ∧
      ∀ z∈radialCylinder U R,z 1≠0→v z=fderiv ℝ f z (c.chartScaledFrame Γ z i) := by
  let W:=radialCylinder U R
  have hW:IsOpen W:=radialCylinder_open hU R
  have hG:ContDiffOn ℝ ∞ (c.chartCalibration Γ) W:=c.chartCalibration_smooth hg.smooth_Γ hsub
  have hr:ContDiffOn ℝ ∞ (fun z:E=>z 1) W:=
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff.contDiffOn
  have hGn:∀ z∈W,c.chartCalibration Γ z≠0:=fun z hz=>(c.chartCalibration_pos hg hsub hz).ne'
  by_cases h0:i=0
  · subst i
    let q:=radialDivision (D 0 f)
    have hq:AllRadialFlat W q:=(hf.D hW 0).divideRadial hU
    refine ⟨fun z=>q z*c.chartCalibration Γ z,hq.mul_smooth hW hG,?_⟩
    intro z hz hrn
    have hd: D 0 f z=z 1*q z:=by simpa [q] using (hf.D hW 0).factor_power hU 1 hz
    have hchart:c.chartScaledFrame Γ z 0=(c.chartCalibration Γ z/z 1) • e 0:=by
      simp [chartScaledFrame]
    rw [hchart,map_smul,smul_eq_mul]
    change _=c.chartCalibration Γ z/z 1*D 0 f z
    rw [hd]
    field_simp
  · by_cases h1:i=1
    · subst i
      refine ⟨fun z=>D 1 f z*(-z 1),(hf.D hW 1).mul_smooth hW hr.neg,?_⟩
      intro z hz hrn
      simp [chartScaledFrame,h0,D,Coordinate.partialAlong, mul_comm]
    · let A:E→ℝ:=fun z=>z 1/c.chartCalibration Γ z*D i (c.chartCalibration Γ) z
      have hA:ContDiffOn ℝ ∞ A W:=by
        change ContDiffOn ℝ ∞ (((fun z:E=>z 1)/c.chartCalibration Γ)*D i (c.chartCalibration Γ)) W
        exact (hr.div hG hGn).mul (D_smooth hW hG i)
      refine ⟨fun z=>D i f z+D 1 f z*A z,(hf.D hW i).add hW
        ((hf.D hW 1).mul_smooth hW hA),?_⟩
      intro z hz hrn
      simp [chartScaledFrame,h0,h1,A,D,Coordinate.partialAlong,mul_comm]

/-- The actual derivative of a field agreeing off the horizon with
a flat extension has the same scaled flat derivative extensions. -/
theorem flat_chartScaledFrame_derivative_congr {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k₀:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k₀ δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f F:E→ℝ} (hf:AllRadialFlat (radialCylinder U R) f)
    (he:∀ z∈radialCylinder U R,z 1≠0→f z=F z) (i:I) :
    ∃ v:E→ℝ,AllRadialFlat (radialCylinder U R) v ∧
      ∀ z∈radialCylinder U R,z 1≠0→v z=fderiv ℝ F z (c.chartScaledFrame Γ z i) := by
  obtain ⟨v,hv,hvEq⟩:=c.flat_chartScaledFrame_derivative hg hU hsub hf i
  refine ⟨v,hv,?_⟩
  intro z hz hr
  let W':Set E:=radialCylinder U R ∩ {y|y 1≠0}
  have hW':IsOpen W':=(radialCylinder_open hU R).inter
    (isOpen_ne_fun (continuous_apply (1:I)) continuous_const)
  have hev:f=ᶠ[𝓝 z] F:=by
    filter_upwards [hW'.mem_nhds (show z∈W' from ⟨hz,hr⟩)] with y hy
    exact he y hy.1 hy.2
  rw [hvEq z hz hr,hev.fderiv_eq]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
