/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScaledCoefficientBounds
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonAngularKillingChart

/-!
# Positive radial normalization and compact coefficient tubes

All choices of radius are made from the actual continuous
coefficient fields on the compact fundamental strips. The
reference field is its literal affine radius-zero projection.
It is stationary by the proved generator jet property, and the
difference is controlled to first order in radius under all
fixed finite scaled derivatives.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S:HorizonShell4} (c:NormalChart4 S)

lemma radialScale_zero_eq_horizonProject (z:E) : radialScale 0 z=horizonProjectCLM z := by
  rw [horizonProjectCLM_apply]
  funext i
  by_cases hi:i=1
  · subst i;simp [e]
  · rw [radialScale_other 0 _ hi]
    simp [e,hi]

lemma horizonProject_generator : horizonProjectCLM (e 0)=e 0 := by
  rw [horizonProjectCLM_apply]
  simp [e]

theorem allGeneratorFlat_reference_projection {U:Set E} {R:ℝ} (hU:IsOpen U)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f) :
    AllGeneratorFlat (radialCylinder U R) (f∘radialScale 0) := by
  let W:=radialCylinder U R
  have ho:=radialCylinder_open hU R
  obtain ⟨hs,hflat⟩:=(allGeneratorFlat_iff ho).mp hf
  have hpr:MapsTo (radialScale 0) W W :=
    fun z hz=>radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩
  have hP:ContDiff ℝ ∞ (radialScale 0:E→E):=
    radialScale_smooth.comp (contDiff_id.prodMk contDiff_const)
  refine allGeneratorFlat_of_stationary ho (hs.comp hP.contDiffOn hpr) ?_
  intro z hz
  have hF:radialScale 0=(horizonProjectCLM:E→E):=funext radialScale_zero_eq_horizonProject
  have hy:=hpr hz
  unfold D Coordinate.partialAlong
  have hy' : horizonProjectCLM z ∈ W := by rwa [←radialScale_zero_eq_horizonProject]
  rw [hF,fderiv_comp z
    (((hs.contDiffAt (ho.mem_nhds hy')).differentiableAt (by simp)) :
      DifferentiableAt ℝ f (horizonProjectCLM z))
    horizonProjectCLM.differentiableAt,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,horizonProject_generator,←radialScale_zero_eq_horizonProject]
  exact hflat 0 _ hy (by simp)

/-- The actual radius-zero extension removes the leading part of
a smooth generator-flat coefficient; the difference has the
same regularity and all scaled first-order error bounds. -/
theorem regularScaledIter_reference_error {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) (ls:Finset (List I)) :
    ∃ C≥0,∀ L∈ls,∀ z∈K,
      |c.regularScaledIter Γ L (fun y=>f y-f (radialScale 0 y)) z|≤C* |z 1| := by
  apply c.regularScaledIter_radial_bound hg hU hsub
    (hf.sub (radialCylinder_open hU R) (allGeneratorFlat_reference_projection hU hf)) _ hK hKW ls
  intro z hz hr
  have he:radialScale 0 z=z := by
    rw [radialScale_zero_eq_horizonProject,horizonProjectCLM_apply,hr,zero_smul,sub_zero]
  change f z-f (radialScale 0 z)=0
  rw [he,sub_self]

/-- Uniform positive neighborhood of a continuous coefficient on
an actual compact radius-zero set. -/
theorem compact_positive_radial_tube {U:Set E} (hU:IsOpen U)
    {K:Set E} (hK:IsCompact K) (hKU:K⊆U)
    {f:E→ℝ} (hf:ContinuousOn f U) (hpos:∀ z∈K,0<f z) :
    ∃ ε:ℝ,0<ε ∧ ∀ z∈K,∀ r∈Set.Icc (-ε) ε,z+r • e 1∈U ∧ 0<f (z+r • e 1) := by
  let T:=U∩f⁻¹' Ioi (0:ℝ)
  have hT:IsOpen T:=hf.isOpen_inter_preimage hU isOpen_Ioi
  let A: E×ℝ→E:=fun p=>p.1+p.2 • e 1
  have hA:Continuous A:=continuous_fst.add (continuous_snd.smul continuous_const)
  have hbase:K×ˢ ({0}:Set ℝ)⊆A⁻¹' T := by
    intro p hp
    have hr:p.2=0:=hp.2
    change p.1+p.2 • e 1∈T
    rw [hr,zero_smul,add_zero]
    exact ⟨hKU hp.1,hpos _ hp.1⟩
  obtain ⟨V,W,hV,hW,hKV,h0W,hprod⟩:=generalized_tube_lemma hK isCompact_singleton (hT.preimage hA) hbase
  obtain ⟨ε,hε,hεW⟩:=Metric.isOpen_iff.mp hW 0 (h0W (by simp))
  refine ⟨ε/2,by positivity,?_⟩
  intro z hz r hr
  have hbr:r∈Metric.ball (0:ℝ) ε:=by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hr).trans_lt (by linarith)
  have hp:(z,r)∈V×ˢ W:=⟨hKV hz,hεW hbr⟩
  exact hprod hp

/-- Choose a common compact strip radius with a positive actual
radial inverse coefficient, not an assumed positive model. -/
theorem chartScaledPrincipal_positive_tube {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R)
    (hK0:∀ z∈K,z 1=0) :
    ∃ ε:ℝ,0<ε ∧ ∀ z∈K,∀ r∈Set.Icc (-ε) ε,z+r • e 1∈radialCylinder U R ∧
      0<(c.chartScaledBlock g Γ (z+r • e 1))⁻¹ 1 1 := by
  have hsm:=regularMatrix_inverse_smooth (radialCylinder_open hU R)
    (c.chartScaledBlock_smooth hg hU hsub)
    (fun z hz=>(c.chartScaledBlock_det_neg hg hsub hz).ne) 1 1
  exact compact_positive_radial_tube (radialCylinder_open hU R) hK hKW hsm.continuousOn
    (fun z hz=>c.chartScaledInverse_radial_horizon_pos hg hΩ hU hsub htrans (hKW hz) (hK0 z hz))

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
