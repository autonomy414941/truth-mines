/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicOverlapComponentLinearization

/-!
# Regular uniform bounds for actual overlap coefficients

All coefficients of the base variation transformation are
polynomials of the angular-only Jacobian and its inverse.
They are smooth and have zero generator derivative, including
at the horizon. Regular scaled differentiation therefore
gives a single uniform bound on every compact chart overlap.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

namespace NormalChart4
variable {S:HorizonShell4} (c d:NormalChart4 S)

lemma baseOverlapCoeff_smooth {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (s:ℝ) (a b:BaseVariationIndex):
    ContDiffOn ℝ ∞ (fun z=>baseOverlapCoeff (c.helicalJacobian d Ω s z) a b)
      (c.helicalOverlap d Ω s) :=by
  let U:=c.helicalOverlap d Ω s
  let J:=c.helicalJacobian d Ω s
  have hJ(i j:I):ContDiffOn ℝ ∞ (fun z=>J z i j) U:=c.helicalJacobian_smooth d Ω s i j
  have hInv(i j:I):ContDiffOn ℝ ∞ (fun z=>(J z)⁻¹ i j) U:=by
    intro z hz
    exact (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
      (fun a b=>(hJ a b).contDiffAt ((c.helicalOverlap_open d Ω s).mem_nhds hz))
      (c.helicalJacobian_det_ne_zero d hg s hz) i j).contDiffWithinAt
  have hW(i j:Fin 3→I):ContDiffOn ℝ ∞ (fun z=>lowerWeight (fun a b=>J z a b) i j) U:=by
    simp only [lowerWeight,Fin.prod_univ_three]
    exact ((hJ (j 0) (i 0)).mul (hJ (j 1) (i 1))).mul (hJ (j 2) (i 2))
  rcases a with ⟨i,j⟩|a
  · rcases b with ⟨a,b⟩|b
    · exact (hInv i a).mul (hJ b j)
    · rcases b with ⟨a,b,c⟩|⟨a,b⟩ <;> exact contDiffOn_const
  rcases a with ⟨l,i,j⟩|⟨i,j⟩
  · rcases b with ⟨a,b⟩|b
    · exact contDiffOn_const
    · rcases b with ⟨m,a,b⟩|⟨a,b⟩
      · exact ((hJ m l).mul (hInv i a)).mul (hJ b j)
      · exact contDiffOn_const
  · rcases b with ⟨a,b⟩|b
    · exact contDiffOn_const
    · rcases b with ⟨m,a,b⟩|⟨a,b⟩
      · exact contDiffOn_const
      · exact (hInv i a).mul (hW j b)

lemma baseOverlapCoeff_D0_zero {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) (s:ℝ)
    {U:Set E} (hU:IsOpen U) (hov:U⊆c.helicalOverlap d Ω s)
    (hstrip:∀ z∈U,c.helicalStripPoint z) {z:E} (hz:z∈U) (a b:BaseVariationIndex):
    D 0 (fun y=>baseOverlapCoeff (c.helicalJacobian d Ω s y) a b) z=0 :=by
  let f:=fun y=>baseOverlapCoeff (c.helicalJacobian d Ω s y) a b
  have hf:=((c.baseOverlapCoeff_smooth d hg s a b).contDiffAt
    ((c.helicalOverlap_open d Ω s).mem_nhds (hov hz))).differentiableAt (by simp)
  have hfd:HasFDerivAt f (fderiv ℝ f z) (z+(0:ℝ) • e 0):=by
    simpa only [zero_smul,add_zero] using hf.hasFDerivAt
  have h:=hfd.comp_hasDerivAt 0 (affineLine_hasDerivAt z (e 0) 0)
  have hnear:∀ᶠ t:ℝ in 𝓝 0,z+t • e 0∈U:=by
    have hc:Continuous (fun t:ℝ=>z+t • e 0):=continuous_const.add (continuous_id.smul continuous_const)
    have hn:U∈𝓝 (z+(0:ℝ) • e 0):=by
      simpa only [zero_smul,add_zero] using hU.mem_nhds hz
    exact hc.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (z+(0:ℝ) • e 0),y∈U from hn)
  have he:(fun t:ℝ=>f (z+t • e 0))=ᶠ[𝓝 0](fun _=>f z):=by
    filter_upwards [hnear] with t ht
    have ha:angularProjectionCLM (e 0)=0:=by
      funext i;fin_cases i <;> simp [angularIndex,e]
    unfold f
    rw [c.helicalJacobian_angular_invariant d hg s hU hov hstrip ht hz (by simp [ha])]
  exact h.unique ((hasDerivAt_const (0:ℝ) (f z)).congr_of_eventuallyEq he)

theorem baseOverlapCoeff_compact_bounds {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (s:ℝ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (hov:radialCylinder U R⊆c.helicalOverlap d Ω s)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R):
    ∃ C≥1,∀ a b:BaseVariationIndex,∀ z∈K,
      |baseOverlapCoeff (c.helicalJacobian d Ω s z) a b|≤C ∧
      (∀ i:I,z 1≠0→|cylDirection (fun y=>c.chartScaledFrame Γ y i)
          (fun y=>baseOverlapCoeff (c.helicalJacobian d Ω s y) a b) z|≤C) :=by
  let W:=radialCylinder U R
  have hW:=radialCylinder_open hU R
  have hs(a b:BaseVariationIndex):AllGeneratorFlat W
      (fun y=>baseOverlapCoeff (c.helicalJacobian d Ω s y) a b):=
    allGeneratorFlat_of_stationary hW
      ((c.baseOverlapCoeff_smooth d hg.toGaussianNullVacuumData4 s a b).mono hov)
      (fun z hz=>c.baseOverlapCoeff_D0_zero d hg.toGaussianNullVacuumData4 s hW hov
        (fun _ hy=>c.radialCylinder_is_helicalStrip hR hsub hy) hz a b)
  obtain ⟨A,hA,hAb⟩:=finite_continuous_uniform_bound hK
    (f:=fun q:BaseVariationIndex×BaseVariationIndex=>fun y=>
      baseOverlapCoeff (c.helicalJacobian d Ω s y) q.1 q.2)
    (fun q=>(((allGeneratorFlat_iff hW).mp (hs q.1 q.2)).1.continuousOn).mono hKW)
  obtain ⟨B,hB,hBb⟩:=finite_continuous_uniform_bound hK
    (f:=fun q:I×BaseVariationIndex×BaseVariationIndex=>
      c.regularScaledDerivative Γ q.1
        (fun y=>baseOverlapCoeff (c.helicalJacobian d Ω s y) q.2.1 q.2.2))
    (fun q=>(((allGeneratorFlat_iff hW).mp (c.regularScaledDerivative_flat hg hU hsub
      (hs q.2.1 q.2.2) q.1)).1.continuousOn).mono hKW)
  refine ⟨A+B,by linarith,fun a b z hz=>⟨(hAb (a,b) z hz).trans (by linarith),?_⟩⟩
  intro i hr
  rw [←c.regularScaledDerivative_eq hU (hs a b) (hKW hz) hr i]
  exact (hBb (i,a,b) z hz).trans (by linarith)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
