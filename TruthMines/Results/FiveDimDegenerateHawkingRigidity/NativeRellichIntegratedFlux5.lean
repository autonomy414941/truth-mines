/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleRellichIdentity5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeIntegrable_of_compact_shell_support4 {K : Set Vec4} {f : Vec4→ℝ}
    (S : CompactT2HorizonShell3) (hK : IsCompact K) (hKS : K⊆nativeSignedShell4 S)
    (hf : ContinuousOn f (nativeSignedShell4 S)) (hzero : ∀ X∉K,f X=0) :
    Integrable f := by
  have hsup : tsupport f⊆K := by
    apply closure_minimal _ hK.isClosed
    intro X hx
    by_contra hn
    exact hx (hzero X hn)
  have hc:=nativeContinuous_of_tsupport4 (nativeSignedShell_open4 S) hf (hsup.trans hKS)
  exact hc.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure hsup)

lemma nativeDivergence_integrable_compact_shell4
    (S : CompactT2HorizonShell3) {K : Set Vec4} (hK : IsCompact K) (hKS : K⊆nativeSignedShell4 S)
    {F : Vec4→Vec4} (hF : ContDiffOn ℝ 1 F (nativeSignedShell4 S)) (hz : ∀ X∉K,F X=0) :
    Integrable (fun X=>nativeDivergence4 (fun y=>nativeLogDensity4 S y • F y) X) := by
  let μ:=nativeLogDensity4 S
  let G:=fun y=>μ y • F y
  have hG : ContDiffOn ℝ 1 G (nativeSignedShell4 S) :=
    ((nativeLogDensity_smooth4 S).of_le (by simp)).smul hF
  have hzG (X : Vec4) (hx : X∉K):G X=0:=by simp [G,hz X hx]
  have hsup : tsupport G⊆K := by
    apply closure_minimal _ hK.isClosed
    intro X hx
    by_contra hn
    exact hx (hzG X hn)
  have hg:=nativeContDiff_of_tsupport4 (nativeSignedShell_open4 S) hG (hsup.trans hKS)
  have hcont : Continuous (nativeDivergence4 G) := by
    unfold nativeDivergence4
    apply continuous_finsetSum
    intro i _
    have hi : ContDiff ℝ 0 (fderiv ℝ (fun y=>G y i)) :=
      ((proj4CLM i).contDiff.comp hg).fderiv_right (by simp)
    exact hi.continuous.clm_apply continuous_const
  have hzero (X : Vec4) (hx : X∉K) : nativeDivergence4 G X=0 := by
    unfold nativeDivergence4
    apply Finset.sum_eq_zero
    intro i _
    have ht : tsupport (fun y=>G y i)⊆K := by
      apply closure_minimal _ hK.isClosed
      intro y hy
      by_contra hn
      exact hy (by change G y i=0; rw [hzG y hn]; rfl)
    rw [fderiv_of_notMem_tsupport ℝ (fun h=>hx (ht h)),_root_.zero_apply]
  exact nativeIntegrable_of_compact_shell_support4 S hK hKS hcont.continuousOn hzero

/-- Both literal compactly supported native Rellich fluxes integrate
to zero. The equality is established on the signed shell before the
integration, not by a postulated unbounded adjoint. -/
theorem nativeRellichIntegratedFlux4
    (S : CompactT2HorizonShell3) {K : Set Vec4} (hK : IsCompact K) (hKS : K⊆nativeSignedShell4 S)
    {p q : Vec4→ℝ} {F G : Vec4→Vec4}
    (hp : ContinuousOn p (nativeSignedShell4 S))
    (hF : ContDiffOn ℝ 1 F (nativeSignedShell4 S)) (hG : ContDiffOn ℝ 1 G (nativeSignedShell4 S))
    (hpz : ∀ X∉K,p X=0) (hqz : ∀ X∉K,q X=0)
    (hFz : ∀ X∉K,F X=0) (hGz : ∀ X∉K,G X=0)
    (h : ∀ X∈nativeSignedShell4 S,p X=
      nativeDivergence4 (fun y=>nativeLogDensity4 S y • F y) X+
      (1/2:ℝ)*nativeDivergence4 (fun y=>nativeLogDensity4 S y • G y) X+q X) :
    Integrable q ∧ (∫ X,p X)=∫ X,q X := by
  let μ:=nativeLogDensity4 S
  let dF:=nativeDivergence4 (fun y=>μ y • F y)
  let dG:=nativeDivergence4 (fun y=>μ y • G y)
  have hsup {V : Vec4→Vec4} (hz : ∀ X∉K,V X=0) : tsupport V⊆K := by
    exact closure_minimal (fun X hx=>by by_contra hn; exact hx (hz X hn)) hK.isClosed
  have hFsup:=hsup hFz
  have hGsup:=hsup hGz
  have hF0:∫ X,dF X=0:=
    nativeLogDensity_integrated_flux4 S F hF (hK.of_isClosed_subset isClosed_closure hFsup) (hFsup.trans hKS)
  have hG0:∫ X,dG X=0:=
    nativeLogDensity_integrated_flux4 S G hG (hK.of_isClosed_subset isClosed_closure hGsup) (hGsup.trans hKS)
  have hpi:=nativeIntegrable_of_compact_shell_support4 S hK hKS hp hpz
  have hdFi:=nativeDivergence_integrable_compact_shell4 S hK hKS hF hFz
  have hdGi:=nativeDivergence_integrable_compact_shell4 S hK hKS hG hGz
  have hdiv_zero {V : Vec4→Vec4} (hz : ∀ X∉K,V X=0) (X : Vec4) (hx : X∉K):
      nativeDivergence4 (fun y=>μ y • V y) X=0 := by
    unfold nativeDivergence4
    refine Finset.sum_eq_zero fun i _=>?_
    have he : tsupport (fun y=>(μ y • V y) i)⊆K := by
      apply closure_minimal _ hK.isClosed
      intro y hy
      by_contra hn
      exact hy (by change (μ y • V y) i=0; rw [hz y hn,smul_zero]; rfl)
    rw [fderiv_of_notMem_tsupport ℝ (fun he'=>hx (he he')),_root_.zero_apply]
  have hq : q=fun X=>p X-dF X-(1/2:ℝ)*dG X := by
    funext X
    by_cases hx:X∈K
    · have hp:=h X (hKS hx)
      change p X=dF X+(1/2:ℝ)*dG X+q X at hp
      linarith
    · rw [hqz X hx,hpz X hx,show dF X=0 from hdiv_zero hFz X hx,show dG X=0 from hdiv_zero hGz X hx]
      ring
  rw [hq]
  refine ⟨(hpi.sub hdFi).sub (hdGi.const_mul _),?_⟩
  have hp' : Integrable (fun X=>p X-dF X):=hpi.sub hdFi
  have hg' : Integrable (fun X=>(1/2:ℝ)*dG X):=hdGi.const_mul _
  rw [integral_sub hp' hg']
  have hdFi' : Integrable dF:=hdFi
  rw [integral_sub hpi hdFi',integral_const_mul,hF0,hG0,mul_zero,sub_zero,sub_zero]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

