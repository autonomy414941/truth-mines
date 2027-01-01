/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHyperbolicWeakRigidity
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradientWeakLimit
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradientWeakLimit
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # Interior smoothness for a harmonic-density drift system

The actual two scalar fields form a Euclidean pair. The finite first-jet
source is smooth on the open domain where the density is positive.
The existing local semilinear Schauder theorem bootstraps the stipulated
C¹ and Hölder first derivatives; genuine compact Green tests identify
the smooth pointwise equations. No boundary or actual limit regularity
is assumed or inferred outside the open domain.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators NNReal ENNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem smooth_weak_poisson_pointwise_on {Ω:Set Plane} (hΩ:IsOpen Ω)
    {u f:Plane→ℝ} (hu:ContDiffOn ℝ ∞ u Ω) (hf:ContinuousOn f Ω)
    (hw:∀φ,IsSmoothTestOn Ω φ→
      (∫x,u x*Laplacian.laplacian φ x)=∫x,f x*φ x) :
    EqOn (Laplacian.laplacian u) f Ω := by
  have huc : ContinuousOn (Laplacian.laplacian u) Ω := by
    intro x hx
    obtain ⟨w,hw,_,he⟩ := exists_compact_smooth_extension
      (isCompact_singleton (x:=x)) hΩ (singleton_subset_iff.mpr hx)
      (fun z hz=>hu.contDiffAt (hΩ.mem_nhds hz))
    have heq := InnerProductSpace.laplacian_congr_nhds (he x (mem_singleton x))
    exact ((weakSchauder_laplacian_continuous (hw.of_le (by simp))).continuousAt.congr
      heq).continuousWithinAt
  have hloc : LocallyIntegrableOn (fun x=>Laplacian.laplacian u x-f x) Ω (volume:Measure Plane) :=
    (huc.sub hf).locallyIntegrableOn hΩ.measurableSet
  have hae := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun φ hφ hφc hs=>by
      have ht : IsSmoothTestOn Ω φ := ⟨hφ,hφc,hs⟩
      have G := compact_green_open hΩ (fun z hz=>hu.contDiffAt (hΩ.mem_nhds hz)) ht
      have hi : Integrable (fun x=>f x*φ x) volume := by
        have hI : IntegrableOn (fun x=>f x*φ x) (tsupport φ) volume :=
          ((hf.mono hs).mul hφ.continuous.continuousOn).integrableOn_compact hφc
        exact hI.integrable_of_forall_notMem_eq_zero fun x hx=>by
          rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
      have e : (fun x=>φ x • (Laplacian.laplacian u x-f x))=
          fun x=>Laplacian.laplacian u x*φ x-f x*φ x := by
        funext x
        simp only [smul_eq_mul]
        ring
      rw [e,integral_sub G.lap_integrable hi,←G.second,hw φ ht,sub_self])
  apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ hΩ huc hf
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  filter_upwards [hae] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

private def densityDriftJetDomain : Set (SemilinearJet 2) :=
  {J | 0<J.1 0}

private def densityDriftJetRHS (J:SemilinearJet 2) : SemilinearField 2 :=
  (-(∑ i:Fin 2,(J.2 (stdBasis i)) 0/J.1 0*(J.2 (stdBasis i)) 1)) • stdBasis (1:Fin 2)

private theorem densityDriftJetDomain_open : IsOpen densityDriftJetDomain := by
  have h : Continuous (fun J:SemilinearJet 2=>J.1 0) :=
    ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).comp
      (ContinuousLinearMap.fst ℝ Plane (Plane→L[ℝ]Plane))).continuous
  exact isOpen_lt continuous_const h

private theorem densityDriftJetRHS_smooth :
    ContDiffOn ℝ ∞ densityDriftJetRHS densityDriftJetDomain := by
  have hv : ContDiff ℝ ∞ (fun J:SemilinearJet 2=>J.1 0) :=
    ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).comp
      (ContinuousLinearMap.fst ℝ Plane (Plane→L[ℝ]Plane))).contDiff
  have hd(i j:Fin 2) : ContDiff ℝ ∞ (fun J:SemilinearJet 2=>(J.2 (stdBasis i)) j) :=
    (((EuclideanSpace.proj (𝕜:=ℝ) j).comp
      (ContinuousLinearMap.apply ℝ Plane (stdBasis i))).comp
      (ContinuousLinearMap.snd ℝ Plane (Plane→L[ℝ]Plane))).contDiff
  have hne (J:SemilinearJet 2) (hJ:J∈densityDriftJetDomain) : J.1 0≠0 :=
    (show 0<J.1 0 from hJ).ne'
  have hs : ContDiffOn ℝ ∞
      (fun J:SemilinearJet 2=>∑i:Fin 2,(J.2 (stdBasis i)) 0/J.1 0*(J.2 (stdBasis i)) 1)
      densityDriftJetDomain :=
    ContDiffOn.sum (fun i _=>(((hd i 0).contDiffOn.div hv.contDiffOn hne).mul (hd i 1).contDiffOn))
  exact hs.neg.smul contDiffOn_const

/-- Interior regularity of the actual harmonic-density drift system.
The two C¹ fields, positive density, local Hölder first derivatives,
and the genuine weak equations are hypotheses. Both fields become
smooth and satisfy the same pointwise equations on Ω. -/
theorem harmonic_density_drift_weak_smooth {Ω:Set Plane} (hΩ:IsOpen Ω)
    {R p:Plane→ℝ} (hR:ContDiffOn ℝ 1 R Ω) (hp:ContDiffOn ℝ 1 p Ω)
    (hpos:∀x∈Ω,0<R x)
    (hlocal:∀z∈Ω,∃r>0,closedBall z r⊆Ω∧∃ CR Cp:ℝ≥0,
      HolderOnWith CR (1/3:ℝ≥0) (fderiv ℝ R) (closedBall z r)∧
      HolderOnWith Cp (1/3:ℝ≥0) (fderiv ℝ p) (closedBall z r))
    (hRw:∀φ,IsSmoothTestOn Ω φ→(∫x,R x*Laplacian.laplacian φ x)=0)
    (hpw:∀φ,IsSmoothTestOn Ω φ→(∫x,p x*Laplacian.laplacian φ x)=
      ∫x,(-(∑i:Fin 2,partialDeriv i R x/R x*partialDeriv i p x))*φ x) :
    ContDiffOn ℝ ∞ R Ω ∧ ContDiffOn ℝ ∞ p Ω ∧
      (∀x∈Ω,Laplacian.laplacian R x=0) ∧
      (∀x∈Ω,Laplacian.laplacian p x= -(∑i:Fin 2,partialDeriv i R x/R x*partialDeriv i p x)) := by
  let u := hyperbolicPair R p
  have hu : ContDiffOn ℝ 1 u Ω :=
    (hR.smul contDiffOn_const).add (hp.smul contDiffOn_const)
  have huD(x:Plane)(hx:x∈Ω) : fderiv ℝ u x=
      (fderiv ℝ R x).smulRight (stdBasis (0:Fin 2))+
      (fderiv ℝ p x).smulRight (stdBasis (1:Fin 2)) := by
    have A := ((hR.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have B := ((hp.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    exact ((A.smul_const _).add (B.smul_const _)).fderiv
  have hcoord0(x:Plane)(hx:x∈Ω)(i:Fin 2) :
      (fderiv ℝ u x (stdBasis i)) 0=partialDeriv i R x := by
    rw [huD x hx]
    simp [stdBasis,partialDeriv]
  have hcoord1(x:Plane)(hx:x∈Ω)(i:Fin 2) :
      (fderiv ℝ u x (stdBasis i)) 1=partialDeriv i p x := by
    rw [huD x hx]
    simp [stdBasis,partialDeriv]
  have hulocal : ∀z∈Ω,∃r>0,closedBall z r⊆Ω∧∃ C:ℝ≥0,
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall z r) := by
    intro z hz
    obtain ⟨r,hr,hsub,CR,Cp,hCR,hCp⟩:=hlocal z hz
    refine ⟨r,hr,hsub,CR+Cp,?_⟩
    apply holder_from_dist
    intro x hx y hy
    let v0 : Plane := stdBasis (0:Fin 2)
    let v1 : Plane := stdBasis (1:Fin 2)
    have h0 := hCR.dist_le hx hy
    have h1 := hCp.dist_le hx hy
    rw [dist_eq_norm] at h0 h1
    rw [huD x (hsub hx),huD y (hsub hy),dist_eq_norm]
    have e :
        ((fderiv ℝ R x).smulRight v0+(fderiv ℝ p x).smulRight v1)-
          ((fderiv ℝ R y).smulRight v0+(fderiv ℝ p y).smulRight v1)=
        (fderiv ℝ R x-fderiv ℝ R y).smulRight v0+
          (fderiv ℝ p x-fderiv ℝ p y).smulRight v1 := by
      ext a i
      simp only [add_apply,sub_apply,
        ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    change ‖_‖≤_
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have n0 : ‖v0‖=1 := by simp [v0,stdBasis]
    have n1 : ‖v1‖=1 := by simp [v1,stdBasis]
    rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply,n0,n1,mul_one,mul_one]
    exact (add_le_add h0 h1).trans_eq (by push_cast;ring)
  have hmap(x:Plane)(hx:x∈Ω) : actualSemilinearJet u x∈densityDriftJetDomain := by
    change u x 0>0
    rw [show u x 0=R x from hyperbolicPair_apply_zero R p x]
    exact hpos x hx
  have hsource0(J:SemilinearJet 2) : densityDriftJetRHS J 0=0 := by
    simp [densityDriftJetRHS,stdBasis]
  have hsource1(x:Plane)(hx:x∈Ω) :
      densityDriftJetRHS (actualSemilinearJet u x) 1=
        -(∑i:Fin 2,partialDeriv i R x/R x*partialDeriv i p x) := by
    have e : densityDriftJetRHS (actualSemilinearJet u x) 1=
        -(∑i:Fin 2,(fderiv ℝ u x (stdBasis i)) 0/(u x 0)*(fderiv ℝ u x (stdBasis i)) 1) := by
      simp [densityDriftJetRHS,actualSemilinearJet,stdBasis]
    rw [e]
    simp only [hcoord0 x hx,hcoord1 x hx,show u x 0=R x from hyperbolicPair_apply_zero R p x]
  have hw(i:Fin 2)(φ:Plane→ℝ)(hφ:IsSmoothTestOn Ω φ) :
      (∫x,u x i*Laplacian.laplacian φ x)=
        ∫x,densityDriftJetRHS (actualSemilinearJet u x) i*φ x := by
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl|rfl
    · have e (x:Plane) : u x 0=R x := hyperbolicPair_apply_zero R p x
      simp only [e,hsource0,zero_mul,integral_zero]
      exact hRw φ hφ
    · have e (x:Plane) : u x 1=p x := hyperbolicPair_apply_one R p x
      simp only [e]
      refine (hpw φ hφ).trans ?_
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx:x∈Ω
      · rw [←hsource1 x hx]
      · have hzero : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (hφ.2.2 h))
        rw [hzero,mul_zero,mul_zero]
  have hus : ContDiffOn ℝ ∞ u Ω :=
    local_semilinear_weak_contDiffOn hΩ densityDriftJetDomain_open densityDriftJetRHS_smooth
      (by norm_num : 0<(1/3:ℝ≥0)) (by norm_num : (1/3:ℝ≥0)<1) hu hulocal hmap hw
  have hRs : ContDiffOn ℝ ∞ R Ω :=
    ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff.comp_contDiffOn hus).congr
      (fun x _=>(hyperbolicPair_apply_zero R p x).symm)
  have hps : ContDiffOn ℝ ∞ p Ω :=
    ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.comp_contDiffOn hus).congr
      (fun x _=>(hyperbolicPair_apply_one R p x).symm)
  have hdcont {f:Plane→ℝ}(hf:ContDiffOn ℝ ∞ f Ω)(i:Fin 2) :
      ContinuousOn (partialDeriv i f) Ω := by
    intro x hx
    exact ((((hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m:=∞) (by simp)).clm_apply
      contDiffAt_const).continuousAt).continuousWithinAt
  have hdsrc : ContinuousOn (fun x=> -(∑i:Fin 2,partialDeriv i R x/R x*partialDeriv i p x)) Ω := by
    have H(i:Fin 2) : ContinuousOn (fun x=>partialDeriv i R x/R x*partialDeriv i p x) Ω :=
      ((hdcont hRs i).div hRs.continuousOn (fun x hx=>(hpos x hx).ne')).mul (hdcont hps i)
    simp only [Fin.sum_univ_two]
    exact ((H 0).add (H 1)).neg
  refine ⟨hRs,hps,?_,smooth_weak_poisson_pointwise_on hΩ hps hdsrc hpw⟩
  exact smooth_weak_poisson_pointwise_on hΩ hRs continuousOn_const
    (fun φ hφ=>by simpa using hRw φ hφ)

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
