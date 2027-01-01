/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicDensityDriftBootstrap
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicDensityDriftBootstrap
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # Genuine interior regularity for the positive-density static system

Three actual scalar fields form a Euclidean triple. The nonlinear
first-jet source is smooth where the density value is positive.
The existing finite semilinear bootstrap and local weak uniqueness
give the genuine smooth pointwise equations, using only the stipulated
interior C¹ and Hölder first derivatives and compact tests.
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

private def staticJetDomain : Set (SemilinearJet 3) := {J|0<J.1 0}

private def staticJetQ (Λ Dstar:ℝ)(J:SemilinearJet 3) : ℝ :=
  2*Λ*Dstar*Real.exp (2*J.1 2)

private def staticJetDrift (J:SemilinearJet 3) : ℝ :=
  ∑i:Fin 2,(J.2 (stdBasis i)) 0/J.1 0*(J.2 (stdBasis i)) 1

private def staticJetSq (J:SemilinearJet 3) : ℝ :=
  ∑i:Fin 2,((J.2 (stdBasis i)) 1)^2

private def staticJetRHS (Λ Dstar:ℝ)(J:SemilinearJet 3) : SemilinearField 3 :=
  (-(staticJetQ Λ Dstar J)*J.1 0) • stdBasis (0:Fin 3) +
  (-staticJetDrift J-staticJetQ Λ Dstar J/2) • stdBasis (1:Fin 3) +
  (staticJetDrift J-staticJetSq J) • stdBasis (2:Fin 3)

private theorem static_value_smooth (i:Fin 3) :
    ContDiff ℝ ∞ (fun J:SemilinearJet 3=>J.1 i) :=
  ((EuclideanSpace.proj (𝕜:=ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (SemilinearField 3) (Plane→L[ℝ]SemilinearField 3))).contDiff

private theorem static_derivative_smooth (i:Fin 2)(j:Fin 3) :
    ContDiff ℝ ∞ (fun J:SemilinearJet 3=>(J.2 (stdBasis i)) j) :=
  (((EuclideanSpace.proj (𝕜:=ℝ) j).comp
    (ContinuousLinearMap.apply ℝ (SemilinearField 3) (stdBasis i))).comp
    (ContinuousLinearMap.snd ℝ (SemilinearField 3) (Plane→L[ℝ]SemilinearField 3))).contDiff

private theorem staticJetDomain_open : IsOpen staticJetDomain :=
  isOpen_lt continuous_const (static_value_smooth 0).continuous

private theorem staticJetRHS_smooth (Λ Dstar:ℝ) :
    ContDiffOn ℝ ∞ (staticJetRHS Λ Dstar) staticJetDomain := by
  have hne(J:SemilinearJet 3)(hJ:J∈staticJetDomain) : J.1 0≠0 :=
    (show 0<J.1 0 from hJ).ne'
  have hQ : ContDiffOn ℝ ∞ (staticJetQ Λ Dstar) staticJetDomain :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (static_value_smooth 2)))).contDiffOn
  have hDrift : ContDiffOn ℝ ∞ staticJetDrift staticJetDomain :=
    ContDiffOn.sum (fun i _=>(((static_derivative_smooth i 0).contDiffOn.div
      (static_value_smooth 0).contDiffOn hne).mul (static_derivative_smooth i 1).contDiffOn))
  have hSq : ContDiffOn ℝ ∞ staticJetSq staticJetDomain :=
    ContDiffOn.sum (fun i _=>((static_derivative_smooth i 1).pow 2).contDiffOn)
  exact (((hQ.neg.mul (static_value_smooth 0).contDiffOn).smul contDiffOn_const).add
    ((hDrift.neg.sub (hQ.div_const 2)).smul contDiffOn_const)).add
    ((hDrift.sub hSq).smul contDiffOn_const)

/-- Interior smoothness and actual pointwise equations of the
positive-density static three-field weak system. The actual weak
equations and local Hölder first derivatives are explicit hypotheses;
no convergence, limiting density, or edge regularity is inferred. -/
theorem positive_density_static_weak_smooth {Ω:Set Plane} (hΩ:IsOpen Ω)
    {Λ Dstar:ℝ} (_hΛ:0<Λ)(_hD:0<Dstar) (q p σ:Plane→ℝ)
    (hq:ContDiffOn ℝ 1 q Ω)(hp:ContDiffOn ℝ 1 p Ω)(hσ:ContDiffOn ℝ 1 σ Ω)
    (hpos:∀x∈Ω,0<q x)
    (hlocal:∀z∈Ω,∃r>0,closedBall z r⊆Ω∧∃Cq Cp Cσ:ℝ≥0,
      HolderOnWith Cq (1/3:ℝ≥0) (fderiv ℝ q) (closedBall z r)∧
      HolderOnWith Cp (1/3:ℝ≥0) (fderiv ℝ p) (closedBall z r)∧
      HolderOnWith Cσ (1/3:ℝ≥0) (fderiv ℝ σ) (closedBall z r))
    (hqweak:∀φ,IsSmoothTestOn Ω φ→
      (∫x,q x*Laplacian.laplacian φ x)=
        ∫x,(-(2*Λ*Dstar*Real.exp (2*σ x))*q x)*φ x)
    (hpweak:∀φ,IsSmoothTestOn Ω φ→
      (∫x,p x*Laplacian.laplacian φ x)=
        ∫x,(-(∑i:Fin 2,partialDeriv i q x/q x*partialDeriv i p x)-
          2*Λ*Dstar*Real.exp (2*σ x)/2)*φ x)
    (hσweak:∀φ,IsSmoothTestOn Ω φ→
      (∫x,σ x*Laplacian.laplacian φ x)=
        ∫x,((∑i:Fin 2,partialDeriv i q x/q x*partialDeriv i p x)-
          ∑i:Fin 2,(partialDeriv i p x)^2)*φ x) :
    ContDiffOn ℝ ∞ q Ω∧ContDiffOn ℝ ∞ p Ω∧ContDiffOn ℝ ∞ σ Ω∧
      (∀x∈Ω,Laplacian.laplacian q x=-(2*Λ*Dstar*Real.exp (2*σ x))*q x)∧
      (∀x∈Ω,Laplacian.laplacian p x= -(∑i:Fin 2,partialDeriv i q x/q x*partialDeriv i p x)-
        2*Λ*Dstar*Real.exp (2*σ x)/2)∧
      (∀x∈Ω,Laplacian.laplacian σ x=(∑i:Fin 2,partialDeriv i q x/q x*partialDeriv i p x)-
        ∑i:Fin 2,(partialDeriv i p x)^2) := by
  let v0 : SemilinearField 3 := stdBasis (0:Fin 3)
  let v1 : SemilinearField 3 := stdBasis (1:Fin 3)
  let v2 : SemilinearField 3 := stdBasis (2:Fin 3)
  let u(x:Plane) : SemilinearField 3 := q x • v0+p x • v1+σ x • v2
  have hu : ContDiffOn ℝ 1 u Ω :=
    ((hq.smul contDiffOn_const).add (hp.smul contDiffOn_const)).add (hσ.smul contDiffOn_const)
  have u0(x:Plane) : u x 0=q x := by simp [u,v0,v1,v2,stdBasis]
  have u1(x:Plane) : u x 1=p x := by simp [u,v0,v1,v2,stdBasis]
  have u2(x:Plane) : u x 2=σ x := by simp [u,v0,v1,v2,stdBasis]
  have huD(x:Plane)(hx:x∈Ω) : fderiv ℝ u x=
      (fderiv ℝ q x).smulRight v0+(fderiv ℝ p x).smulRight v1+
        (fderiv ℝ σ x).smulRight v2 := by
    have A := ((hq.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have B := ((hp.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have C := ((hσ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    exact (((A.smul_const v0).add (B.smul_const v1)).add (C.smul_const v2)).fderiv
  have hd0(x:Plane)(hx:x∈Ω)(i:Fin 2) :
      (fderiv ℝ u x (stdBasis i)) 0=partialDeriv i q x := by
    rw [huD x hx];simp [v0,v1,v2,stdBasis,partialDeriv]
  have hd1(x:Plane)(hx:x∈Ω)(i:Fin 2) :
      (fderiv ℝ u x (stdBasis i)) 1=partialDeriv i p x := by
    rw [huD x hx];simp [v0,v1,v2,stdBasis,partialDeriv]
  have hulocal : ∀z∈Ω,∃r>0,closedBall z r⊆Ω∧∃C:ℝ≥0,
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall z r) := by
    intro z hz
    obtain ⟨r,hr,hsub,Cq,Cp,Cσ,hCq,hCp,hCσ⟩:=hlocal z hz
    refine ⟨r,hr,hsub,Cq+Cp+Cσ,?_⟩
    apply holder_from_dist
    intro x hx y hy
    have A := hCq.dist_le hx hy
    have B := hCp.dist_le hx hy
    have C := hCσ.dist_le hx hy
    rw [dist_eq_norm] at A B C
    rw [huD x (hsub hx),huD y (hsub hy),dist_eq_norm]
    have e :
        ((fderiv ℝ q x).smulRight v0+(fderiv ℝ p x).smulRight v1+(fderiv ℝ σ x).smulRight v2)-
          ((fderiv ℝ q y).smulRight v0+(fderiv ℝ p y).smulRight v1+(fderiv ℝ σ y).smulRight v2)=
        (fderiv ℝ q x-fderiv ℝ q y).smulRight v0+
          (fderiv ℝ p x-fderiv ℝ p y).smulRight v1+(fderiv ℝ σ x-fderiv ℝ σ y).smulRight v2 := by
      ext a i
      simp only [add_apply,sub_apply,ContinuousLinearMap.smulRight_apply,
        PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have n0 : ‖v0‖=1 := by simp [v0,stdBasis]
    have n1 : ‖v1‖=1 := by simp [v1,stdBasis]
    have n2 : ‖v2‖=1 := by simp [v2,stdBasis]
    rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply,
      ContinuousLinearMap.norm_smulRight_apply,n0,n1,n2,mul_one,mul_one,mul_one]
    exact (add_le_add (add_le_add A B) C).trans_eq (by push_cast;ring)
  have hmap(x:Plane)(hx:x∈Ω) : actualSemilinearJet u x∈staticJetDomain := by
    change 0<u x 0
    rw [u0];exact hpos x hx
  let F := staticJetRHS Λ Dstar
  let fq(x:Plane) := -(2*Λ*Dstar*Real.exp (2*σ x))*q x
  let fp(x:Plane) := -(∑i:Fin 2,partialDeriv i q x/q x*partialDeriv i p x)-
      2*Λ*Dstar*Real.exp (2*σ x)/2
  let fs(x:Plane) := (∑i:Fin 2,partialDeriv i q x/q x*partialDeriv i p x)-
      ∑i:Fin 2,(partialDeriv i p x)^2
  have hjQ(x:Plane) : staticJetQ Λ Dstar (actualSemilinearJet u x)=
      2*Λ*Dstar*Real.exp (2*σ x) := by
    simp only [staticJetQ,actualSemilinearJet,u2]
  have hjD(x:Plane)(hx:x∈Ω) : staticJetDrift (actualSemilinearJet u x)=
      ∑i:Fin 2,partialDeriv i q x/q x*partialDeriv i p x := by
    simp only [staticJetDrift,actualSemilinearJet,hd0 x hx,hd1 x hx,u0]
  have hjS(x:Plane)(hx:x∈Ω) : staticJetSq (actualSemilinearJet u x)=
      ∑i:Fin 2,(partialDeriv i p x)^2 := by
    simp only [staticJetSq,actualSemilinearJet,hd1 x hx]
  have s0(x:Plane) : F (actualSemilinearJet u x) 0=fq x := by
    have H(J:SemilinearJet 3) : F J 0=-(staticJetQ Λ Dstar J)*J.1 0 := by simp [F,staticJetRHS,stdBasis]
    rw [H,hjQ];simp only [actualSemilinearJet,u0,fq]
  have s1(x:Plane)(hx:x∈Ω) : F (actualSemilinearJet u x) 1=fp x := by
    have H(J:SemilinearJet 3) : F J 1=-staticJetDrift J-staticJetQ Λ Dstar J/2 := by simp [F,staticJetRHS,stdBasis]
    rw [H,hjQ,hjD x hx]
  have s2(x:Plane)(hx:x∈Ω) : F (actualSemilinearJet u x) 2=fs x := by
    have H(J:SemilinearJet 3) : F J 2=staticJetDrift J-staticJetSq J := by simp [F,staticJetRHS,stdBasis]
    rw [H,hjD x hx,hjS x hx]
  have hw(i:Fin 3)(φ:Plane→ℝ)(hφ:IsSmoothTestOn Ω φ) :
      (∫x,u x i*Laplacian.laplacian φ x)=∫x,F (actualSemilinearJet u x) i*φ x := by
    have hi : i=0∨i=1∨i=2 := by omega
    rcases hi with rfl|rfl|rfl
    · simp only [u0,s0];exact hqweak φ hφ
    · simp only [u1]
      refine (hpweak φ hφ).trans ?_
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx:x∈Ω
      · rw [s1 x hx]
      · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (hφ.2.2 h))
        rw [hz,mul_zero,mul_zero]
    · simp only [u2]
      refine (hσweak φ hφ).trans ?_
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx:x∈Ω
      · rw [s2 x hx]
      · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h=>hx (hφ.2.2 h))
        rw [hz,mul_zero,mul_zero]
  have hus : ContDiffOn ℝ ∞ u Ω := local_semilinear_weak_contDiffOn hΩ
    staticJetDomain_open (staticJetRHS_smooth Λ Dstar)
    (by norm_num :0<(1/3:ℝ≥0)) (by norm_num :(1/3:ℝ≥0)<1) hu hulocal hmap hw
  have hqs : ContDiffOn ℝ ∞ q Ω :=
    ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).contDiff.comp_contDiffOn hus).congr
      (fun x _=>(u0 x).symm)
  have hps : ContDiffOn ℝ ∞ p Ω :=
    ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 3)).contDiff.comp_contDiffOn hus).congr
      (fun x _=>(u1 x).symm)
  have hσs : ContDiffOn ℝ ∞ σ Ω :=
    ((EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).contDiff.comp_contDiffOn hus).congr
      (fun x _=>(u2 x).symm)
  have hFc : ContinuousOn (fun x=>F (actualSemilinearJet u x)) Ω :=
    (staticJetRHS_smooth Λ Dstar).continuousOn.comp
      (actualSemilinearJet_continuousOn hΩ hu) hmap
  have hcomp(i:Fin 3) : ContinuousOn (fun x=>F (actualSemilinearJet u x) i) Ω :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp_continuousOn hFc
  have hcq : ContinuousOn fq Ω := (hcomp 0).congr (fun x _=>(s0 x).symm)
  have hcp : ContinuousOn fp Ω := (hcomp 1).congr (fun x hx=>(s1 x hx).symm)
  have hcσ : ContinuousOn fs Ω := (hcomp 2).congr (fun x hx=>(s2 x hx).symm)
  exact ⟨hqs,hps,hσs,smooth_weak_poisson_pointwise_on hΩ hqs hcq hqweak,
    smooth_weak_poisson_pointwise_on hΩ hps hcp hpweak,
    smooth_weak_poisson_pointwise_on hΩ hσs hcσ hσweak⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
