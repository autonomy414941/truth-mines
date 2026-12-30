/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveExpectedKernelMoments

/-! # Normalized expectations of the massive Hessian Schur bounds -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter Topology Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ,NeZero (L μ)]

theorem wilsonWardDensityError_nonneg (L : Fin 4→ℕ) (κmax : ℝ) (hκ0 : 0≤κmax) (Nf : ℕ) :
    0≤wilsonWardDensityError L κmax Nf := by
  unfold wilsonWardDensityError wilsonWardTailConst
  positivity

theorem staggeredWardDensityError_nonneg (L : Fin 4→ℕ) (mmin : ℝ) (hmmin : 0<mmin) (Nf : ℕ) :
    0≤staggeredWardDensityError L mmin Nf := by
  unfold staggeredWardDensityError staggeredWardTailConst
  positivity

theorem wilsonIntegratedHessian_regularized_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (θ : Ω→NoncompactGaugeConfig L)
    (hL : ∀ i,4≤L i) (hEven : ∀ i,2∣L i)
    (κ κmax : ℝ) (hκ : |κ|≤κmax) (hκmax : κmax<1/8) (Nf : ℕ)
    (hI : ∀ i j z,Integrable (fun A ↦ averagedLinkKernel (wilsonLinkHessian κ Nf (θ A)) i j z) μ)
    (hR : ∀ i j z,(∫ A,averagedLinkKernel (wilsonLinkHessian κ Nf (θ A)) i j (midpointReverse j i z) ∂μ)=
      ∫ A,averagedLinkKernel (wilsonLinkHessian κ Nf (θ A)) i j z ∂μ)
    (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) :
    latticeKernelQuadratic (fun i j z ↦ ∫ A,averagedLinkKernel (wilsonLinkHessian κ Nf (θ A)) i j z ∂μ)
      (regularizedSourcePotential δ hδ J) ≤
      (wilsonInfraredVacuumPolarizationConst Nf κmax+wilsonWardDensityError L κmax Nf/δ)*
        regularizedSourceQuadratic δ hδ J := by
  let F (A : Ω) := averagedLinkKernel (wilsonLinkHessian κ Nf (θ A))
  let K (i j : Fin 4) (z : Site4D L) := ∫ A,F A i j z ∂μ
  let I : ℝ := 16*(1+8*κmax)^2/(1-8*κmax)^4
  let C : ℝ := (2*(Nf:ℝ))*(2*κmax)^2
  let b : ℝ := 2/(1+8*κmax)
  let B : ℝ := wilsonWardTailConst κmax Nf*∑ ν : Fin 4,(L ν:ℝ)*b^(-(L ν:ℤ))
  have hκ0 : 0≤κmax := (abs_nonneg κ).trans hκ
  have hb : 0<b := by unfold b; positivity
  have hB : 0≤B := by unfold B wilsonWardTailConst; positivity
  have hc : 0≤wilsonInfraredVacuumPolarizationConst Nf κmax := by unfold wilsonInfraredVacuumPolarizationConst; positivity
  have hC : 23*C*I≤wilsonInfraredVacuumPolarizationConst Nf κmax := by
    unfold C I wilsonInfraredVacuumPolarizationConst
    have he : 23*((2*(Nf:ℝ))*(2*κmax)^2)*(16*(1+8*κmax)^2/(1-8*κmax)^4)=
        46*((8*κmax)^2*(1+8*κmax)^2/(1-8*κmax)^4*(Nf:ℝ)) := by ring
    rw [he]
    calc
      _ ≤ 96*((8*κmax)^2*(1+8*κmax)^2/(1-8*κmax)^4*(Nf:ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have hMom (i j : Fin 4) : ∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|K i j z|≤
      C*(if i=j then 4 else 14/3)*I :=
    integratedKernel_moment_le μ F hI I C (fun A i j ↦ wilsonAveragedHessian_moment_le hL hEven κ κmax hκ hκmax Nf (θ A) i j) i j
  have hRow (i j : Fin 4) : |∑ z : Site4D L,K i j z|≤B := by
    refine (integratedKernel_rowSum_le μ F hI
      (fun ν ↦ wilsonWardTailConst κmax Nf*((L ν:ℝ)*b^(-(L ν:ℤ)))) (fun A i j ↦ ?_) i j).trans ?_
    · simpa only [F,b,mul_assoc] using wilsonAveragedHessian_rowSum_bound hL hEven κ κmax hκ hκmax Nf (θ A) i j
    · apply mul_le_mul_of_nonneg_left _ (by unfold wilsonWardTailConst; positivity)
      exact Finset.single_le_sum (f := fun ν : Fin 4 ↦ (L ν:ℝ)*b^(-(L ν:ℤ))) (fun i _ ↦ by positivity) (Finset.mem_univ j)
  have h := actualKernelQuadratic_regularized_bound K hR I C B _ hC hc hB hMom hRow δ hδ J
  have he : 4*B=wilsonWardDensityError L κmax Nf := by unfold B b wilsonWardDensityError; ring
  rw [he] at h
  exact h

theorem staggeredIntegratedHessian_regularized_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (θ : Ω→NoncompactGaugeConfig L)
    (hL : ∀ i,4≤L i) (hEven : ∀ i,2∣L i)
    (m mmin : ℝ) (hmmin : 0<mmin) (hm : mmin≤m) (Nf : ℕ)
    (hI : ∀ i j z,Integrable (fun A ↦ averagedLinkKernel (staggeredLinkHessian m Nf (θ A)) i j z) μ)
    (hR : ∀ i j z,(∫ A,averagedLinkKernel (staggeredLinkHessian m Nf (θ A)) i j (midpointReverse j i z) ∂μ)=
      ∫ A,averagedLinkKernel (staggeredLinkHessian m Nf (θ A)) i j z ∂μ)
    (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) :
    latticeKernelQuadratic (fun i j z ↦ ∫ A,averagedLinkKernel (staggeredLinkHessian m Nf (θ A)) i j z ∂μ)
      (regularizedSourcePotential δ hδ J) ≤
      (staggeredInfraredVacuumPolarizationConst Nf mmin+staggeredWardDensityError L mmin Nf/δ)*
        regularizedSourceQuadratic δ hδ J := by
  let F (A : Ω) := averagedLinkKernel (staggeredLinkHessian m Nf (θ A))
  let K (i j : Fin 4) (z : Site4D L) := ∫ A,F A i j z ∂μ
  let I : ℝ := 4*(mmin+8)^2/mmin^4
  let C : ℝ := (Nf:ℝ)/4
  let b : ℝ := 1+mmin/8
  let B : ℝ := staggeredWardTailConst mmin Nf*∑ ν : Fin 4,(L ν:ℝ)*b^(-(L ν:ℤ))
  have hb : 0<b := by unfold b; positivity
  have hB : 0≤B := by unfold B staggeredWardTailConst; positivity
  have hc : 0≤staggeredInfraredVacuumPolarizationConst Nf mmin := by unfold staggeredInfraredVacuumPolarizationConst; positivity
  have hC : 23*C*I≤staggeredInfraredVacuumPolarizationConst Nf mmin := by
    unfold C I staggeredInfraredVacuumPolarizationConst
    have he : 23*((Nf:ℝ)/4)*(4*(mmin+8)^2/mmin^4)=
        23*((mmin+8)^2/mmin^4*(Nf:ℝ)) := by ring
    rw [he]
    calc
      _ ≤ 24*((mmin+8)^2/mmin^4*(Nf:ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have hMom (i j : Fin 4) : ∑ z : Site4D L,(periodicSiteL1Distance z 0:ℝ)^2*|K i j z|≤
      C*(if i=j then 4 else 14/3)*I :=
    integratedKernel_moment_le μ F hI I C (fun A i j ↦ staggeredAveragedHessian_moment_le hL hEven m mmin hmmin hm Nf (θ A) i j) i j
  have hRow (i j : Fin 4) : |∑ z : Site4D L,K i j z|≤B := by
    refine (integratedKernel_rowSum_le μ F hI
      (fun ν ↦ staggeredWardTailConst mmin Nf*((L ν:ℝ)*b^(-(L ν:ℤ)))) (fun A i j ↦ ?_) i j).trans ?_
    · simpa only [F,b,mul_assoc] using staggeredAveragedHessian_rowSum_bound hL hEven m mmin hmmin hm Nf (θ A) i j
    · apply mul_le_mul_of_nonneg_left _ (by unfold staggeredWardTailConst; positivity)
      exact Finset.single_le_sum (f := fun ν : Fin 4 ↦ (L ν:ℝ)*b^(-(L ν:ℤ))) (fun i _ ↦ by positivity) (Finset.mem_univ j)
  have h := actualKernelQuadratic_regularized_bound K hR I C B _ hC hc hB hMom hRow δ hδ J
  have he : 4*B=staggeredWardDensityError L mmin Nf := by unfold B b staggeredWardDensityError; ring
  rw [he] at h
  exact h

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
