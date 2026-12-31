/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveIntegratedHessianBound
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveExpectedHessianCovariance

/-! # The genuine Gibbs Hessian in the massive regularized Maxwell estimate -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ,NeZero (L μ)]

theorem wilsonMassiveExpectedHessian_regularized_le
    (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (κ κmax : ℝ) (hκ : |κ|≤κmax) (hκmax : κmax<1/8) (Nf : ℕ)
    (e₀ : ℝ) (he : 0<e₀) (δ : ℝ) (hδ : 0<δ) (c : Site4D L→Fin 4→Fin 4→ℝ) :
    wilsonExpectation L (2*Nf) κ e₀ 1
      (massiveFermionSecond (wilsonEffectiveAction κ Nf) e₀
        (regularizedSourcePotential δ hδ (plaquetteLinkSource c)))≤
      (wilsonInfraredVacuumPolarizationConst Nf κmax+wilsonWardDensityError L κmax Nf/δ)*
        regularizedSourceQuadratic δ hδ (plaquetteLinkSource c) := by
  have hSize (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hSide (i : Fin 4) : 1<L i := by have := hSize i; omega
  have hEven (i : Fin 4) : 2∣L i := ⟨2*K i,by rw [hL]; omega⟩
  have hκ' := hκ.trans_lt hκmax
  have hZ := wilsonPartition_positive_of_haar K hK hL Nf κ e₀ 1 he one_pos
  let μ := wilsonMassiveLinkProbability (L := L) κ Nf e₀ 1 he one_pos
  have hI (i j : Fin 4) (z : Site4D L) :
      Integrable (fun A ↦ averagedLinkKernel (wilsonLinkHessian κ Nf (e₀ • A)) i j z)
        (μ : Measure (NoncompactGaugeConfig L)) :=
    wilsonAveragedLinkHessian_integrable κ hκ' Nf e₀ 1 he one_pos hZ i j z
  have heq (i j : Fin 4) (z : Site4D L) :
      wilsonExpectedHessianKernel κ Nf e₀ 1 i j z=
        ∫ A,averagedLinkKernel (wilsonLinkHessian κ Nf (e₀ • A)) i j z ∂(μ : Measure (NoncompactGaugeConfig L)) :=
    wilsonExpectedHessianKernel_eq_integral κ Nf e₀ 1 he one_pos hZ i j z
  have hR (i j : Fin 4) (z : Site4D L) :
      (∫ A,averagedLinkKernel (wilsonLinkHessian κ Nf (e₀ • A)) i j (midpointReverse j i z) ∂(μ : Measure (NoncompactGaugeConfig L)))=
        ∫ A,averagedLinkKernel (wilsonLinkHessian κ Nf (e₀ • A)) i j z ∂(μ : Measure (NoncompactGaugeConfig L)) := by
    simp_rw [← heq]
    simpa only [midpointReverse,siteCoordinateUnit] using
      wilsonExpectedHessianKernel_midpoint hSide κ hκ' Nf e₀ 1 he one_pos hZ i j z
  have h := wilsonIntegratedHessian_regularized_bound (μ : Measure (NoncompactGaugeConfig L))
    (fun A ↦ e₀ • A) hSize hEven κ κmax hκ hκmax Nf hI hR δ hδ (plaquetteLinkSource c)
  have hF := wilsonExpectedHessianKernel_quadratic (hSide 0) κ hκ' Nf e₀ 1 he one_pos hZ
    (regularizedSourcePotential δ hδ (plaquetteLinkSource c))
  rw [hF]
  unfold latticeKernelQuadratic at h
  simp_rw [heq]
  exact h

theorem staggeredMassiveExpectedHessian_regularized_le
    (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (m mmin : ℝ) (hmmin : 0<mmin) (hm : mmin≤m) (Nf : ℕ) (hNf : 1≤Nf)
    (e₀ : ℝ) (he : 0<e₀) (δ : ℝ) (hδ : 0<δ) (c : Site4D L→Fin 4→Fin 4→ℝ) :
    staggeredExpectation L Nf m e₀ 1
      (massiveFermionSecond (staggeredEffectiveAction m Nf) e₀
        (regularizedSourcePotential δ hδ (plaquetteLinkSource c)))≤
      (staggeredInfraredVacuumPolarizationConst Nf mmin+staggeredWardDensityError L mmin Nf/δ)*
        regularizedSourceQuadratic δ hδ (plaquetteLinkSource c) := by
  have hSize (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hSide (i : Fin 4) : 1<L i := by have := hSize i; omega
  have hEven (i : Fin 4) : 2∣L i := ⟨2*K i,by rw [hL]; omega⟩
  have hm' := hmmin.trans_le hm
  have hZ := staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ 1 hm'.le he one_pos
  let μ := staggeredMassiveLinkProbability hEven m hm' Nf e₀ 1 he one_pos
  have hI (i j : Fin 4) (z : Site4D L) :
      Integrable (fun A ↦ averagedLinkKernel (staggeredLinkHessian m Nf (e₀ • A)) i j z)
        (μ : Measure (NoncompactGaugeConfig L)) :=
    staggeredAveragedLinkHessian_integrable hEven m hm' Nf e₀ 1 he one_pos hZ i j z
  have heq (i j : Fin 4) (z : Site4D L) :
      staggeredExpectedHessianKernel m Nf e₀ 1 i j z=
        ∫ A,averagedLinkKernel (staggeredLinkHessian m Nf (e₀ • A)) i j z ∂(μ : Measure (NoncompactGaugeConfig L)) :=
    staggeredExpectedHessianKernel_eq_integral hEven m hm' Nf e₀ 1 he one_pos hZ i j z
  have hR (i j : Fin 4) (z : Site4D L) :
      (∫ A,averagedLinkKernel (staggeredLinkHessian m Nf (e₀ • A)) i j (midpointReverse j i z) ∂(μ : Measure (NoncompactGaugeConfig L)))=
        ∫ A,averagedLinkKernel (staggeredLinkHessian m Nf (e₀ • A)) i j z ∂(μ : Measure (NoncompactGaugeConfig L)) := by
    simp_rw [← heq]
    simpa only [midpointReverse,siteCoordinateUnit] using
      staggeredExpectedHessianKernel_midpoint hSide hEven m hm' Nf e₀ 1 he one_pos hZ i j z
  have h := staggeredIntegratedHessian_regularized_bound (μ : Measure (NoncompactGaugeConfig L))
    (fun A ↦ e₀ • A) hSize hEven m mmin hmmin hm Nf hI hR δ hδ (plaquetteLinkSource c)
  have hF := staggeredExpectedHessianKernel_quadratic (hSide 0) hEven m hm' Nf e₀ 1 he one_pos hZ
    (regularizedSourcePotential δ hδ (plaquetteLinkSource c))
  rw [hF]
  unfold latticeKernelQuadratic at h
  simp_rw [heq]
  exact h

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
