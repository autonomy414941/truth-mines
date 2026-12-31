/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.LinkSourceCovariance
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteLatticeDifferences

/-!
# Exact finite-volume Fourier covariance of the free Maxwell field

The mean-zero Poisson solution is the actual solution of the real
linear equation; the finite DFT computes its eigenvalues and Parseval
pairing. No independent surrogate Gaussian field is introduced.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem finiteLatticeFourier_neg (f : Site4D L→ℂ) (q : Site4D L) :
    finiteLatticeFourier (-f) q= -finiteLatticeFourier f q := by
  simp [finiteLatticeFourier,neg_mul,Finset.sum_neg_distrib]

def realLinkFourier (J : NoncompactGaugeConfig L) (q : Site4D L) (ν : Fin 4) : ℂ :=
  finiteLatticeFourier (fun x ↦ (J (x,ν):ℂ)) q

theorem realLinkFourier_zero (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν,∑ x : Site4D L,J (x,ν)=0) (ν : Fin 4) :
    realLinkFourier J 0 ν=0 := by
  rw [realLinkFourier,finiteLatticeFourier_zero]
  exact_mod_cast hJ ν

theorem realLinkFourier_sourcePotential (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν,∑ x : Site4D L,J (x,ν)=0) (q : Site4D L) (hq : q≠0) (ν : Fin 4) :
    realLinkFourier (sourcePotential J hJ) q ν =
      realLinkFourier J q ν/(finiteMomentumSq q:ℂ) := by
  have h := finiteLatticeFourier_laplacian (fun x ↦ sourcePotential J hJ (x,ν)) q
  simp_rw [sourcePotential_poisson J hJ ν] at h
  change finiteLatticeFourier (fun x ↦ ((-J (x,ν):ℝ):ℂ)) q =
    -(finiteMomentumSq q:ℂ)*realLinkFourier (sourcePotential J hJ) q ν at h
  push_cast at h
  rw [show (fun x : Site4D L ↦ -(J (x,ν):ℂ))= -(fun x ↦ (J (x,ν):ℂ)) from rfl,
    finiteLatticeFourier_neg,neg_mul,neg_inj] at h
  have hn : (finiteMomentumSq q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (finiteMomentumSq_pos q hq).ne'
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact h.symm

theorem sourcePotential_spectral_pair (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν,∑ x : Site4D L,J (x,ν)=0) (q : Site4D L) (ν : Fin 4) :
    realLinkFourier J q ν*star (realLinkFourier (sourcePotential J hJ) q ν)=
      (((finiteMomentumSq q)⁻¹*Complex.normSq (realLinkFourier J q ν):ℝ):ℂ) := by
  by_cases hq : q=0
  · subst q
    rw [realLinkFourier_zero J hJ]
    simp
  · rw [realLinkFourier_sourcePotential J hJ q hq ν]
    change realLinkFourier J q ν*(starRingEnd ℂ) (realLinkFourier J q ν/(finiteMomentumSq q:ℂ))=_
    rw [map_div₀,Complex.conj_ofReal,← mul_div_assoc,Complex.mul_conj]
    push_cast
    ring

theorem sourcePotential_parseval (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν,∑ x : Site4D L,J (x,ν)=0) (ν : Fin 4) :
    (∑ x : Site4D L,J (x,ν)*sourcePotential J hJ (x,ν)) =
      (Fintype.card (Site4D L):ℝ)⁻¹*
        ∑ q : Site4D L,(finiteMomentumSq q)⁻¹*Complex.normSq (realLinkFourier J q ν) := by
  have h := finiteLatticeFourier_cross_parseval (fun x ↦ (J (x,ν):ℂ))
    (fun x ↦ (sourcePotential J hJ (x,ν):ℂ))
  change (∑ q : Site4D L,realLinkFourier J q ν*star (realLinkFourier (sourcePotential J hJ) q ν))=_ at h
  simp_rw [sourcePotential_spectral_pair,← starRingEnd_apply,Complex.conj_ofReal] at h
  have hcard : (Fintype.card (Site4D L):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply Complex.ofReal_injective
  push_cast
  have hc : (Fintype.card (Site4D L):ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply (eq_inv_mul_iff_mul_eq₀ hc).mpr
  push_cast at h
  exact h.symm

theorem freeMaxwellSource_fourierVariance (e₀ : ℝ) (he : 0<e₀)
    (J : NoncompactGaugeConfig L) (hJ : ∀ ν,∑ x : Site4D L,J (x,ν)=0) :
    freeMaxwellExpectation L e₀ 1 (fun A ↦ (linkSourceLinear J A)^2)=
      (Fintype.card (Site4D L):ℝ)⁻¹*∑ q : Site4D L,(finiteMomentumSq q)⁻¹*
        ∑ ν : Fin 4,Complex.normSq (realLinkFourier J q ν) := by
  rw [freeMaxwellSource_variance e₀ he J hJ]
  change (∑ x : Site4D L,∑ ν : Fin 4,J (x,ν)*sourcePotential J hJ (x,ν))=_
  rw [Finset.sum_comm]
  simp_rw [sourcePotential_parseval J hJ,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Antisymmetrization and actual backward differences are the adjoint
of the frozen field-strength pairing. -/
def plaquetteLinkSource (c : Site4D L→Fin 4→Fin 4→ℝ) : NoncompactGaugeConfig L :=
  fun p ↦ -gaugeDivergence (fun e : Link4D L ↦ c e.1 e.2 p.2-c e.1 p.2 e.2) p.1

theorem plaquetteLinkSource_mean (c : Site4D L→Fin 4→Fin 4→ℝ) (ν : Fin 4) :
    ∑ x : Site4D L,plaquetteLinkSource c (x,ν)=0 := by
  change (∑ x : Site4D L,-gaugeDivergence (fun e : Link4D L ↦ c e.1 e.2 ν-c e.1 ν e.2) x)=0
  rw [Finset.sum_neg_distrib]
  have h := siteSum_divergence (L := L) (fun e : Link4D L ↦ c e.1 e.2 ν-c e.1 ν e.2)
  change (∑ x : Site4D L,gaugeDivergence (fun e : Link4D L ↦ c e.1 e.2 ν-c e.1 ν e.2) x)=0 at h
  rw [h,neg_zero]

theorem plaquetteLinkSource_pair (c : Site4D L→Fin 4→Fin 4→ℝ) (A : NoncompactGaugeConfig L) :
    linkSourceLinear (plaquetteLinkSource c) A=fieldStrengthPairing c A := by
  change (∑ x : Site4D L,∑ ν : Fin 4,
    -gaugeDivergence (fun e : Link4D L ↦ c e.1 e.2 ν-c e.1 ν e.2) x*A (x,ν))=_
  calc
    _ = ∑ ν : Fin 4,∑ x : Site4D L,∑ μ : Fin 4,
      (c x μ ν-c x ν μ)*fwdDiff μ (fun y ↦ A (y,ν)) x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ν _
      simp_rw [neg_mul,Finset.sum_neg_distrib]
      exact (sum_gradient_mul (L := L)
        (fun e : Link4D L ↦ c e.1 e.2 ν-c e.1 ν e.2) (fun x ↦ A (x,ν))).symm
    _ = _ := by
      rw [Finset.sum_comm]
      unfold fieldStrengthPairing fieldStrength
      apply Finset.sum_congr rfl
      intro x _
      simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_comm


def finiteAntisymPlaquetteFourier (c : Site4D L→Fin 4→Fin 4→ℝ)
    (q : Site4D L) (μ ν : Fin 4) : ℂ :=
  finiteLatticeFourier (fun x ↦ ((c x μ ν-c x ν μ:ℝ):ℂ)) q

theorem plaquetteLinkSource_fourier (c : Site4D L→Fin 4→Fin 4→ℝ) (q : Site4D L) (ν : Fin 4) :
    realLinkFourier (plaquetteLinkSource c) q ν=
      ∑ μ : Fin 4,star (finiteWavehat q μ)*finiteAntisymPlaquetteFourier c q μ ν := by
  unfold realLinkFourier plaquetteLinkSource
  simp only [Complex.ofReal_neg]
  rw [show (fun x : Site4D L ↦ -(gaugeDivergence (fun e : Link4D L ↦ c e.1 e.2 ν-c e.1 ν e.2) x:ℂ))=
      -(fun x ↦ (gaugeDivergence (fun e : Link4D L ↦ c e.1 e.2 ν-c e.1 ν e.2) x:ℂ)) from rfl,
    finiteLatticeFourier_neg]
  unfold gaugeDivergence
  push_cast
  rw [finiteLatticeFourier_sum]
  simp_rw [finiteLatticeFourier_bwdDiff,neg_mul,Finset.sum_neg_distrib,neg_neg,finiteAntisymPlaquetteFourier]

theorem freeMaxwellFieldStrength_fourierVariance (e₀ : ℝ) (he : 0<e₀)
    (c : Site4D L→Fin 4→Fin 4→ℝ) :
    freeMaxwellExpectation L e₀ 1 (fun A ↦ (fieldStrengthPairing c A)^2)=
      (Fintype.card (Site4D L):ℝ)⁻¹*
        ∑ q : Site4D L,(finiteMomentumSq q)⁻¹*∑ ν : Fin 4,
          Complex.normSq (∑ μ : Fin 4,star (finiteWavehat q μ)*finiteAntisymPlaquetteFourier c q μ ν) := by
  rw [show (fun A : NoncompactGaugeConfig L ↦ (fieldStrengthPairing c A)^2)=
      fun A ↦ (linkSourceLinear (plaquetteLinkSource c) A)^2 from by
        funext A; rw [plaquetteLinkSource_pair]]
  rw [freeMaxwellSource_fourierVariance e₀ he _ (plaquetteLinkSource_mean c)]
  simp_rw [plaquetteLinkSource_fourier]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
