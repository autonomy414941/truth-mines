/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RegularizedMaxwellEnergy
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteBrillouinLimit

/-! # Aspect-ratio free residual variance bound -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def regularizedResidualSource (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) :
    NoncompactGaugeConfig L :=
  δ•regularizedSourcePotential δ hδ J

theorem regularizedSourcePotential_sum_zero (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν,∑ x : Site4D L,J (x,ν)=0) (ν : Fin 4) :
    ∑ x : Site4D L,regularizedSourcePotential δ hδ J (x,ν)=0 := by
  have h := congrFun (regularizedSourcePotential_mean δ hδ J hJ) ν
  change (∑ x : Site4D L,regularizedSourcePotential δ hδ J (x,ν))/(Fintype.card (Site4D L):ℝ)=0 at h
  exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast Fintype.card_ne_zero)

theorem regularizedResidualSource_mean (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν,∑ x : Site4D L,J (x,ν)=0) (ν : Fin 4) :
    ∑ x : Site4D L,regularizedResidualSource δ hδ J (x,ν)=0 := by
  unfold regularizedResidualSource
  simp_rw [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,regularizedSourcePotential_sum_zero δ hδ J hJ,mul_zero]

theorem regularizedResidualSource_fourier (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L)
    (q : Site4D L) (ν : Fin 4) :
    realLinkFourier (regularizedResidualSource δ hδ J) q ν=
      ((δ:ℂ)/((δ:ℂ)+(finiteMomentumSq q:ℂ)))*realLinkFourier J q ν := by
  unfold realLinkFourier regularizedResidualSource
  simp_rw [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,finiteLatticeFourier_const_mul]
  change (δ:ℂ)*realLinkFourier (regularizedSourcePotential δ hδ J) q ν=_
  rw [regularizedSourcePotential_fourier]
  unfold realLinkFourier
  ring

theorem regularizedResidualSource_normSq_fourier (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L)
    (q : Site4D L) (ν : Fin 4) :
    Complex.normSq (realLinkFourier (regularizedResidualSource δ hδ J) q ν)=
      (δ/(δ+finiteMomentumSq q))^2*Complex.normSq (realLinkFourier J q ν) := by
  rw [regularizedResidualSource_fourier,Complex.normSq_mul,← Complex.ofReal_add,
    ← Complex.ofReal_div,Complex.normSq_ofReal,pow_two]

theorem freeMaxwell_regularizedResidual_variance_le (δ : ℝ) (hδ : 0<δ)
    (e₀ : ℝ) (he : 0<e₀) (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν,∑ x : Site4D L,J (x,ν)=0) :
    freeMaxwellExpectation L e₀ 1 (fun A ↦ (linkSourceLinear (regularizedResidualSource δ hδ J) A)^2)≤
      freeMaxwellExpectation L e₀ 1 (fun A ↦ (linkSourceLinear J A)^2)-regularizedSourceQuadratic δ hδ J := by
  rw [freeMaxwellSource_fourierVariance e₀ he _ (regularizedResidualSource_mean δ hδ J hJ),
    freeMaxwellSource_fourierVariance e₀ he J hJ,regularizedSourceQuadratic_fourier,← mul_sub,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro q _
  by_cases hq : q=0
  · subst q
    simp [regularizedResidualSource_normSq_fourier,realLinkFourier_zero J hJ,finiteMomentumSq_zero]
  · simp_rw [regularizedResidualSource_normSq_fourier,← Finset.mul_sum]
    rw [← sub_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun ν _ ↦ Complex.normSq_nonneg _)
    have hp := finiteMomentumSq_pos q hq
    have hh : δ/(δ+finiteMomentumSq q)≤1 := (div_le_one (add_pos hδ hp)).mpr (by linarith)
    have heq : (finiteMomentumSq q)⁻¹-(δ+finiteMomentumSq q)⁻¹=
        (finiteMomentumSq q)⁻¹*(δ/(δ+finiteMomentumSq q)) := by field_simp [hp.ne',(add_pos hδ hp).ne']; ring
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
    rw [pow_two]
    exact mul_le_of_le_one_right (div_nonneg hδ.le (add_pos hδ hp).le) hh

theorem regularizedResidualSource_plaquette (δ : ℝ) (hδ : 0<δ) (c : Site4D L→Fin 4→Fin 4→ℝ)
    (A : NoncompactGaugeConfig L) :
    linkSourceLinear (regularizedResidualSource δ hδ (plaquetteLinkSource c)) A=
      fieldStrengthPairing (fun x μ ν ↦ δ*regularizedPlaquetteTest δ hδ c x μ ν) A := by
  unfold regularizedResidualSource
  rw [regularizedSourcePotential_plaquette]
  have h : linkSourceLinear (δ•plaquetteLinkSource (regularizedPlaquetteTest δ hδ c)) A=
      δ*linkSourceLinear (plaquetteLinkSource (regularizedPlaquetteTest δ hδ c)) A := by
    change (∑ x : Site4D L,∑ ν : Fin 4,(δ*plaquetteLinkSource (regularizedPlaquetteTest δ hδ c) (x,ν))*A (x,ν))=_
    simp_rw [mul_assoc,← Finset.mul_sum]
    rfl
  rw [h,plaquetteLinkSource_pair]
  unfold fieldStrengthPairing
  simp_rw [mul_assoc,← Finset.mul_sum]

theorem regularizedSource_norm_le (δ : ℝ) (hδ : 0<δ) (J : NoncompactGaugeConfig L) :
    δ*(∑ x : Site4D L,∑ ν : Fin 4,(regularizedSourcePotential δ hδ J (x,ν))^2)≤
      regularizedSourceQuadratic δ hδ J := by
  have h := regularizedMaxwell_energy_identity δ hδ J
  rw [maxwellAction_hodge] at h
  have hn : 0≤∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,
    (fwdDiff μ (fun y ↦ regularizedSourcePotential δ hδ J (y,ν)) x)^2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
