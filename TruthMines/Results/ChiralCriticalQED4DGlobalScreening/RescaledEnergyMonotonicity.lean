/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.LinkChargeRescaling
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteModelEnergyBounds

/-! # The rescaled physical Maxwell energy is nondecreasing in charge -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem fermionEnergy_gauge_independent (α : Fin 4) (M : ℕ)
    (μB : Measure (twoCutCoulomb (L := L) α M)) [Measure.IsAddHaarMeasure μB]
    (e₀ ξ ξ' : ℝ) (hξ : 0<ξ) (hξ' : 0<ξ')
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (hW0 : ∀ A,0≤W A)
    (hg : ∀ A χ,W (A+gaugeGradient χ)=W A) :
    fermionWeightedExpectation e₀ ξ W maxwellAction =
      fermionWeightedExpectation e₀ ξ' W maxwellAction := by
  have h := gaugeFixedNonnegativeIntegral_ratio_independent α M e₀ ξ ξ' hξ hξ' μB
    (fun A ↦ W A*maxwellAction A) W (hW.mul continuous_maxwellAction).measurable hW.measurable
    (fun A ↦ mul_nonneg (hW0 A) (maxwellAction_nonneg A)) hW0
    (fun A χ ↦ by rw [hg,maxwellAction_add_gradient]) hg
  simpa [fermionWeightedExpectation,shiftedFermionIntegral,mul_assoc] using h

theorem fermionWeightedEnergy_antitoneTilt (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (hN : 1<Fintype.card (Site4D L))
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ)
    (hC : ∀ A, |W A|≤C) (hW0 : ∀ A,0≤W A)
    (hZ : 0<shiftedFermionIntegral e₀ ξ W 0) (t : ℝ) (ht : 0≤t) :
    ((∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ A*W A*
          (maxwellAction A*Real.exp (-t*maxwellAction A)))/
        (∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ A*W A*
          Real.exp (-t*maxwellAction A)))≤fermionWeightedExpectation e₀ ξ W maxwellAction := by
  let ν := volume.restrict (zeroModeDomain L e₀)
  let w (A : NoncompactGaugeConfig L) := freeMaxwellBoltzmannWeight L ξ A*W A
  have hw (A : NoncompactGaugeConfig L) : 0≤w A := mul_nonneg (Real.exp_nonneg _) (hW0 A)
  have hm : Measurable w := ((continuous_freeMaxwellBoltzmannWeight ξ).mul hW).measurable
  have hi : Integrable w ν := freeWeight_mul_integrableOn e₀ ξ he hξ W hW C hC
  have hZ' : 0<∫ A,w A ∂ν := by simpa [ν,w,shiftedFermionIntegral] using hZ
  let μ := boltzmannProbabilityMeasure ν w hw hi
  let X : NoncompactGaugeConfig L→ℝ := maxwellAction
  have hX : Integrable X (μ : Measure _) :=
    normalizedBoltzmann_integrable_of_mul ν w hw hm hi hZ' X
      (fermionWeight_energy_integrable e₀ ξ he hξ hN W hW C hC hW0)
  let P (A : NoncompactGaugeConfig L) := Real.exp (-t*X A)
  have hP : Continuous P := Real.continuous_exp.comp (continuous_const.mul continuous_maxwellAction)
  have hb (A : NoncompactGaugeConfig L) : 0≤P A ∧ P A≤1 :=
    ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      (maxwellAction_nonneg A))⟩
  have hIP : Integrable P (μ : Measure _) := Integrable.of_bound hP.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun A ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (hb A).1]; exact (hb A).2)
  have hXP : Integrable (fun A ↦ X A*P A) (μ : Measure _) := by
    apply hX.mono'
    · exact (continuous_maxwellAction.mul hP).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun A ↦ by
        have hx : 0≤X A := maxwellAction_nonneg A
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx (hb A).1)]
        exact mul_le_of_le_one_right hx (hb A).2
  have h := integral_energy_mul_exp_neg_le (μ : Measure _) X t ht hX hIP hXP
  have hpos : 0<∫ A,P A ∂(μ : Measure _) := by
    rw [integral_pos_iff_support_of_nonneg (fun A ↦ (hb A).1) hIP]
    have heq : Function.support P=Set.univ := Set.eq_univ_of_forall fun A ↦ (Real.exp_pos _).ne'
    rw [heq,measure_univ]
    norm_num
  have hi₁ : (∫ A,P A ∂(μ : Measure _))=(∫ A,w A*P A ∂ν)/(∫ A,w A ∂ν) :=
    integral_boltzmannProbabilityMeasure ν w hw hm hi hZ' P
  have hi₂ : (∫ A,X A*P A ∂(μ : Measure _))=(∫ A,w A*(X A*P A) ∂ν)/(∫ A,w A ∂ν) :=
    integral_boltzmannProbabilityMeasure ν w hw hm hi hZ' _
  have hi₃ : (∫ A,X A ∂(μ : Measure _))=fermionWeightedExpectation e₀ ξ W maxwellAction := by
    rw [integral_boltzmannProbabilityMeasure ν w hw hm hi hZ' _]
    simp [fermionWeightedExpectation,shiftedFermionIntegral,w,ν,X]
  change (∫ A,X A*P A ∂(μ : Measure _)) ≤
    (∫ A,X A ∂(μ : Measure _))*(∫ A,P A ∂(μ : Measure _)) at h
  rw [hi₁,hi₂,hi₃] at h
  rw [hi₁] at hpos
  have hd : 0<∫ A,w A*P A ∂ν := by
    have h := (div_pos_iff.mp hpos)
    exact (h.resolve_right fun hh ↦ hZ'.not_gt hh.2).1
  change (∫ A,w A*(X A*P A) ∂ν)/(∫ A,w A*P A ∂ν)≤_
  apply (div_le_iff₀ hd).mpr
  rw [← mul_div_assoc] at h
  rw [div_eq_mul_inv,div_eq_mul_inv] at h
  exact le_of_mul_le_mul_right h (inv_pos.mpr hZ')

theorem rescaledFermionEnergy_monotone (α : Fin 4) (M : ℕ)
    (μB : Measure (twoCutCoulomb (L := L) α M)) [Measure.IsAddHaarMeasure μB]
    (ξ : ℝ) (hξ : 0<ξ) (hN : 1<Fintype.card (Site4D L))
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (hW0 : ∀ A,0≤W A) (hg : ∀ A χ,W (A+gaugeGradient χ)=W A)
    (e₁ e₂ : ℝ) (he₁ : 0<e₁) (he : e₁≤e₂)
    (hZ : 0<shiftedFermionIntegral e₂ ξ (fun A ↦ W (e₂•A)) 0) :
    e₁^2*fermionWeightedExpectation e₁ ξ (fun A ↦ W (e₁•A)) maxwellAction≤
      e₂^2*fermionWeightedExpectation e₂ ξ (fun A ↦ W (e₂•A)) maxwellAction := by
  have he₂ := he₁.trans_le he
  let r := e₂/e₁
  have hr : 0<r := div_pos he₂ he₁
  have hr₁ : 1≤r := by unfold r; exact (le_div_iff₀ he₁).mpr (by simpa using he)
  have hg' (A : NoncompactGaugeConfig L) (χ : Site4D L→ℝ) :
      W (e₁•(A+gaugeGradient χ))=W (e₁•A) := by
    rw [smul_add]
    change W (e₁•A+e₁•gaugeGradientLinear L χ)=_
    rw [← map_smul]
    exact hg _ _
  rw [fermionEnergy_gauge_independent α M μB e₁ ξ (ξ/r^2) hξ (by positivity)
    (fun A ↦ W (e₁•A)) (hW.comp ((show Continuous (fun _ : NoncompactGaugeConfig L ↦ e₁) from continuous_const).smul continuous_id)) (fun A ↦ hW0 _) hg']
  rw [fermionWeightedEnergy_dilate e₁ e₂ ξ he₁ he₂ W]
  have h := fermionWeightedEnergy_antitoneTilt e₂ ξ he₂ hξ hN (fun A ↦ W (e₂•A))
    (hW.comp ((show Continuous (fun _ : NoncompactGaugeConfig L ↦ e₂) from continuous_const).smul continuous_id)) C (fun A ↦ hC _) (fun A ↦ hW0 _)
    hZ (r^2-1) (sub_nonneg.mpr (one_le_pow₀ hr₁))
  rw [← mul_assoc,show e₁^2*r^2=e₂^2 by unfold r; field_simp]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
