/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaugeParameterIndependence

/-!
# Nonnegative gauge-invariant observables

The actual Coulomb product disintegration also applies to
nonnegative measurable, not necessarily bounded, integrands.
This is the required gauge-parameter independence of the Maxwell
energy and other unbounded positive moments.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem gaugeFixedNonnegativeIntegral_ratio_independent (α : Fin 4) (M : ℕ)
    (e₀ ξ ξ' : ℝ) (hξ : 0<ξ) (hξ' : 0<ξ')
    (μB : Measure (twoCutCoulomb (L := L) α M)) [Measure.IsAddHaarMeasure μB]
    (F G : NoncompactGaugeConfig L→ℝ)
    (hF : Measurable F) (hG : Measurable G)
    (hF0 : ∀ A, 0≤F A) (hG0 : ∀ A, 0≤G A)
    (hf : ∀ A χ, F (A+gaugeGradient χ)=F A)
    (hg : ∀ A χ, G (A+gaugeGradient χ)=G A) :
    (∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ A*F A)/
      (∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ A*G A) =
    (∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ' A*F A)/
      (∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ' A*G A) := by
  obtain ⟨c,hc,hint⟩ := coulombDivergence_lintegral α M e₀ μB (divergenceHaar L)
  let I (H : NoncompactGaugeConfig L→ℝ) :=
    (∫⁻ B in coulombDomain α M e₀, ENNReal.ofReal (Real.exp (-maxwellAction B.val))*
      ENNReal.ofReal (H B.val) ∂μB).toReal
  let d (t : ℝ) := (∫⁻ w, ENNReal.ofReal (divergenceWeight t w) ∂divergenceHaar L).toReal
  have hd t (ht : 0<t) : 0<d t := by
    have h := divergenceGaussianMass_pos_finite (L := L) t ht
    exact ENNReal.toReal_pos h.1.ne' h.2.ne
  have heq (t : ℝ) (H : NoncompactGaugeConfig L→ℝ) (hH : Measurable H)
      (hH0 : ∀ A, 0≤H A) (hHg : ∀ A χ, H (A+gaugeGradient χ)=H A) :
      (∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L t A*H A) =
        (c:ℝ)*d t*I H := by
    have h := hint t (fun A ↦ ENNReal.ofReal (H A)) (fun B ↦ ENNReal.ofReal (H B.val))
      (hH.comp measurable_subtype_coe).ennreal_ofReal (fun z ↦ by
        rw [coulombDivergenceChart_apply,hHg])
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun A ↦ mul_nonneg (Real.exp_nonneg _) (hH0 A))
      (((continuous_freeMaxwellBoltzmannWeight t).measurable.mul hH).aestronglyMeasurable)]
    have hw (A : NoncompactGaugeConfig L) : 0≤freeMaxwellBoltzmannWeight L t A := Real.exp_nonneg _
    simp_rw [ENNReal.ofReal_mul (hw _)]
    rw [h,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.coe_toReal]
    change (c:ℝ)*I H*d t=_
    ring
  have hk t (ht : 0<t) : (c:ℝ)*d t≠0 :=
    mul_ne_zero (NNReal.coe_ne_zero.mpr hc.ne') (hd t ht).ne'
  rw [heq ξ F hF hF0 hf,heq ξ G hG hG0 hg,heq ξ' F hF hF0 hf,heq ξ' G hG hG0 hg]
  rw [mul_div_mul_left _ _ (hk ξ hξ),mul_div_mul_left _ _ (hk ξ' hξ')]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
