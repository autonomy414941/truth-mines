/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.OriginalFermionOS
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteExternalDomination

/-!
# Independence of the positive gauge-fixing parameter

The exact Coulomb/divergence product disintegration supplies the
same positive divergence factor in numerator and denominator.
No limiting gauge-fixing prescription is used.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem originalMaxwell_real_coulombIntegral (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    ∃ k : ℝ, 0<k ∧ ∀ (F : NoncompactGaugeConfig L→ℝ), Continuous F →
      ∀ C : ℝ, (∀ A, |F A|≤C) →
        (∀ A χ, F (A+gaugeGradient χ)=F A) →
        (∫ A, F A ∂originalMaxwellMeasure e₀ ξ) =
          k*∫ B, F B.val ∂coulombMaxwellMeasure α M hL hM b c e₀ := by
  obtain ⟨k,hk,hint⟩ := originalMaxwellMeasure_coulombIntegral α M hL hM b c e₀ ξ he hξ
  refine ⟨k,hk,?_⟩
  intro F hF C hC hG
  have hc := hint (fun A ↦ (F A:ℂ)) (Complex.continuous_ofReal.comp hF) C
    (fun A ↦ by simpa only [Complex.norm_real,Real.norm_eq_abs] using hC A)
    (fun A χ ↦ by rw [hG])
  simp only [integral_complex_ofReal,← Complex.ofReal_mul,Complex.ofReal_inj] at hc
  exact hc

theorem gaugeFixedIntegral_ratio_independent (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ ξ ξ' : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hξ' : 0<ξ')
    (F G : NoncompactGaugeConfig L→ℝ) (hF : Continuous F) (hG : Continuous G)
    (C D : ℝ) (hC : ∀ A, |F A|≤C) (hD : ∀ A, |G A|≤D)
    (hf : ∀ A χ, F (A+gaugeGradient χ)=F A)
    (hg : ∀ A χ, G (A+gaugeGradient χ)=G A) :
    (∫ A, F A ∂originalMaxwellMeasure e₀ ξ)/(∫ A,G A ∂originalMaxwellMeasure e₀ ξ) =
    (∫ A, F A ∂originalMaxwellMeasure e₀ ξ')/(∫ A,G A ∂originalMaxwellMeasure e₀ ξ') := by
  obtain ⟨a,b,ha,hQ⟩ := halfRawSquare_positive_modes (L := L) α M
  obtain ⟨ac,c,hac,hQc⟩ := crossingGradient_positive_modes (L := L) α
  obtain ⟨k,hk,hint⟩ := originalMaxwell_real_coulombIntegral α M hL hM b c e₀ ξ he hξ
  obtain ⟨k',hk',hint'⟩ := originalMaxwell_real_coulombIntegral α M hL hM b c e₀ ξ' he hξ'
  rw [hint F hF C hC hf,hint G hG D hD hg,hint' F hF C hC hf,hint' G hG D hD hg]
  rw [mul_div_mul_left _ _ hk.ne',mul_div_mul_left _ _ hk'.ne']

theorem wilsonPartitionRatio_gaugeIndependent (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (Nf : ℕ) (κ e₀ ξ ξ' : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hξ' : 0<ξ') :
    wilsonPartitionRatio L (2*Nf) κ e₀ ξ=wilsonPartitionRatio L (2*Nf) κ e₀ ξ' := by
  let W := wilsonFermionWeight (L := L) (2*Nf) κ e₀
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ e₀
  have h := gaugeFixedIntegral_ratio_independent α M hL hM e₀ ξ ξ' he hξ hξ'
    W (fun _ ↦ 1) (continuous_wilsonFermionWeight (2*Nf) κ e₀) continuous_const
    C 1 hC (fun _ ↦ by simp) (wilsonFermionWeight_gauge (2*Nf) κ e₀) (fun _ _ ↦ rfl)
  simp only [integral_const,smul_eq_mul,mul_one,originalMaxwellMeasure_real_mass] at h
  simpa [originalMaxwell_integral_real,wilsonPartitionRatio,wilsonPartitionFunction,
    wilsonBoltzmannWeight,freeMaxwellPartitionFunction,freeMaxwellBoltzmannWeight,W,wilsonFermionWeight] using h

theorem staggeredPartitionRatio_gaugeIndependent (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (Nf : ℕ) (m e₀ ξ ξ' : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hξ' : 0<ξ') :
    staggeredPartitionRatio L Nf m e₀ ξ=staggeredPartitionRatio L Nf m e₀ ξ' := by
  let W := staggeredFermionWeight (L := L) Nf m e₀
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m e₀
  have h := gaugeFixedIntegral_ratio_independent α M hL hM e₀ ξ ξ' he hξ hξ'
    W (fun _ ↦ 1) (continuous_staggeredFermionWeight Nf m e₀) continuous_const
    C 1 hC (fun _ ↦ by simp) (staggeredFermionWeight_gauge Nf m e₀) (fun _ _ ↦ rfl)
  simp only [integral_const,smul_eq_mul,mul_one,originalMaxwellMeasure_real_mass] at h
  simpa [originalMaxwell_integral_real,staggeredPartitionRatio,staggeredPartitionFunction,
    staggeredBoltzmannWeight,freeMaxwellPartitionFunction,freeMaxwellBoltzmannWeight,W,staggeredFermionWeight] using h

theorem gaugeFixedPlaquetteExpectation_independent (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ ξ ξ' : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hξ' : 0<ξ')
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (hG : ∀ A χ, W (A+gaugeGradient χ)=W A)
    (G : PlaquetteConfigZ4→ℝ) (B : ℝ) (hGc : Continuous G) (hB : ∀ F, |G F|≤B) :
    (∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ A*W A*G (torusPlaquetteConfigZ4 A))/
      (∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ A*W A) =
    (∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ' A*W A*G (torusPlaquetteConfigZ4 A))/
      (∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ' A*W A) := by
  let F (A : NoncompactGaugeConfig L) := W A*G (torusPlaquetteConfigZ4 A)
  have hF : Continuous F := hW.mul (hGc.comp continuous_torusPlaquetteConfigZ4)
  have hC0 : 0≤C := (abs_nonneg _).trans (hC 0)
  have hFb A : |F A|≤C*B := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul (hC _) (hB _) (abs_nonneg _) hC0
  have hf A χ : F (A+gaugeGradient χ)=F A := by
    unfold F
    rw [hG,torusPlaquetteConfigZ4_add_gradient]
  have h := gaugeFixedIntegral_ratio_independent α M hL hM e₀ ξ ξ' he hξ hξ'
    F W hF hW (C*B) C hFb hC hf hG
  simpa [originalMaxwell_integral_real,F,mul_assoc] using h

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
