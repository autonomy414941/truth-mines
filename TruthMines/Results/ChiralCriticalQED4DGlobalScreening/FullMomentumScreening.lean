/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteAxisFluxTests

/-! # Free unit flux variance and full momentum screening bounds -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

private theorem real_sq_le_two_exp (x : ℝ) :
    x^2≤Real.exp (2*x)+Real.exp (-2*x) := by
  have h : |x|≤Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  have h' := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs,pow_two (Real.exp |x|),← Real.exp_add,← two_mul] at h'
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx] at h'
    linarith [Real.exp_nonneg (-2*x)]
  · rw [abs_of_neg (lt_of_not_ge hx),mul_neg,← neg_mul] at h'
    linarith [Real.exp_nonneg (2*x)]

theorem weightedLinearSq_integrable (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A,|W A|≤C)
    (hW0 : ∀ A,0≤W A)
    (ℓ : NoncompactGaugeConfig L→ₗ[ℝ]ℝ) (hℓ : ∀ c,ℓ (harmonicEmbedding L c)=0) :
    IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*(ℓ A)^2)
      (zeroModeDomain L e₀) := by
  have hP := freeWeight_mul_exp_integrableOn e₀ ξ he hξ ((2:ℝ)•ℓ)
    (fun c ↦ by simp [hℓ]) W hW C hC
  have hM := freeWeight_mul_exp_integrableOn e₀ ξ he hξ ((-2:ℝ)•ℓ)
    (fun c ↦ by simp [hℓ]) W hW C hC
  apply (hP.add hM).mono'
  · exact (((continuous_freeMaxwellBoltzmannWeight ξ).mul hW).mul
      (ℓ.continuous_of_finiteDimensional.pow 2)).aestronglyMeasurable
  · filter_upwards with A
    change ‖freeMaxwellBoltzmannWeight L ξ A*W A*(ℓ A)^2‖≤
      freeMaxwellBoltzmannWeight L ξ A*W A*Real.exp ((2:ℝ)*ℓ A)+
      freeMaxwellBoltzmannWeight L ξ A*W A*Real.exp ((-2:ℝ)*ℓ A)
    have hw : 0≤freeMaxwellBoltzmannWeight L ξ A*W A :=
      mul_nonneg (Real.exp_nonneg _) (hW0 A)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (sq_nonneg _)),← mul_add]
    exact mul_le_mul_of_nonneg_left (real_sq_le_two_exp _) hw

theorem fermionWeightedExpectation_flux_split (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A,|W A|≤C)
    (hW0 : ∀ A,0≤W A) (α : Fin 4) (k : Fin 4→ℤ) (hk : 0<axisMomentumSq L α k) :
    fermionWeightedExpectation e₀ ξ W (fun A ↦ Complex.normSq (fullMomentumAxisFluxMode α k A))=
      (axisMomentumSq L α k*(Fintype.card (Site4D L):ℝ))⁻¹*
        (fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrengthPairing
          (axisFluxRealTest α (fun i ↦ (k i:ZMod (L i)))) A)^2)+
         fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrengthPairing
          (axisFluxImagTest α (fun i ↦ (k i:ZMod (L i)))) A)^2)) := by
  let f := axisFluxRealTest (L := L) α (fun i ↦ (k i:ZMod (L i)))
  let g := axisFluxImagTest (L := L) α (fun i ↦ (k i:ZMod (L i)))
  let r := (axisMomentumSq L α k*(Fintype.card (Site4D L):ℝ))⁻¹
  have hf := weightedLinearSq_integrable e₀ ξ he hξ W hW C hC hW0 (fieldStrengthPairingLinear f)
    (fieldStrengthPairingLinear_harmonic f)
  have hg := weightedLinearSq_integrable e₀ ξ he hξ W hW C hC hW0 (fieldStrengthPairingLinear g)
    (fieldStrengthPairingLinear_harmonic g)
  change IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*(fieldStrengthPairing f A)^2)
    (zeroModeDomain L e₀) at hf
  change IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*(fieldStrengthPairing g A)^2)
    (zeroModeDomain L e₀) at hg
  unfold fermionWeightedExpectation
  simp_rw [fullMomentumAxisFluxMode_normSq_split _ α k hk]
  change (∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ A*W A*
      (r*((fieldStrengthPairing f A)^2+(fieldStrengthPairing g A)^2)))/_ =_
  have h (A : NoncompactGaugeConfig L) :
      freeMaxwellBoltzmannWeight L ξ A*W A*
        (r*((fieldStrengthPairing f A)^2+(fieldStrengthPairing g A)^2))=
      r*(freeMaxwellBoltzmannWeight L ξ A*W A*(fieldStrengthPairing f A)^2+
        freeMaxwellBoltzmannWeight L ξ A*W A*(fieldStrengthPairing g A)^2) := by ring
  simp_rw [h]
  rw [integral_const_mul,integral_add hf hg]
  ring

theorem freeWeightedExpectation_eq (e₀ ξ : ℝ) (O : NoncompactGaugeConfig L→ℝ) :
    fermionWeightedExpectation e₀ ξ (fun _ ↦ 1) O=freeMaxwellExpectation L e₀ ξ O := by
  unfold fermionWeightedExpectation shiftedFermionIntegral freeMaxwellExpectation freeMaxwellPartitionFunction
  simp

theorem fieldStrength_variance_gaugeOne_of_four (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (e₀ ξ : ℝ) (hξ : 0<ξ) (f : Site4D L→Fin 4→Fin 4→ℝ) :
    freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)=
      freeMaxwellExpectation L e₀ 1 (fun A ↦ (fieldStrengthPairing f A)^2) := by
  let M := 2*K 0
  have hL0 : L 0=2*M := by rw [hL]; dsimp [M]; omega
  have hM : 2≤M := by dsimp [M]; have := hK 0; omega
  obtain ⟨a,b,ha,hQ⟩ := halfRawSquare_positive_modes (L := L) 0 M
  obtain ⟨ac,c,hac,hQc⟩ := crossingGradient_positive_modes (L := L) 0
  exact fieldStrengthSource_gaugeOne 0 M (fullHalfCoulombHaar 0 M hL0 hM b c) e₀ ξ hξ f

theorem freeMaxwell_fullMomentumAxisFluxMode_unit (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (α : Fin 4) (k : Fin 4→ℤ) (hk : 0<axisMomentumSq L α k) :
    freeMaxwellExpectation L e₀ ξ (fun A ↦ Complex.normSq (fullMomentumAxisFluxMode α k A))=1 := by
  let q : Site4D L := fun i ↦ (k i:ZMod (L i))
  have hq : q≠0 := by
    intro h
    rw [axisMomentumSq_eq_transverse] at hk
    change 0<transverseMomentumSq α q at hk
    rw [h] at hk
    simp [transverseMomentumSq,finiteWavehat_zero] at hk
  rw [← freeWeightedExpectation_eq,fermionWeightedExpectation_flux_split e₀ ξ he hξ _
    continuous_const 1 (fun _ ↦ by norm_num) (fun _ ↦ zero_le_one) α k hk]
  simp_rw [freeWeightedExpectation_eq,fieldStrength_variance_gaugeOne_of_four K hK hL e₀ ξ hξ]
  change _⁻¹*(freeMaxwellExpectation L e₀ 1 (fun A ↦ (fieldStrengthPairing (axisFluxRealTest α q) A)^2)+
    freeMaxwellExpectation L e₀ 1 (fun A ↦ (fieldStrengthPairing (axisFluxImagTest α q) A)^2))=1
  rw [freeMaxwell_axisFlux_pair_variance e₀ he α q hq,axisMomentumSq_eq_transverse]
  have hcard : 0<(Fintype.card (Site4D L):ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : 0<transverseMomentumSq α q := (axisMomentumSq_eq_transverse (L := L) α k) ▸ hk
  rw [mul_comm (Fintype.card (Site4D L):ℝ),inv_mul_cancel₀ (mul_pos hpos hcard).ne']

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
