/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FinitePartitionPositivity

/-!
# Actual Wilson and staggered factor-one estimates

The gauge-invariant field-strength tests are the frozen linear
observables, including the strict nondegeneracy conclusion on the
original finite-volume support.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem wilsonFieldStrength_domination (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i)
    (hL : ∀ i, L i=4*K i) (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (A₀ : NoncompactGaugeConfig L) (hA : A₀∈interior (zeroModeDomain L e₀))
    (hA0 : 0<wilsonFermionWeight (2*Nf) κ e₀ A₀)
    (f : Site4D L→Fin 4→Fin 4→ℝ) :
    0<wilsonPartitionFunction L (2*Nf) κ e₀ ξ ∧
    wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ Real.exp (fieldStrengthPairing f A))≤
      Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)) ∧
    (0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2) →
      0<wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)) ∧
    wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)≤
      freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2) := by
  let W := wilsonFermionWeight (L := L) (2*Nf) κ e₀
  let ℓ := fieldStrengthPairingLinear f
  have hW := continuous_wilsonFermionWeight (L := L) (2*Nf) κ e₀
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ e₀
  have hW0 (A : NoncompactGaugeConfig L) : 0≤W A := wilson_det_even_nonneg Nf κ e₀ A
  have hZeq : shiftedFermionIntegral e₀ ξ W 0=wilsonPartitionFunction L (2*Nf) κ e₀ ξ := by
    simp [shiftedFermionIntegral,W,wilsonFermionWeight,wilsonPartitionFunction,wilsonBoltzmannWeight,freeMaxwellBoltzmannWeight]
  have hZ := shiftedFermionIntegral_zero_pos_of_witness e₀ ξ he hξ W hW C hC hW0 A₀ hA hA0
  have hdom (h : NoncompactGaugeConfig L) :
      shiftedFermionIntegral e₀ ξ W h≤shiftedFermionIntegral e₀ ξ W 0 := by
    rw [hZeq]
    exact wilsonShiftedPartitionFunction_domination K hK hL Nf κ e₀ ξ he hξ h
  have h := finiteFermionLaplaceAndCovariance e₀ ξ he hξ W hW C hC hW0 hZ hdom ℓ
    (fieldStrengthPairingLinear_harmonic f)
  have hstrict (hp : 0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)) :=
    fermion_linear_secondMoment_pos_of_witness e₀ ξ W hW hW0 ℓ hp h.2.2 A₀ hA hA0 hZ
  refine ⟨hZeq ▸ hZ,?_ ,?_ ,?_⟩
  · simpa [hZeq,W,ℓ,wilsonExpectation,wilsonBoltzmannWeight,wilsonFermionWeight,freeMaxwellBoltzmannWeight,
      fieldStrengthPairingLinear] using h.1
  · intro hp
    simpa [hZeq,W,ℓ,wilsonExpectation,wilsonBoltzmannWeight,wilsonFermionWeight,freeMaxwellBoltzmannWeight,
      fieldStrengthPairingLinear] using hstrict hp
  · simpa [hZeq,W,ℓ,wilsonExpectation,wilsonBoltzmannWeight,wilsonFermionWeight,freeMaxwellBoltzmannWeight,
      fieldStrengthPairingLinear] using h.2.1

theorem staggeredFieldStrength_domination (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i)
    (hL : ∀ i, L i=4*K i) (Nf : ℕ) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ)
    (A₀ : NoncompactGaugeConfig L) (hA : A₀∈interior (zeroModeDomain L e₀))
    (hA0 : 0<staggeredFermionWeight Nf m e₀ A₀)
    (f : Site4D L→Fin 4→Fin 4→ℝ) :
    0<staggeredPartitionFunction L Nf m e₀ ξ ∧
    staggeredExpectation L Nf m e₀ ξ (fun A ↦ Real.exp (fieldStrengthPairing f A))≤
      Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)) ∧
    (0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2) →
      0<staggeredExpectation L Nf m e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)) ∧
    staggeredExpectation L Nf m e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)≤
      freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2) := by
  let W := staggeredFermionWeight (L := L) Nf m e₀
  let ℓ := fieldStrengthPairingLinear f
  have hW := continuous_staggeredFermionWeight (L := L) Nf m e₀
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m e₀
  have hEven (i : Fin 4) : 2∣L i := ⟨2*K i,by rw [hL]; omega⟩
  have hW0 (A : NoncompactGaugeConfig L) : 0≤W A := staggered_det_pow_nonneg hEven Nf m e₀ hm A
  have hZeq : shiftedFermionIntegral e₀ ξ W 0=staggeredPartitionFunction L Nf m e₀ ξ := by
    simp [shiftedFermionIntegral,W,staggeredFermionWeight,staggeredPartitionFunction,staggeredBoltzmannWeight,freeMaxwellBoltzmannWeight]
  have hZ := shiftedFermionIntegral_zero_pos_of_witness e₀ ξ he hξ W hW C hC hW0 A₀ hA hA0
  have hdom (h : NoncompactGaugeConfig L) :
      shiftedFermionIntegral e₀ ξ W h≤shiftedFermionIntegral e₀ ξ W 0 := by
    rw [hZeq]
    exact staggeredShiftedPartitionFunction_domination K hK hL Nf m e₀ ξ hm he hξ h
  have h := finiteFermionLaplaceAndCovariance e₀ ξ he hξ W hW C hC hW0 hZ hdom ℓ
    (fieldStrengthPairingLinear_harmonic f)
  have hstrict (hp : 0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)) :=
    fermion_linear_secondMoment_pos_of_witness e₀ ξ W hW hW0 ℓ hp h.2.2 A₀ hA hA0 hZ
  refine ⟨hZeq ▸ hZ,?_ ,?_ ,?_⟩
  · simpa [hZeq,W,ℓ,staggeredExpectation,staggeredBoltzmannWeight,staggeredFermionWeight,freeMaxwellBoltzmannWeight,
      fieldStrengthPairingLinear] using h.1
  · intro hp
    simpa [hZeq,W,ℓ,staggeredExpectation,staggeredBoltzmannWeight,staggeredFermionWeight,freeMaxwellBoltzmannWeight,
      fieldStrengthPairingLinear] using hstrict hp
  · simpa [hZeq,W,ℓ,staggeredExpectation,staggeredBoltzmannWeight,staggeredFermionWeight,freeMaxwellBoltzmannWeight,
      fieldStrengthPairingLinear] using h.2.1

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
