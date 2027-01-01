/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FullMomentumScreening

/-! # Uniform finite free Maxwell single-plaquette variance -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem finiteAntisymPlaquetteFourier_delta (x q : Site4D L) (μ ν i j : Fin 4) :
    finiteAntisymPlaquetteFourier (plaquetteDelta x μ ν) q i j=
      ((if i=μ ∧ j=ν then (1:ℂ) else 0)-(if j=μ ∧ i=ν then 1 else 0))*star (latticeCharacter q x) := by
  unfold finiteAntisymPlaquetteFourier finiteLatticeFourier
  rw [Finset.sum_eq_single x]
  · simp only [plaquetteDelta,true_and]
    split_ifs <;> simp
  · intro y _ hy
    simp [plaquetteDelta,hy]
  · simp

theorem singlePlaquetteFourierSource (x q : Site4D L) (μ ν j : Fin 4) :
    (∑ i : Fin 4,star (finiteWavehat q i)*finiteAntisymPlaquetteFourier (plaquetteDelta x μ ν) q i j)=
      ((if j=ν then star (finiteWavehat q μ) else 0)-
       (if j=μ then star (finiteWavehat q ν) else 0))*star (latticeCharacter q x) := by
  simp_rw [finiteAntisymPlaquetteFourier_delta,← mul_assoc,mul_sub,← Finset.sum_mul,Finset.sum_sub_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_eq_single μ]
    · by_cases hj : j=ν <;> simp [hj]
    · intro i _ hi; simp [hi]
    · simp
  · rw [Finset.sum_eq_single ν]
    · by_cases hj : j=μ <;> simp [hj]
    · intro i _ hi; simp [hi]
    · simp

theorem singlePlaquetteFourier_normSq (x q : Site4D L) (μ ν : Fin 4) (hμν : μ≠ν) :
    ∑ j : Fin 4,Complex.normSq
      (∑ i : Fin 4,star (finiteWavehat q i)*finiteAntisymPlaquetteFourier (plaquetteDelta x μ ν) q i j)=
      Complex.normSq (finiteWavehat q μ)+Complex.normSq (finiteWavehat q ν) := by
  simp_rw [singlePlaquetteFourierSource,Complex.normSq_mul,← starRingEnd_apply,Complex.normSq_conj]
  have hc : Complex.normSq (latticeCharacter q x)=1 := by
    rw [Complex.normSq_eq_norm_sq,latticeCharacter_norm]
    norm_num
  simp_rw [hc,mul_one]
  have h (j : Fin 4) : Complex.normSq ((if j=ν then (starRingEnd ℂ) (finiteWavehat q μ) else 0)-
      (if j=μ then (starRingEnd ℂ) (finiteWavehat q ν) else 0))=
      (if j=ν then Complex.normSq (finiteWavehat q μ) else 0)+
      (if j=μ then Complex.normSq (finiteWavehat q ν) else 0) := by
    by_cases hν : j=ν
    · subst j; simp [hμν.symm,Complex.normSq_conj]
    · by_cases hμ : j=μ
      · subst j; simp [hμν,Complex.normSq_conj]
      · simp [hν,hμ]
  simp_rw [h,Finset.sum_add_distrib]
  simp

theorem freeMaxwell_singlePlaquette_variance_formula (e₀ : ℝ) (he : 0<e₀)
    (x : Site4D L) (μ ν : Fin 4) (hμν : μ≠ν) :
    freeMaxwellExpectation L e₀ 1 (fun A ↦ (fieldStrength A μ ν x)^2)=
      (Fintype.card (Site4D L):ℝ)⁻¹*∑ q : Site4D L,(finiteMomentumSq q)⁻¹*
        (Complex.normSq (finiteWavehat q μ)+Complex.normSq (finiteWavehat q ν)) := by
  simp_rw [← fieldStrengthPairing_delta x μ ν]
  rw [freeMaxwellFieldStrength_fourierVariance e₀ he]
  simp_rw [singlePlaquetteFourier_normSq x _ μ ν hμν]

theorem freeMaxwell_singlePlaquette_variance_le_one (K : Fin 4→ℕ) (hK : ∀ i,1≤K i)
    (hL : ∀ i,L i=4*K i) (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (x : Site4D L) (μ ν : Fin 4) :
    freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2)≤1 := by
  by_cases hm : μ=ν
  · subst ν
    simp [fieldStrength,freeMaxwellExpectation]
  · simp_rw [← fieldStrengthPairing_delta x μ ν]
    rw [fieldStrength_variance_gaugeOne_of_four K hK hL e₀ ξ hξ]
    simp_rw [fieldStrengthPairing_delta]
    rw [freeMaxwell_singlePlaquette_variance_formula e₀ he x μ ν hm]
    have hcard : 0<(Fintype.card (Site4D L):ℝ) := by exact_mod_cast Fintype.card_pos
    have h (q : Site4D L) :
        (finiteMomentumSq q)⁻¹*(Complex.normSq (finiteWavehat q μ)+Complex.normSq (finiteWavehat q ν))≤1 := by
      by_cases hq : q=0
      · subst q; simp [finiteMomentumSq_zero,finiteWavehat_zero]
      · have hp := finiteMomentumSq_pos q hq
        rw [← div_eq_inv_mul]
        apply (div_le_iff₀ hp).mpr
        rw [one_mul]
        calc
          _ = ∑ i ∈ ({μ,ν} : Finset (Fin 4)),Complex.normSq (finiteWavehat q i) := by
            simp [Finset.sum_pair hm]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ Complex.normSq_nonneg _)
    calc
      _ ≤ (Fintype.card (Site4D L):ℝ)⁻¹*∑ _q : Site4D L,1 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ h q) (inv_nonneg.mpr hcard.le)
      _ = 1 := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hcard.ne']

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
