/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteScreeningTheorems
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RescaledEnergyMonotonicity
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteChargeSandwich

/-! # Bare-charge monotonicity of the true Maxwell energy ratios -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem wilsonRescaledEnergyRatio_monotone (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ ξ : ℝ) (hξ : 0<ξ) (e₁ e₂ : ℝ) (he₁ : 0<e₁) (he : e₁≤e₂) :
    e₁^2*wilsonMaxwellEnergyRatio L (2*Nf) κ e₁ ξ≤
      e₂^2*wilsonMaxwellEnergyRatio L (2*Nf) κ e₂ ξ := by
  have he₂ := he₁.trans_le he
  let M := 2*K 0
  have hL0 : L 0=2*M := by rw [hL]; dsimp [M]; omega
  have hM : 2≤M := by dsimp [M]; have := hK 0; omega
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hN := siteCard_gt_one hs
  obtain ⟨a,b,ha,hQ⟩ := halfRawSquare_positive_modes (L := L) 0 M
  obtain ⟨ac,c,hac,hQc⟩ := crossingGradient_positive_modes (L := L) 0
  let μB := fullHalfCoulombHaar 0 M hL0 hM b c
  let W := wilsonFermionWeight (L := L) (2*Nf) κ 1
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ 1
  have hZ : 0<shiftedFermionIntegral e₂ ξ (fun A ↦ W (e₂•A)) 0 := by
    change 0<shiftedFermionIntegral e₂ ξ (fun A ↦ wilsonFermionWeight (2*Nf) κ 1 (e₂•A)) 0
    rw [wilsonShiftedIntegral_scaled_zero]
    exact wilsonPartition_positive_of_haar K hK hL Nf κ e₂ ξ he₂ hξ
  have h := rescaledFermionEnergy_monotone 0 M μB ξ hξ hN W (continuous_wilsonFermionWeight _ _ _)
    C hC (wilson_det_even_nonneg Nf κ 1) (wilsonFermionWeight_gauge _ κ 1) e₁ e₂ he₁ he hZ
  simp only [W,← wilsonFermionWeight_scale,wilsonWeightedExpectation_eq] at h
  unfold wilsonMaxwellEnergyRatio
  rw [← mul_div_assoc,← mul_div_assoc,freeMaxwell_energy_mean e₁ ξ he₁ hξ,
    freeMaxwell_energy_mean e₂ ξ he₂ hξ]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem staggeredRescaledEnergyRatio_monotone (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (hNf : 1≤Nf) (m ξ : ℝ) (hm : 0≤m) (hξ : 0<ξ) (e₁ e₂ : ℝ) (he₁ : 0<e₁) (he : e₁≤e₂) :
    e₁^2*staggeredMaxwellEnergyRatio L Nf m e₁ ξ≤
      e₂^2*staggeredMaxwellEnergyRatio L Nf m e₂ ξ := by
  have he₂ := he₁.trans_le he
  let M := 2*K 0
  have hL0 : L 0=2*M := by rw [hL]; dsimp [M]; omega
  have hM : 2≤M := by dsimp [M]; have := hK 0; omega
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hEven (i : Fin 4) : 2∣L i := ⟨2*K i,by rw [hL]; omega⟩
  have hN := siteCard_gt_one hs
  obtain ⟨a,b,ha,hQ⟩ := halfRawSquare_positive_modes (L := L) 0 M
  obtain ⟨ac,c,hac,hQc⟩ := crossingGradient_positive_modes (L := L) 0
  let μB := fullHalfCoulombHaar 0 M hL0 hM b c
  let W := staggeredFermionWeight (L := L) Nf m 1
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m 1
  have hZ : 0<shiftedFermionIntegral e₂ ξ (fun A ↦ W (e₂•A)) 0 := by
    change 0<shiftedFermionIntegral e₂ ξ (fun A ↦ staggeredFermionWeight Nf m 1 (e₂•A)) 0
    rw [staggeredShiftedIntegral_scaled_zero]
    exact staggeredPartition_positive_of_haar K hK hL Nf hNf m e₂ ξ hm he₂ hξ
  have h := rescaledFermionEnergy_monotone 0 M μB ξ hξ hN W (continuous_staggeredFermionWeight _ _ _)
    C hC (staggered_det_pow_nonneg hEven Nf m 1 hm) (staggeredFermionWeight_gauge _ m 1) e₁ e₂ he₁ he hZ
  simp only [W,← staggeredFermionWeight_scale,staggeredWeightedExpectation_eq] at h
  unfold staggeredMaxwellEnergyRatio
  rw [← mul_div_assoc,← mul_div_assoc,freeMaxwell_energy_mean e₁ ξ he₁ hξ,
    freeMaxwell_energy_mean e₂ ξ he₂ hξ]
  exact div_le_div_of_nonneg_right h (by positivity)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
