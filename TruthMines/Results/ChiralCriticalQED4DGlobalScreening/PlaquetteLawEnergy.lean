/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLawLaplace

/-! # Actual finite density of Maxwell energy and plaquette nondegeneracy -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem fermionWeightedPlaquette_variance_translate (e₀ ξ : ℝ) (W : NoncompactGaugeConfig L→ℝ)
    (hW : ∀ a A,W (translateRealLinks a A)=W A) (x : Site4D L) (μ ν : Fin 4) :
    fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrength A μ ν x)^2)=
      fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrength A μ ν 0)^2) := by
  have h := fermionWeightedExpectation_translate e₀ ξ W hW x (fun A ↦ (fieldStrength A μ ν 0)^2)
  simpa only [fieldStrength_translateRealLinks,zero_add] using h

theorem fermionWeightedEnergy_density (e₀ ξ : ℝ) (W : NoncompactGaugeConfig L→ℝ)
    (hW : Continuous W) (hW0 : ∀ A,0≤W A)
    (hT : ∀ a A,W (translateRealLinks a A)=W A)
    (hI : IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*maxwellAction A) (zeroModeDomain L e₀)) :
    fermionWeightedExpectation e₀ ξ W maxwellAction=
      (Fintype.card (Site4D L):ℝ)*(1/4:ℝ)*
        ∑ μ : Fin 4,∑ ν : Fin 4,
          fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrength A μ ν 0)^2) := by
  rw [fermionWeightedEnergy_sum e₀ ξ W hW hW0 hI]
  simp_rw [fermionWeightedPlaquette_variance_translate e₀ ξ W hT]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem wilsonPlaquetteLaw_energy_density (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    (1/2:ℝ)*∑ μ : Fin 4,∑ ν : Fin 4,
        ∫ F,(F 0 μ ν)^2 ∂(wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4)=
      3*(1-(Fintype.card (Site4D L):ℝ)⁻¹)*wilsonMaxwellEnergyRatio L (2*Nf) κ e₀ ξ := by
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hN := siteCard_gt_one hs
  have hN' : 1<(Fintype.card (Site4D L):ℝ) := by exact_mod_cast hN
  let W := wilsonFermionWeight (L := L) (2*Nf) κ e₀
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ e₀
  have hW := continuous_wilsonFermionWeight (L := L) (2*Nf) κ e₀
  have hW0 := wilson_det_even_nonneg (L := L) Nf κ e₀
  have hI := fermionWeight_energy_integrable e₀ ξ he hξ hN W hW C hC hW0
  have h0 : 1<L 0 := lt_of_lt_of_le (by decide) (hs 0)
  have h := fermionWeightedEnergy_density e₀ ξ W hW hW0
    (wilsonFermionWeight_translate h0 _ κ e₀ he.ne') hI
  simp only [W,wilsonWeightedExpectation_eq] at h
  have hZ := wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ
  have hF (μ ν : Fin 4) :
      (∫ F,(F 0 μ ν)^2 ∂(wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4))=
      wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (fieldStrength A μ ν 0)^2) := by
    rw [integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ hZ _ (by fun_prop)]
    have hz : torusSiteOfZ4 L (0:SiteZ4)=0 := by funext i; simp [torusSiteOfZ4]
    simp [torusPlaquetteConfigZ4,hz]
  simp_rw [hF]
  unfold wilsonMaxwellEnergyRatio
  rw [h,freeMaxwell_energy_mean e₀ ξ he hξ]
  push_cast [Nat.cast_sub hN.le]
  field_simp [show (Fintype.card (Site4D L):ℝ) ≠ 0 by linarith,
    show (Fintype.card (Site4D L):ℝ)-1≠0 by linarith]
  ring

theorem staggeredPlaquetteLaw_energy_density (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (hEven : ∀ i,2∣L i) (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ) :
    (1/2:ℝ)*∑ μ : Fin 4,∑ ν : Fin 4,
        ∫ F,(F 0 μ ν)^2 ∂(staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4)=
      3*(1-(Fintype.card (Site4D L):ℝ)⁻¹)*staggeredMaxwellEnergyRatio L Nf m e₀ ξ := by
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hN := siteCard_gt_one hs
  have hN' : 1<(Fintype.card (Site4D L):ℝ) := by exact_mod_cast hN
  let W := staggeredFermionWeight (L := L) Nf m e₀
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m e₀
  have hW := continuous_staggeredFermionWeight (L := L) Nf m e₀
  have hW0 := staggered_det_pow_nonneg hEven Nf m e₀ hm
  have hI := fermionWeight_energy_integrable e₀ ξ he hξ hN W hW C hC hW0
  have h0 : 1<L 0 := lt_of_lt_of_le (by decide) (hs 0)
  have h := fermionWeightedEnergy_density e₀ ξ W hW hW0
    (staggeredFermionWeight_translate h0 hEven Nf m e₀ he.ne') hI
  simp only [W,staggeredWeightedExpectation_eq] at h
  have hZ := staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ
  have hF (μ ν : Fin 4) :
      (∫ F,(F 0 μ ν)^2 ∂(staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4))=
      staggeredExpectation L Nf m e₀ ξ (fun A ↦ (fieldStrength A μ ν 0)^2) := by
    rw [integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ hZ _ (by fun_prop)]
    have hz : torusSiteOfZ4 L (0:SiteZ4)=0 := by funext i; simp [torusSiteOfZ4]
    simp [torusPlaquetteConfigZ4,hz]
  simp_rw [hF]
  unfold staggeredMaxwellEnergyRatio
  rw [h,freeMaxwell_energy_mean e₀ ξ he hξ]
  push_cast [Nat.cast_sub hN.le]
  field_simp [show (Fintype.card (Site4D L):ℝ) ≠ 0 by linarith,
    show (Fintype.card (Site4D L):ℝ)-1≠0 by linarith]
  ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
