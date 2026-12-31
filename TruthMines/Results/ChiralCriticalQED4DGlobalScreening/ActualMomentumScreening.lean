/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FullMomentumScreening

/-! # Strict screening and the sharp unit bound at every full momentum -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

private theorem weighted_square_nonneg (e₀ ξ : ℝ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : ∀ A,0≤W A) (f : NoncompactGaugeConfig L→ℝ) :
    0≤fermionWeightedExpectation e₀ ξ W (fun A ↦ (f A)^2) := by
  unfold fermionWeightedExpectation
  apply div_nonneg
  · exact integral_nonneg fun A ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hW A)) (sq_nonneg _)
  · unfold shiftedFermionIntegral
    exact integral_nonneg fun A ↦ mul_nonneg (Real.exp_nonneg _) (hW _)

theorem weighted_fullMomentumAxisFlux_screening (K : Fin 4→ℕ) (hK : ∀ i,1≤K i)
    (hL : ∀ i,L i=4*K i) (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A,|W A|≤C)
    (hW0 : ∀ A,0≤W A)
    (hdom : ∀ f : Site4D L→Fin 4→Fin 4→ℝ,
      (0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2) →
        0<fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrengthPairing f A)^2)) ∧
      fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrengthPairing f A)^2)≤
        freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2))
    (α : Fin 4) (k : Fin 4→ℤ) (hk : 0<axisMomentumSq L α k) :
    0<fermionWeightedExpectation e₀ ξ W (fun A ↦ Complex.normSq (fullMomentumAxisFluxMode α k A)) ∧
    fermionWeightedExpectation e₀ ξ W (fun A ↦ Complex.normSq (fullMomentumAxisFluxMode α k A))≤1 := by
  have hfree := freeMaxwell_fullMomentumAxisFluxMode_unit K hK hL e₀ ξ he hξ α k hk
  rw [← freeWeightedExpectation_eq,fermionWeightedExpectation_flux_split e₀ ξ he hξ _
      continuous_const 1 (fun _ ↦ by norm_num) (fun _ ↦ zero_le_one) α k hk] at hfree
  simp_rw [freeWeightedExpectation_eq] at hfree
  rw [fermionWeightedExpectation_flux_split e₀ ξ he hξ W hW C hC hW0 α k hk]
  let f := axisFluxRealTest (L := L) α (fun i ↦ (k i:ZMod (L i)))
  let g := axisFluxImagTest (L := L) α (fun i ↦ (k i:ZMod (L i)))
  let r := (axisMomentumSq L α k*(Fintype.card (Site4D L):ℝ))⁻¹
  have hr : 0<r := inv_pos.mpr (mul_pos hk (by exact_mod_cast Fintype.card_pos))
  change r*(freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)+
    freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing g A)^2))=1 at hfree
  change 0<r*(fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrengthPairing f A)^2)+
      fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrengthPairing g A)^2)) ∧
     r*(fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrengthPairing f A)^2)+
      fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrengthPairing g A)^2))≤1
  have hsum : 0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)+
    freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing g A)^2) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hr.le h
    linarith
  refine ⟨mul_pos hr ?_,?_⟩
  · by_cases hf : 0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)
    · exact add_pos_of_pos_of_nonneg ((hdom f).1 hf) (weighted_square_nonneg e₀ ξ W hW0 _)
    · have hg : 0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing g A)^2) := by
        linarith [le_of_not_gt hf]
      exact add_pos_of_nonneg_of_pos (weighted_square_nonneg e₀ ξ W hW0 _) ((hdom g).1 hg)
  · rw [← hfree]
    exact mul_le_mul_of_nonneg_left (add_le_add (hdom f).2 (hdom g).2) hr.le

theorem wilsonFullMomentumAxisZ3_screening (K : Fin 4→ℕ) (hK : ∀ i,1≤K i)
    (hL : ∀ i,L i=4*K i) (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (α : Fin 4) (k : Fin 4→ℤ) (hk : 0<axisMomentumSq L α k) :
    0<wilsonFullMomentumAxisZ3 L (2*Nf) κ e₀ ξ α k ∧
      wilsonFullMomentumAxisZ3 L (2*Nf) κ e₀ ξ α k≤1 := by
  let W := wilsonFermionWeight (L := L) (2*Nf) κ e₀
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ e₀
  have h := weighted_fullMomentumAxisFlux_screening K hK hL e₀ ξ he hξ W
    (continuous_wilsonFermionWeight _ _ _) C hC (wilson_det_even_nonneg Nf κ e₀)
    (fun f ↦ by simpa only [W,wilsonWeightedExpectation_eq] using
      (wilsonFieldStrength_domination_actual K hK hL Nf κ e₀ ξ he hξ f).2) α k hk
  simpa only [W,wilsonWeightedExpectation_eq,wilsonFullMomentumAxisZ3] using h

theorem staggeredFullMomentumAxisZ3_screening (K : Fin 4→ℕ) (hK : ∀ i,1≤K i)
    (hL : ∀ i,L i=4*K i) (Nf : ℕ) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ)
    (α : Fin 4) (k : Fin 4→ℤ) (hk : 0<axisMomentumSq L α k) :
    0<staggeredFullMomentumAxisZ3 L Nf m e₀ ξ α k ∧
      staggeredFullMomentumAxisZ3 L Nf m e₀ ξ α k≤1 := by
  let W := staggeredFermionWeight (L := L) Nf m e₀
  have hEven (i : Fin 4) : 2∣L i := by rw [hL]; exact ⟨2*K i,by omega⟩
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m e₀
  have h := weighted_fullMomentumAxisFlux_screening K hK hL e₀ ξ he hξ W
    (continuous_staggeredFermionWeight _ _ _) C hC
    (staggered_det_pow_nonneg hEven Nf m e₀ hm)
    (fun f ↦ by simpa only [W,staggeredWeightedExpectation_eq] using
      (staggeredFieldStrength_domination_actual K hK hL Nf m e₀ ξ hm he hξ f).2) α k hk
  simpa only [W,staggeredWeightedExpectation_eq,staggeredFullMomentumAxisZ3] using h

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
