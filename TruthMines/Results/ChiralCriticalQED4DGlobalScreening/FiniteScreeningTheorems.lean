/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteFieldStrengthDomination
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.RescaledEnergyMonotonicity
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PeriodicFiberVariance
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteMoments

/-! # Finite-volume local nondegeneracy and the Maxwell energy sandwich -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem wilsonWeightedExpectation_eq (Nf : ℕ) (κ e₀ ξ : ℝ) (O : NoncompactGaugeConfig L→ℝ) :
    fermionWeightedExpectation e₀ ξ (wilsonFermionWeight (2*Nf) κ e₀) O =
      wilsonExpectation L (2*Nf) κ e₀ ξ O := by
  unfold fermionWeightedExpectation shiftedFermionIntegral
  simp only [add_zero]
  rfl

theorem staggeredWeightedExpectation_eq (Nf : ℕ) (m e₀ ξ : ℝ) (O : NoncompactGaugeConfig L→ℝ) :
    fermionWeightedExpectation e₀ ξ (staggeredFermionWeight Nf m e₀) O =
      staggeredExpectation L Nf m e₀ ξ O := by
  unfold fermionWeightedExpectation shiftedFermionIntegral
  simp only [add_zero]
  rfl

theorem siteCard_gt_one (hL : ∀ i, 4≤L i) : 1<Fintype.card (Site4D L) := by
  classical
  let f (t : ZMod (L 0)) : Site4D L := Function.update 0 0 t
  have hf : Function.Injective f := by
    intro u v h
    have hh := congrFun h 0
    simpa [f] using hh
  have h := Fintype.card_le_of_injective f hf
  rw [ZMod.card] at h
  have := hL 0
  omega

theorem wilsonFieldStrength_domination_actual (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i)
    (hL : ∀ i, L i=4*K i) (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (f : Site4D L→Fin 4→Fin 4→ℝ) :
    wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ Real.exp (fieldStrengthPairing f A))≤
      Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)) ∧
    (0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2) →
      0<wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)) ∧
    wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)≤
      freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2) := by
  obtain ⟨A,hA,hA0⟩ := exists_wilson_interior_positive (L := L) Nf κ e₀ he
  exact (wilsonFieldStrength_domination K hK hL Nf κ e₀ ξ he hξ A hA hA0 f).2

theorem staggeredFieldStrength_domination_actual (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i)
    (hL : ∀ i, L i=4*K i) (Nf : ℕ) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ)
    (f : Site4D L→Fin 4→Fin 4→ℝ) :
    staggeredExpectation L Nf m e₀ ξ (fun A ↦ Real.exp (fieldStrengthPairing f A))≤
      Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)) ∧
    (0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2) →
      0<staggeredExpectation L Nf m e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)) ∧
    staggeredExpectation L Nf m e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)≤
      freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2) := by
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hEven (i : Fin 4) : 2∣L i := by rw [hL]; omega
  obtain ⟨A,hA,hA0⟩ := exists_staggered_interior_positive hs hEven Nf m e₀ hm he
  exact (staggeredFieldStrength_domination K hK hL Nf m e₀ ξ hm he hξ A hA hA0 f).2

theorem periodicPlaquetteVariance_lower (e₀ ξ : ℝ) (he : 0<e₀) (hL : ∀ i, 2≤L i)
    (x : Site4D L) (μ ν : Fin 4) (hμν : μ≠ν)
    (W : NoncompactGaugeConfig L→ℝ) (hW0 : ∀ A,0≤W A)
    (hper : ∀ A (k : Link4D L→ℤ),W (fun p ↦ A p+(2*Real.pi/e₀)*(k p:ℝ))=W A)
    (hI : IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A) (zeroModeDomain L e₀))
    (hI₂ : IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*(fieldStrength A μ ν x)^2)
      (zeroModeDomain L e₀))
    (hZ : 0<shiftedFermionIntegral e₀ ξ W 0) :
    plaquetteVarianceLowerBound e₀≤fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrength A μ ν x)^2) := by
  let P := 8*Real.pi/e₀
  have hP : 0<P := by unfold P; positivity
  obtain ⟨n,hn,hmax⟩ := exists_period_multiple P hP
  let v := plaquetteUnitLoop x μ ν
  have hv₁ := plaquetteUnitLoop_mean x μ ν
  have hv₂ := plaquetteUnitLoop_divergence x μ ν
  have hv₃ := plaquetteUnitLoop_maxwell_le x μ ν
  have hv₄ : plaquetteLinear x μ ν v=1 := by
    rw [plaquetteLinear_apply]
    exact plaquetteUnitLoop_fieldStrength hL x μ ν hμν
  obtain ⟨k,hk⟩ := plaquetteLoop_period_multiple e₀ he x μ ν n
  have hp (A : NoncompactGaugeConfig L) : W (A+((n:ℝ)*P)•v)=W A := by
    change W (A+((n:ℝ)*(8*Real.pi/e₀))•plaquetteUnitLoop x μ ν)=_
    rw [hk]
    exact hper A k
  have h := periodicFiber_variance_lower e₀ ξ (max 2 P) ((n:ℝ)*P) (le_max_left _ _)
    hn hmax v hv₁ hv₂ hv₃ (plaquetteLinear x μ ν) hv₄ W hW0 hp hI
    (by simpa only [plaquetteLinear_apply] using hI₂) hZ
  simpa only [plaquetteVarianceLowerBound,P,plaquetteLinear_apply] using h

theorem wilsonFiniteEnergyAndPlaquette (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    wilsonUniformMaxwellRatioLowerBound L Nf≤wilsonMaxwellEnergyRatio L (2*Nf) κ e₀ ξ ∧
    wilsonMaxwellEnergyRatio L (2*Nf) κ e₀ ξ≤1 ∧
    (∀ x μ ν, μ≠ν →
      plaquetteVarianceLowerBound e₀≤wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2) ∧
      wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2)≤
        freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2)) := by
  let W := wilsonFermionWeight (L := L) (2*Nf) κ e₀
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hN := siteCard_gt_one hs
  have hW := continuous_wilsonFermionWeight (L := L) (2*Nf) κ e₀
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ e₀
  have hw A : 0≤W A := wilson_det_even_nonneg Nf κ e₀ A
  have hZ : 0<shiftedFermionIntegral e₀ ξ W 0 := by
    simpa [W,shiftedFermionIntegral,wilsonFermionWeight,freeMaxwellBoltzmannWeight,
      wilsonPartitionFunction,wilsonBoltzmannWeight] using wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ
  have hi := fermionWeight_energy_integrable e₀ ξ he hξ hN W hW C hC hw
  have hup (x : Site4D L) (μ ν : Fin 4) :
      fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrength A μ ν x)^2)≤
        freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2) := by
    have h := (wilsonFieldStrength_domination_actual K hK hL Nf κ e₀ ξ he hξ (plaquetteDelta x μ ν)).2.2
    simpa only [W,wilsonWeightedExpectation_eq,fieldStrengthPairing_delta] using h
  refine ⟨wilsonMaxwellEnergyRatio_lower K hK hL hN Nf κ e₀ ξ he hξ,?_,?_⟩
  · have h := fermionWeightedEnergy_le_free e₀ ξ he hξ hN W hW hw hi hup
    have hE : 0<freeMaxwellExpectation L e₀ ξ maxwellAction := by
      rw [freeMaxwell_energy_mean (L := L) e₀ ξ he hξ]
      have := Nat.sub_pos_of_lt hN
      positivity
    unfold wilsonMaxwellEnergyRatio
    rw [← wilsonWeightedExpectation_eq]
    exact (div_le_one hE).mpr h
  · intro x μ ν hμν
    have h := periodicPlaquetteVariance_lower e₀ ξ he (fun i ↦ (by omega : 2≤4).trans (hs i)) x μ ν hμν
      W hw (wilsonFermionWeight_integerPeriod (2*Nf) κ e₀ he)
      (freeWeight_mul_integrableOn e₀ ξ he hξ W hW C hC)
      (weightedPlaquette_integrable e₀ ξ W hW hw hi x μ ν) hZ
    exact ⟨by simpa only [W,wilsonWeightedExpectation_eq] using h,
      by simpa only [W,wilsonWeightedExpectation_eq] using hup x μ ν⟩

theorem staggeredFiniteEnergyAndPlaquette (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ) :
    staggeredUniformMaxwellRatioLowerBound L Nf≤staggeredMaxwellEnergyRatio L Nf m e₀ ξ ∧
    staggeredMaxwellEnergyRatio L Nf m e₀ ξ≤1 ∧
    (∀ x μ ν, μ≠ν →
      plaquetteVarianceLowerBound e₀≤staggeredExpectation L Nf m e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2) ∧
      staggeredExpectation L Nf m e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2)≤
        freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2)) := by
  let W := staggeredFermionWeight (L := L) Nf m e₀
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hEven (i : Fin 4) : 2∣L i := by rw [hL]; omega
  have hN := siteCard_gt_one hs
  have hW := continuous_staggeredFermionWeight (L := L) Nf m e₀
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m e₀
  have hw A : 0≤W A := staggered_det_pow_nonneg hEven Nf m e₀ hm A
  have hZ : 0<shiftedFermionIntegral e₀ ξ W 0 := by
    simpa [W,shiftedFermionIntegral,staggeredFermionWeight,freeMaxwellBoltzmannWeight,
      staggeredPartitionFunction,staggeredBoltzmannWeight] using staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ
  have hi := fermionWeight_energy_integrable e₀ ξ he hξ hN W hW C hC hw
  have hup (x : Site4D L) (μ ν : Fin 4) :
      fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrength A μ ν x)^2)≤
        freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2) := by
    have h := (staggeredFieldStrength_domination_actual K hK hL Nf m e₀ ξ hm he hξ (plaquetteDelta x μ ν)).2.2
    simpa only [W,staggeredWeightedExpectation_eq,fieldStrengthPairing_delta] using h
  refine ⟨staggeredMaxwellEnergyRatio_lower K hK hL hN Nf hNf m e₀ ξ hm he hξ,?_,?_⟩
  · have h := fermionWeightedEnergy_le_free e₀ ξ he hξ hN W hW hw hi hup
    have hE : 0<freeMaxwellExpectation L e₀ ξ maxwellAction := by
      rw [freeMaxwell_energy_mean (L := L) e₀ ξ he hξ]
      have := Nat.sub_pos_of_lt hN
      positivity
    unfold staggeredMaxwellEnergyRatio
    rw [← staggeredWeightedExpectation_eq]
    exact (div_le_one hE).mpr h
  · intro x μ ν hμν
    have h := periodicPlaquetteVariance_lower e₀ ξ he (fun i ↦ (by omega : 2≤4).trans (hs i)) x μ ν hμν
      W hw (staggeredFermionWeight_integerPeriod Nf m e₀ he)
      (freeWeight_mul_integrableOn e₀ ξ he hξ W hW C hC)
      (weightedPlaquette_integrable e₀ ξ W hW hw hi x μ ν) hZ
    exact ⟨by simpa only [W,staggeredWeightedExpectation_eq] using h,
      by simpa only [W,staggeredWeightedExpectation_eq] using hup x μ ν⟩

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
