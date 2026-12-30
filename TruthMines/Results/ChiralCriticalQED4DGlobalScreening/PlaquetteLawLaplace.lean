/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteBrillouinLimit
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLawTranslation
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteFreePlaquetteBound

/-! # Integrability and exact finite law Laplace/covariance domination -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem boltzmannPlaquetteLaw_exp_integrable (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A,|W A|≤C)
    (w : NoncompactGaugeConfig L→ℝ)
    (hw : ∀ A,w A=freeMaxwellBoltzmannWeight L ξ A*W A)
    (hw0 : ∀ A,0≤w A) (hi : IntegrableOn w (zeroModeDomain L e₀))
    (hZ : 0<∫ A in zeroModeDomain L e₀,w A)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    Integrable (fun F ↦ Real.exp (plaquettePairingZ4 supp c F))
      (boltzmannPlaquetteLaw e₀ w hw0 hi : Measure PlaquetteConfigZ4) := by
  let μ₀ := volume.restrict (zeroModeDomain L e₀)
  let μ := boltzmannProbabilityMeasure μ₀ w hw0 hi
  let T := torusPlaquetteConfigZ4 (L := L)
  let f := torusPlaquetteTest (L := L) supp c
  have hm : Measurable w := by
    have heq : w=fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A := funext hw
    rw [heq]
    exact ((continuous_freeMaxwellBoltzmannWeight ξ).mul hW).measurable
  change Integrable (fun F ↦ Real.exp (plaquettePairingZ4 supp c F))
    (Measure.map T (μ : Measure (NoncompactGaugeConfig L)))
  apply (integrable_map_measure ((Real.continuous_exp.comp
    (continuous_plaquettePairingZ4 supp c)).aestronglyMeasurable)
    continuous_torusPlaquetteConfigZ4.measurable.aemeasurable).mpr
  have hI := freeWeight_mul_exp_integrableOn e₀ ξ he hξ (fieldStrengthPairingLinear f)
    (fieldStrengthPairingLinear_harmonic f) W hW C hC
  apply normalizedBoltzmann_integrable_of_mul μ₀ w hw0 hm hi hZ
  change Integrable (fun A ↦ w A * Real.exp (plaquettePairingZ4 supp c (T A))) μ₀
  dsimp only [T]
  simp_rw [hw,← fieldStrengthPairing_torusPlaquetteTest]
  exact hI

theorem wilsonPlaquetteLaw_exp_integrable (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    Integrable (fun F ↦ Real.exp (plaquettePairingZ4 supp c F))
      (wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4) := by
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ e₀
  exact boltzmannPlaquetteLaw_exp_integrable e₀ ξ he hξ _ (continuous_wilsonFermionWeight _ _ _)
    C hC _ (fun A ↦ rfl) _ _
    (wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ) supp c

theorem staggeredPlaquetteLaw_exp_integrable (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (hEven : ∀ i,2∣L i) (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    Integrable (fun F ↦ Real.exp (plaquettePairingZ4 supp c F))
      (staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4) := by
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m e₀
  exact boltzmannPlaquetteLaw_exp_integrable e₀ ξ he hξ _ (continuous_staggeredFermionWeight _ _ _)
    C hC _ (fun A ↦ rfl) _ _
    (staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ) supp c

theorem wilsonPlaquetteLaw_laplace_covariance (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    (∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4))≤
      Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ 1
        (fun A ↦ (fieldStrengthPairing (torusPlaquetteTest supp c) A)^2)) ∧
    (∫ F,(plaquettePairingZ4 supp c F)^2 ∂(wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4))≤
      freeMaxwellExpectation L e₀ 1 (fun A ↦ (fieldStrengthPairing (torusPlaquetteTest supp c) A)^2) := by
  let f := torusPlaquetteTest (L := L) supp c
  have hZ := wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ
  have h := wilsonFieldStrength_domination_actual K hK hL Nf κ e₀ ξ he hξ f
  rw [fieldStrength_variance_gaugeOne_of_four K hK hL e₀ ξ hξ f] at h
  rw [integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ hZ (fun F ↦ Real.exp (plaquettePairingZ4 supp c F)) (Real.continuous_exp.comp
      (continuous_plaquettePairingZ4 supp c)),
    integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ hZ (fun F ↦ (plaquettePairingZ4 supp c F)^2) ((continuous_plaquettePairingZ4 supp c).pow 2)]
  simp_rw [← fieldStrengthPairing_torusPlaquetteTest]
  exact ⟨h.1,h.2.2⟩

theorem staggeredPlaquetteLaw_laplace_covariance (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (hEven : ∀ i,2∣L i) (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    (∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4))≤
      Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ 1
        (fun A ↦ (fieldStrengthPairing (torusPlaquetteTest supp c) A)^2)) ∧
    (∫ F,(plaquettePairingZ4 supp c F)^2 ∂(staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4))≤
      freeMaxwellExpectation L e₀ 1 (fun A ↦ (fieldStrengthPairing (torusPlaquetteTest supp c) A)^2) := by
  let f := torusPlaquetteTest (L := L) supp c
  have hZ := staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ
  have h := staggeredFieldStrength_domination_actual K hK hL Nf m e₀ ξ hm he hξ f
  rw [fieldStrength_variance_gaugeOne_of_four K hK hL e₀ ξ hξ f] at h
  rw [integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ hZ (fun F ↦ Real.exp (plaquettePairingZ4 supp c F)) (Real.continuous_exp.comp
      (continuous_plaquettePairingZ4 supp c)),
    integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ hZ (fun F ↦ (plaquettePairingZ4 supp c F)^2) ((continuous_plaquettePairingZ4 supp c).pow 2)]
  simp_rw [← fieldStrengthPairing_torusPlaquetteTest]
  exact ⟨h.1,h.2.2⟩

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
