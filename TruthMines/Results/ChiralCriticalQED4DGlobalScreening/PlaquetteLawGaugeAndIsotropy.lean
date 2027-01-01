/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteIsotropicEnergy
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ModelFiniteLawFacts

/-! # Equality of the actual plaquette laws under a change of gauge and the
local isotropic energy identity -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ,NeZero (L μ)]

theorem wilsonPlaquetteProbability_gauge (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ ξ' : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hξ' : 0<ξ') :
    (wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4)=
      (wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ' he hξ' : Measure PlaquetteConfigZ4) := by
  let μ := wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ
  let ν := wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ' he hξ'
  have h : μ.toFiniteMeasure=ν.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    change (∫ F,f F ∂(μ : Measure PlaquetteConfigZ4))=∫ F,f F ∂(ν : Measure PlaquetteConfigZ4)
    unfold μ ν
    rw [integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ
      (wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ) _ f.continuous,
      integral_wilsonPlaquetteProbability Nf κ e₀ ξ' he hξ'
      (wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ' he hξ') _ f.continuous]
    exact (wilsonGaugeIndependent_actual K hK hL Nf κ e₀ ξ ξ' he hξ hξ').2 _ ‖f‖ f.continuous
      (fun F ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm F)
  exact congrArg (fun v : FiniteMeasure PlaquetteConfigZ4 ↦ (v : Measure PlaquetteConfigZ4)) h

theorem staggeredPlaquetteProbability_gauge (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (hEven : ∀ i,2∣L i) (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ ξ' : ℝ)
    (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ) (hξ' : 0<ξ') :
    (staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4)=
      (staggeredPlaquetteProbability hEven Nf m e₀ ξ' hm he hξ' : Measure PlaquetteConfigZ4) := by
  let μ := staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ
  let ν := staggeredPlaquetteProbability hEven Nf m e₀ ξ' hm he hξ'
  have h : μ.toFiniteMeasure=ν.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    change (∫ F,f F ∂(μ : Measure PlaquetteConfigZ4))=∫ F,f F ∂(ν : Measure PlaquetteConfigZ4)
    unfold μ ν
    rw [integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ
      (staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ) _ f.continuous,
      integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ' hm he hξ'
      (staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ' hm he hξ') _ f.continuous]
    exact (staggeredGaugeIndependent_actual K hK hL Nf m e₀ ξ ξ' he hξ hξ').2 _ ‖f‖ f.continuous
      (fun F ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm F)
  exact congrArg (fun v : FiniteMeasure PlaquetteConfigZ4 ↦ (v : Measure PlaquetteConfigZ4)) h

theorem wilsonPlaquette_isotropic_consequences (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (hP : ∀ σ : Equiv.Perm (Fin 4),Measure.map (permPlaquetteConfigZ4 σ)
      (wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4)=
      (wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4)) :
    (∀ (σ : Equiv.Perm (Fin 4)) (G : PlaquetteConfigZ4→ℝ) (B : ℝ),
      Continuous G→(∀ F,|G F|≤B)→
      wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A)))=
      wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ G (torusPlaquetteConfigZ4 A))) ∧
    (∀ x i j,i≠j→wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (fieldStrength A i j x)^2)=
      (1/2:ℝ)*(1-1/(Fintype.card (Site4D L):ℝ))*wilsonMaxwellEnergyRatio L (2*Nf) κ e₀ ξ) := by
  let μ := wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ
  have hZ := wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ
  have hF (G : PlaquetteConfigZ4→ℝ) (hG : Continuous G) :
      (∫ F,G F ∂(μ : Measure PlaquetteConfigZ4)) =
      wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ G (torusPlaquetteConfigZ4 A)) :=
    integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ hZ G hG
  constructor
  · intro σ G B hG _
    rw [← hF (fun F ↦ G (permPlaquetteConfigZ4 σ F)) (hG.comp (continuous_permPlaquetteConfigZ4 σ)),← hF _ hG]
    have h := integral_map (μ := (μ : Measure PlaquetteConfigZ4))
      (continuous_permPlaquetteConfigZ4 σ).measurable.aemeasurable
      (hG.aestronglyMeasurable (μ := Measure.map (permPlaquetteConfigZ4 σ) μ))
    change (∫ F,G F ∂Measure.map (permPlaquetteConfigZ4 σ) (μ : Measure PlaquetteConfigZ4))=
      ∫ F,G (permPlaquetteConfigZ4 σ F) ∂(μ : Measure PlaquetteConfigZ4) at h
    rw [show Measure.map (permPlaquetteConfigZ4 σ) (μ : Measure PlaquetteConfigZ4)=μ from hP σ] at h
    exact h.symm
  · intro x i j hij
    have h0 : 1<L 0 := by rw [hL]; have := hK 0; omega
    have ha : ∀ x i j,∀ᵐ F ∂(μ : Measure PlaquetteConfigZ4),F x j i= -F x i j :=
      fun x i j ↦ boltzmannPlaquetteLaw_antisymm e₀ _ _ _ x i j
    have hI := stationaryPlaquetteKernel_isotropic_energy μ hP ha i j hij
    unfold stationaryPlaquetteKernel at hI
    simp_rw [← pow_two] at hI
    have hEn := wilsonPlaquetteLaw_energy_density K hK hL Nf κ e₀ ξ he hξ
    have hv := fermionWeightedPlaquette_variance_translate e₀ ξ _
      (wilsonFermionWeight_translate h0 (2*Nf) κ e₀ he.ne') x i j
    simp only [wilsonWeightedExpectation_eq] at hv
    have hzero : torusSiteOfZ4 L (0:SiteZ4)=0 := by funext k; simp [torusSiteOfZ4]
    have hval := hF (fun F ↦ (F 0 i j)^2) (by fun_prop)
    simp only [torusPlaquetteConfigZ4,hzero] at hval
    rw [hv,← hval]
    simp only [one_div]
    change (1/2:ℝ)*∑ k : Fin 4,∑ l : Fin 4,∫ F,(F 0 k l)^2 ∂(μ : Measure PlaquetteConfigZ4)=_ at hEn
    rw [hI] at hEn
    calc
      _ = (6*∫ F,(F 0 i j)^2 ∂(μ : Measure PlaquetteConfigZ4))/6 := by ring
      _ = _ := by rw [hEn]; ring

theorem staggeredPlaquette_isotropic_consequences (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (hEven : ∀ i,2∣L i) (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ)
    (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ)
    (hP : ∀ σ : Equiv.Perm (Fin 4),Measure.map (permPlaquetteConfigZ4 σ)
      (staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4)=
      (staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4)) :
    (∀ (σ : Equiv.Perm (Fin 4)) (G : PlaquetteConfigZ4→ℝ) (B : ℝ),
      Continuous G→(∀ F,|G F|≤B)→
      staggeredExpectation L Nf m e₀ ξ (fun A ↦ G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A)))=
      staggeredExpectation L Nf m e₀ ξ (fun A ↦ G (torusPlaquetteConfigZ4 A))) ∧
    (∀ x i j,i≠j→staggeredExpectation L Nf m e₀ ξ (fun A ↦ (fieldStrength A i j x)^2)=
      (1/2:ℝ)*(1-1/(Fintype.card (Site4D L):ℝ))*staggeredMaxwellEnergyRatio L Nf m e₀ ξ) := by
  let μ := staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ
  have hZ := staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ
  have hF (G : PlaquetteConfigZ4→ℝ) (hG : Continuous G) :
      (∫ F,G F ∂(μ : Measure PlaquetteConfigZ4)) =
      staggeredExpectation L Nf m e₀ ξ (fun A ↦ G (torusPlaquetteConfigZ4 A)) :=
    integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ hZ G hG
  constructor
  · intro σ G B hG _
    rw [← hF (fun F ↦ G (permPlaquetteConfigZ4 σ F)) (hG.comp (continuous_permPlaquetteConfigZ4 σ)),← hF _ hG]
    have h := integral_map (μ := (μ : Measure PlaquetteConfigZ4))
      (continuous_permPlaquetteConfigZ4 σ).measurable.aemeasurable
      (hG.aestronglyMeasurable (μ := Measure.map (permPlaquetteConfigZ4 σ) μ))
    change (∫ F,G F ∂Measure.map (permPlaquetteConfigZ4 σ) (μ : Measure PlaquetteConfigZ4))=
      ∫ F,G (permPlaquetteConfigZ4 σ F) ∂(μ : Measure PlaquetteConfigZ4) at h
    rw [show Measure.map (permPlaquetteConfigZ4 σ) (μ : Measure PlaquetteConfigZ4)=μ from hP σ] at h
    exact h.symm
  · intro x i j hij
    have h0 : 1<L 0 := by rw [hL]; have := hK 0; omega
    have ha : ∀ x i j,∀ᵐ F ∂(μ : Measure PlaquetteConfigZ4),F x j i= -F x i j :=
      fun x i j ↦ boltzmannPlaquetteLaw_antisymm e₀ _ _ _ x i j
    have hI := stationaryPlaquetteKernel_isotropic_energy μ hP ha i j hij
    unfold stationaryPlaquetteKernel at hI
    simp_rw [← pow_two] at hI
    have hEn := staggeredPlaquetteLaw_energy_density K hK hL hEven Nf hNf m e₀ ξ hm he hξ
    have hv := fermionWeightedPlaquette_variance_translate e₀ ξ _
      (staggeredFermionWeight_translate h0 hEven Nf m e₀ he.ne') x i j
    simp only [staggeredWeightedExpectation_eq] at hv
    have hzero : torusSiteOfZ4 L (0:SiteZ4)=0 := by funext k; simp [torusSiteOfZ4]
    have hval := hF (fun F ↦ (F 0 i j)^2) (by fun_prop)
    simp only [torusPlaquetteConfigZ4,hzero] at hval
    rw [hv,← hval]
    simp only [one_div]
    change (1/2:ℝ)*∑ k : Fin 4,∑ l : Fin 4,∫ F,(F 0 k l)^2 ∂(μ : Measure PlaquetteConfigZ4)=_ at hEn
    rw [hI] at hEn
    calc
      _ = (6*∫ F,(F 0 i j)^2 ∂(μ : Measure PlaquetteConfigZ4))/6 := by ring
      _ = _ := by rw [hEn]; ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
