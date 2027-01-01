/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLawEnergy
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.OriginalFermionOS
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaugeParameterIndependence

/-! # Finite-model specializations for gauge independence and exact geometry -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem wilsonGaugeIndependent_actual (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ ξ' : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hξ' : 0<ξ') :
    wilsonPartitionRatio L (2*Nf) κ e₀ ξ=wilsonPartitionRatio L (2*Nf) κ e₀ ξ' ∧
    ∀ (G : PlaquetteConfigZ4→ℝ) (B : ℝ),Continuous G→(∀ F,|G F|≤B)→
      wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ G (torusPlaquetteConfigZ4 A))=
      wilsonExpectation L (2*Nf) κ e₀ ξ' (fun A ↦ G (torusPlaquetteConfigZ4 A)) := by
  let M := 2*K 0
  have hL0 : L 0=2*M := by rw [hL]; dsimp [M]; omega
  have hM : 2≤M := by dsimp [M]; have := hK 0; omega
  refine ⟨wilsonPartitionRatio_gaugeIndependent 0 M hL0 hM Nf κ e₀ ξ ξ' he hξ hξ',?_⟩
  intro G B hGc hB
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L := L) (2*Nf) κ e₀
  exact gaugeFixedPlaquetteExpectation_independent 0 M hL0 hM e₀ ξ ξ' he hξ hξ'
    (wilsonFermionWeight (2*Nf) κ e₀) (continuous_wilsonFermionWeight _ _ _) C hC
    (wilsonFermionWeight_gauge _ _ _) G B hGc hB

theorem staggeredGaugeIndependent_actual (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (m e₀ ξ ξ' : ℝ) (he : 0<e₀) (hξ : 0<ξ) (hξ' : 0<ξ') :
    staggeredPartitionRatio L Nf m e₀ ξ=staggeredPartitionRatio L Nf m e₀ ξ' ∧
    ∀ (G : PlaquetteConfigZ4→ℝ) (B : ℝ),Continuous G→(∀ F,|G F|≤B)→
      staggeredExpectation L Nf m e₀ ξ (fun A ↦ G (torusPlaquetteConfigZ4 A))=
      staggeredExpectation L Nf m e₀ ξ' (fun A ↦ G (torusPlaquetteConfigZ4 A)) := by
  let M := 2*K 0
  have hL0 : L 0=2*M := by rw [hL]; dsimp [M]; omega
  have hM : 2≤M := by dsimp [M]; have := hK 0; omega
  refine ⟨staggeredPartitionRatio_gaugeIndependent 0 M hL0 hM Nf m e₀ ξ ξ' he hξ hξ',?_⟩
  intro G B hGc hB
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L := L) Nf m e₀
  exact gaugeFixedPlaquetteExpectation_independent 0 M hL0 hM e₀ ξ ξ' he hξ hξ'
    (staggeredFermionWeight Nf m e₀) (continuous_staggeredFermionWeight _ _ _) C hC
    (staggeredFermionWeight_gauge _ _ _) G B hGc hB

theorem wilsonFinite_OS_actual (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (α : Fin 4) (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4→ℂ)
    (hΦ : IsPositiveHalfCylinderZ4 α supp Φ) (hupper : ∀ x∈supp,x α<(2*K α:ℤ)) :
    0≤wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (osPlaquetteObservable α Φ A).re) ∧
      wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ (osPlaquetteObservable α Φ A).im)=0 := by
  have hL0 : L α=2*(2*K α) := by rw [hL]; omega
  have hM : 2≤2*K α := by have := hK α; omega
  have hsize (i : Fin 4) : 1<L i := by rw [hL]; have := hK i; omega
  apply wilsonExpectation_os α (2*K α) hL0 hM hsize e₀ ξ he hξ κ Nf
    (wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ) supp Φ hΦ
  exact_mod_cast hupper

theorem staggeredFinite_OS_actual (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ)
    (α : Fin 4) (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4→ℂ)
    (hΦ : IsPositiveHalfCylinderZ4 α supp Φ) (hupper : ∀ x∈supp,x α<(2*K α:ℤ)) :
    0≤staggeredExpectation L Nf m e₀ ξ (fun A ↦ (osPlaquetteObservable α Φ A).re) ∧
      staggeredExpectation L Nf m e₀ ξ (fun A ↦ (osPlaquetteObservable α Φ A).im)=0 := by
  have hL0 : L α=2*(2*K α) := by rw [hL]; omega
  have hM : 2≤2*K α := by have := hK α; omega
  have hsize (i : Fin 4) : 1<L i := by rw [hL]; have := hK i; omega
  have hEven (i : Fin 4) : 2∣L i := ⟨2*K i,by rw [hL]; omega⟩
  apply staggeredExpectation_os α (2*K α) hL0 hM hsize hEven e₀ ξ he hξ m Nf
    (staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ) supp Φ hΦ
  exact_mod_cast hupper

theorem boltzmannPlaquetteLaw_continuous_zero (e₀ : ℝ) (w : NoncompactGaugeConfig L→ℝ)
    (hw : ∀ A,0≤w A) (hi : IntegrableOn w (zeroModeDomain L e₀))
    (D : PlaquetteConfigZ4→ℝ) (hD : Continuous D)
    (hz : ∀ A : NoncompactGaugeConfig L,D (torusPlaquetteConfigZ4 A)=0) :
    ∀ᵐ F ∂(boltzmannPlaquetteLaw e₀ w hw hi : Measure PlaquetteConfigZ4),D F=0 := by
  unfold boltzmannPlaquetteLaw
  change ∀ᵐ F ∂Measure.map (torusPlaquetteConfigZ4 (L := L))
    (boltzmannProbabilityMeasure (volume.restrict (zeroModeDomain L e₀)) w hw hi : Measure (NoncompactGaugeConfig L)),D F=0
  exact (ae_map_iff continuous_torusPlaquetteConfigZ4.measurable.aemeasurable
    ((isClosed_eq hD continuous_const).measurableSet)).mpr (Eventually.of_forall hz)

theorem boltzmannPlaquetteLaw_bianchi (e₀ : ℝ) (w : NoncompactGaugeConfig L→ℝ)
    (hw : ∀ A,0≤w A) (hi : IntegrableOn w (zeroModeDomain L e₀))
    (x : SiteZ4) (lam μ ν : Fin 4) :
    ∀ᵐ F ∂(boltzmannPlaquetteLaw e₀ w hw hi : Measure PlaquetteConfigZ4),bianchiDefectZ4 x lam μ ν F=0 :=
  boltzmannPlaquetteLaw_continuous_zero e₀ w hw hi _ (continuous_bianchiDefectZ4 x lam μ ν)
    (fun A ↦ torusPlaquetteConfigZ4_bianchi A x lam μ ν)

theorem boltzmannPlaquetteLaw_antisymm (e₀ : ℝ) (w : NoncompactGaugeConfig L→ℝ)
    (hw : ∀ A,0≤w A) (hi : IntegrableOn w (zeroModeDomain L e₀)) (x : SiteZ4) (μ ν : Fin 4) :
    ∀ᵐ F ∂(boltzmannPlaquetteLaw e₀ w hw hi : Measure PlaquetteConfigZ4),F x ν μ= -F x μ ν := by
  have h := boltzmannPlaquetteLaw_continuous_zero e₀ w hw hi (fun F ↦ F x ν μ+F x μ ν)
    (by fun_prop) (fun A ↦ by rw [torusPlaquetteConfigZ4_antisymm]; ring)
  exact h.mono fun F hF ↦ by linarith

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
