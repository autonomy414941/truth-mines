/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLimitGeometry
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteScreeningTheorems

/-! # Translation covariance of the genuine finite plaquette laws -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open scoped BoundedContinuousFunction
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
theorem torusPlaquetteConfigZ4_translate (a : SiteZ4) (A : NoncompactGaugeConfig L) :
    torusPlaquetteConfigZ4 (translateRealLinks (torusSiteOfZ4 L a) A)=
      translatePlaquetteConfigZ4 a (torusPlaquetteConfigZ4 A) := by
  funext x μ ν
  unfold torusPlaquetteConfigZ4 translatePlaquetteConfigZ4
  rw [fieldStrength_translateRealLinks]
  change _=fieldStrength A μ ν (torusSiteOfZ4 L (x+a))
  rw [torusSiteOfZ4_add]

theorem fermionWeightedExpectation_translate (e₀ ξ : ℝ) (W : NoncompactGaugeConfig L→ℝ)
    (hW : ∀ a A,W (translateRealLinks a A)=W A)
    (a : Site4D L) (F : NoncompactGaugeConfig L→ℝ) :
    fermionWeightedExpectation e₀ ξ W (fun A ↦ F (translateRealLinks a A))=
      fermionWeightedExpectation e₀ ξ W F := by
  unfold fermionWeightedExpectation
  congr 1
  simp_rw [mul_assoc,← originalMaxwell_integral_real]
  have h := originalMaxwell_integral_translate a e₀ ξ (fun A ↦ W A*F A)
  simpa only [hW] using h

/-- Bounded continuous tests determine a probability measure, so the
identity for expectations is genuine push-forward invariance. -/
theorem plaquetteProbability_map_eq_of_integrals (μ : ProbabilityMeasure PlaquetteConfigZ4)
    (T : PlaquetteConfigZ4→PlaquetteConfigZ4) (hT : Continuous T)
    (h : ∀ f : PlaquetteConfigZ4→ᵇℝ,
        (∫ F,f (T F) ∂(μ : Measure PlaquetteConfigZ4))=∫ F,f F ∂(μ : Measure PlaquetteConfigZ4)) :
    Measure.map T (μ : Measure PlaquetteConfigZ4)=(μ : Measure PlaquetteConfigZ4) := by
  let ν := μ.map T
  have hν : ν.toFiniteMeasure=μ.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    change (∫ F,f F ∂Measure.map T (μ : Measure PlaquetteConfigZ4))=_
    rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact h f
  exact congrArg (fun v : FiniteMeasure PlaquetteConfigZ4 ↦ (v : Measure PlaquetteConfigZ4)) hν

theorem wilsonPlaquetteProbability_translate (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (a : SiteZ4) :
    Measure.map (translatePlaquetteConfigZ4 a)
      (wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4)=
      (wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4) := by
  have h0 : 1<L 0 := by rw [hL]; have := hK 0; omega
  have hZ := wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ
  apply plaquetteProbability_map_eq_of_integrals _ _ (continuous_translatePlaquetteConfigZ4 a)
  intro f
  change (∫ F,((f : PlaquetteConfigZ4→ℝ) ∘ translatePlaquetteConfigZ4 a) F ∂(wilsonPlaquetteProbability (L := L) Nf κ e₀ ξ he hξ : Measure PlaquetteConfigZ4))=_
  rw [integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ hZ _ (f.continuous.comp
      (continuous_translatePlaquetteConfigZ4 a)),
    integral_wilsonPlaquetteProbability Nf κ e₀ ξ he hξ hZ _ f.continuous]
  simp only [Function.comp_apply]
  simp_rw [← torusPlaquetteConfigZ4_translate,← wilsonWeightedExpectation_eq]
  exact fermionWeightedExpectation_translate e₀ ξ _ (wilsonFermionWeight_translate h0 _ κ e₀ he.ne')
    (torusSiteOfZ4 L a) (fun A ↦ f (torusPlaquetteConfigZ4 A))

theorem staggeredPlaquetteProbability_translate (K : Fin 4→ℕ) (hK : ∀ i,1≤K i) (hL : ∀ i,L i=4*K i)
    (hEven : ∀ i,2∣L i) (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ) (a : SiteZ4) :
    Measure.map (translatePlaquetteConfigZ4 a)
      (staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4)=
      (staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4) := by
  have h0 : 1<L 0 := by rw [hL]; have := hK 0; omega
  have hZ := staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ
  apply plaquetteProbability_map_eq_of_integrals _ _ (continuous_translatePlaquetteConfigZ4 a)
  intro f
  change (∫ F,((f : PlaquetteConfigZ4→ℝ) ∘ translatePlaquetteConfigZ4 a) F ∂(staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ : Measure PlaquetteConfigZ4))=_
  rw [integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ hZ _ (f.continuous.comp
      (continuous_translatePlaquetteConfigZ4 a)),
    integral_staggeredPlaquetteProbability hEven Nf m e₀ ξ hm he hξ hZ _ f.continuous]
  simp only [Function.comp_apply]
  simp_rw [← torusPlaquetteConfigZ4_translate,← staggeredWeightedExpectation_eq]
  exact fermionWeightedExpectation_translate e₀ ξ _ (staggeredFermionWeight_translate h0 hEven _ m e₀ he.ne')
    (torusSiteOfZ4 L a) (fun A ↦ f (torusPlaquetteConfigZ4 A))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
