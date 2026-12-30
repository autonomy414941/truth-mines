/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualMomentumScreening
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ModelFiniteLawFacts
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualRescaledEnergy

/-! # Finite-volume conjunction assembly

The isotropic law is supplied by the separate symmetry chapter.
All other clauses are the actual previously proved finite-volume
estimates, including all parameters and the non-vacuous full flux mode.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

theorem wilsonFiniteAssembly
    (hIso : (∀ (K : Fin 4 → ℕ), (∀ μ : Fin 4, 1 ≤ K μ) →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ : Fin 4, L μ = 4 * K μ) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (κ e₀ ξ₀ : ℝ), 0 < e₀ → 0 < ξ₀ →
((∀ μ ν : Fin 4, L μ = L ν) →
          (∀ (σ : Equiv.Perm (Fin 4)) (G : PlaquetteConfigZ4 → ℝ) (B : ℝ),
            Continuous G →
            (∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
            wilsonExpectation L (2 * Nf) κ e₀ ξ₀
                (fun A => G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A))) =
              wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => G (torusPlaquetteConfigZ4 A))) ∧
          (∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν →
            wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) =
              (1 / 2 : ℝ) * (1 - 1 / (Fintype.card (Site4D L) : ℝ)) *
                wilsonMaxwellEnergyRatio L (2 * Nf) κ e₀ ξ₀))) ) :
  (∀ (K : Fin 4 → ℕ), (∀ μ : Fin 4, 1 ≤ K μ) →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ : Fin 4, L μ = 4 * K μ) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (κ e₀ ξ₀ : ℝ), 0 < e₀ → 0 < ξ₀ →
        0 < freeMaxwellPartitionFunction L e₀ ξ₀ ∧
        0 < wilsonPartitionFunction L (2 * Nf) κ e₀ ξ₀ ∧
        (∀ ξ₁ : ℝ, 0 < ξ₁ →
          wilsonPartitionRatio L (2 * Nf) κ e₀ ξ₀ =
            wilsonPartitionRatio L (2 * Nf) κ e₀ ξ₁ ∧
          ∀ (G : PlaquetteConfigZ4 → ℝ) (B : ℝ),
            Continuous G →
            (∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
            wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => G (torusPlaquetteConfigZ4 A)) =
              wilsonExpectation L (2 * Nf) κ e₀ ξ₁ (fun A => G (torusPlaquetteConfigZ4 A))) ∧
        (∀ h : NoncompactGaugeConfig L,
          wilsonShiftedPartitionFunction L (2 * Nf) κ e₀ ξ₀ h ≤
            wilsonPartitionFunction L (2 * Nf) κ e₀ ξ₀ ∧
          wilsonShiftedZeroModeAverage L (2 * Nf) κ h ≤
            wilsonZeroModeAverage L (2 * Nf) κ) ∧
        ((16 * κ ^ 8) ^ (Nf * Fintype.card (Site4D L)) ≤
            wilsonCompactHaarPartition L (2 * Nf) κ ∧
          (|κ| < 1 / 8 →
            ((1 - 8 * |κ|) ^ 2) ^ (4 * Nf * Fintype.card (Site4D L)) ≤
              wilsonCompactHaarPartition L (2 * Nf) κ) ∧
          wilsonZeroModeAverage L (2 * Nf) κ ≤
            (1 + 8 * |κ|) ^ (8 * Nf * Fintype.card (Site4D L))) ∧
        (∀ (e₁ e₂ : ℝ), 0 < e₁ → e₁ ≤ e₂ →
          0 < wilsonCompactHaarPartition L (2 * Nf) κ ∧
          wilsonCompactHaarPartition L (2 * Nf) κ ≤
            wilsonPartitionRatio L (2 * Nf) κ e₂ ξ₀ ∧
          wilsonPartitionRatio L (2 * Nf) κ e₂ ξ₀ ≤
            wilsonPartitionRatio L (2 * Nf) κ e₁ ξ₀ ∧
          wilsonPartitionRatio L (2 * Nf) κ e₁ ξ₀ ≤
            wilsonZeroModeAverage L (2 * Nf) κ ∧
          e₁ ^ 2 * wilsonMaxwellEnergyRatio L (2 * Nf) κ e₁ ξ₀ ≤
            e₂ ^ 2 * wilsonMaxwellEnergyRatio L (2 * Nf) κ e₂ ξ₀) ∧
        (wilsonUniformMaxwellRatioLowerBound L Nf ≤
            wilsonMaxwellEnergyRatio L (2 * Nf) κ e₀ ξ₀ ∧
          wilsonMaxwellEnergyRatio L (2 * Nf) κ e₀ ξ₀ ≤ 1) ∧
        (∀ (f : Site4D L → Fin 4 → Fin 4 → ℝ),
          wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => Real.exp (fieldStrengthPairing f A)) ≤
            Real.exp
              ((1 / 2 : ℝ) *
                freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
          freeMaxwellExpectation L e₀ ξ₀ (fun A => Real.exp (fieldStrengthPairing f A)) =
            Real.exp
              ((1 / 2 : ℝ) *
                freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2))) ∧
        (∀ (f : Site4D L → Fin 4 → Fin 4 → ℝ),
          (0 < freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2) →
            0 < wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
          wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2) ≤
            freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
        (∀ (α : Fin 4) (q : Fin 4 → ℤ), 0 < axisMomentumSq L α q →
          0 < wilsonFullMomentumAxisZ3 L (2 * Nf) κ e₀ ξ₀ α q ∧
          wilsonFullMomentumAxisZ3 L (2 * Nf) κ e₀ ξ₀ α q ≤ 1) ∧
        (∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν →
          plaquetteVarianceLowerBound e₀ ≤
            wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) ∧
          wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) ≤
            freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2)) ∧
        ((∀ μ ν : Fin 4, L μ = L ν) →
          (∀ (σ : Equiv.Perm (Fin 4)) (G : PlaquetteConfigZ4 → ℝ) (B : ℝ),
            Continuous G →
            (∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
            wilsonExpectation L (2 * Nf) κ e₀ ξ₀
                (fun A => G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A))) =
              wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => G (torusPlaquetteConfigZ4 A))) ∧
          (∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν →
            wilsonExpectation L (2 * Nf) κ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) =
              (1 / 2 : ℝ) * (1 - 1 / (Fintype.card (Site4D L) : ℝ)) *
                wilsonMaxwellEnergyRatio L (2 * Nf) κ e₀ ξ₀)) ∧
        (∀ (α : Fin 4) (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4 → ℂ),
          IsPositiveHalfCylinderZ4 α supp Φ →
          (∀ x ∈ supp, x α < (2 * K α : ℤ)) →
          0 ≤ wilsonExpectation L (2 * Nf) κ e₀ ξ₀
                (fun A =>
                  (star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A))) *
                    Φ (torusPlaquetteConfigZ4 A)).re) ∧
          wilsonExpectation L (2 * Nf) κ e₀ ξ₀
            (fun A =>
              (star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A))) *
                Φ (torusPlaquetteConfigZ4 A)).im) = 0)) := by
  intro K hK L inst hL Nf hNf κ e₀ ξ he hξ
  have hs (μ : Fin 4) : 4≤L μ := by rw [hL]; have := hK μ; omega
  have hZ := wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ
  have hOrder := wilsonChargeOrder K hK hL Nf κ ξ hξ
  have hEnergy := wilsonFiniteEnergyAndPlaquette K hK hL Nf κ e₀ ξ he hξ
  refine ⟨freeMaxwellPartitionFunction_pos e₀ ξ he hξ,hZ,
    (fun ξ' hξ' ↦ wilsonGaugeIndependent_actual K hK hL Nf κ e₀ ξ ξ' he hξ hξ'),
    (fun h ↦ ⟨wilsonShiftedPartitionFunction_domination K hK hL Nf κ e₀ ξ he hξ h,hOrder.2.2 h⟩),
    ⟨wilsonCompactHaarPartition_topWinding_lower hs Nf κ,
      wilsonCompactHaarPartition_subcritical_lower Nf κ,wilsonZeroModeAverage_upper Nf κ⟩,
    (fun e₁ e₂ he₁ he12 ↦ ⟨wilsonCompactHaarPartition_positive hs Nf κ,
      wilsonCompactHaarPartition_le_ratio K hK hL Nf κ e₂ ξ (he₁.trans_le he12) hξ,
      hOrder.1 e₁ e₂ he₁ he12,hOrder.2.1 e₁ he₁,
      wilsonRescaledEnergyRatio_monotone K hK hL Nf κ ξ hξ e₁ e₂ he₁ he12⟩),
    ⟨hEnergy.1,hEnergy.2.1⟩,
    (fun f ↦ ⟨(wilsonFieldStrength_domination_actual K hK hL Nf κ e₀ ξ he hξ f).1,
      freeMaxwell_fieldStrength_mgf e₀ ξ he hξ f⟩),
    (fun f ↦ (wilsonFieldStrength_domination_actual K hK hL Nf κ e₀ ξ he hξ f).2),
    wilsonFullMomentumAxisZ3_screening K hK hL Nf κ e₀ ξ he hξ,
    hEnergy.2.2,hIso K hK L hL Nf hNf κ e₀ ξ he hξ,?_⟩
  intro α supp Φ hΦ hupper
  simpa only [osPlaquetteObservable, mul_comm] using wilsonFinite_OS_actual K hK hL Nf κ e₀ ξ he hξ α supp Φ hΦ hupper

theorem staggeredFiniteAssembly
    (hIso : (∀ (K : Fin 4 → ℕ), (∀ μ : Fin 4, 1 ≤ K μ) →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ : Fin 4, L μ = 4 * K μ) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (m₀ e₀ ξ₀ : ℝ), 0 ≤ m₀ → 0 < e₀ → 0 < ξ₀ →
((∀ μ ν : Fin 4, L μ = L ν) →
          (∀ (σ : Equiv.Perm (Fin 4)) (G : PlaquetteConfigZ4 → ℝ) (B : ℝ),
            Continuous G →
            (∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
            staggeredExpectation L Nf m₀ e₀ ξ₀
                (fun A => G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A))) =
              staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => G (torusPlaquetteConfigZ4 A))) ∧
          (∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν →
            staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) =
              (1 / 2 : ℝ) * (1 - 1 / (Fintype.card (Site4D L) : ℝ)) *
                staggeredMaxwellEnergyRatio L Nf m₀ e₀ ξ₀))) ) :
  (∀ (K : Fin 4 → ℕ), (∀ μ : Fin 4, 1 ≤ K μ) →
    ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ : Fin 4, L μ = 4 * K μ) →
      ∀ (Nf : ℕ), 1 ≤ Nf →
      ∀ (m₀ e₀ ξ₀ : ℝ), 0 ≤ m₀ → 0 < e₀ → 0 < ξ₀ →
        0 < freeMaxwellPartitionFunction L e₀ ξ₀ ∧
        0 < staggeredPartitionFunction L Nf m₀ e₀ ξ₀ ∧
        (∀ ξ₁ : ℝ, 0 < ξ₁ →
          staggeredPartitionRatio L Nf m₀ e₀ ξ₀ =
            staggeredPartitionRatio L Nf m₀ e₀ ξ₁ ∧
          ∀ (G : PlaquetteConfigZ4 → ℝ) (B : ℝ),
            Continuous G →
            (∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
            staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => G (torusPlaquetteConfigZ4 A)) =
              staggeredExpectation L Nf m₀ e₀ ξ₁ (fun A => G (torusPlaquetteConfigZ4 A))) ∧
        (∀ h : NoncompactGaugeConfig L,
          staggeredShiftedPartitionFunction L Nf m₀ e₀ ξ₀ h ≤
            staggeredPartitionFunction L Nf m₀ e₀ ξ₀ ∧
          staggeredShiftedZeroModeAverage L Nf m₀ h ≤
            staggeredZeroModeAverage L Nf m₀) ∧
        ((m₀ ^ 2 + 1 / 4) ^ (Nf * (Fintype.card (Site4D L) / 2)) ≤
            staggeredCompactHaarPartition L Nf m₀ ∧
          staggeredZeroModeAverage L Nf m₀ ≤
            (m₀ ^ 2 + 4) ^ (Nf * (Fintype.card (Site4D L) / 2))) ∧
        (∀ (e₁ e₂ : ℝ), 0 < e₁ → e₁ ≤ e₂ →
          0 < staggeredCompactHaarPartition L Nf m₀ ∧
          staggeredCompactHaarPartition L Nf m₀ ≤
            staggeredPartitionRatio L Nf m₀ e₂ ξ₀ ∧
          staggeredPartitionRatio L Nf m₀ e₂ ξ₀ ≤
            staggeredPartitionRatio L Nf m₀ e₁ ξ₀ ∧
          staggeredPartitionRatio L Nf m₀ e₁ ξ₀ ≤
            staggeredZeroModeAverage L Nf m₀ ∧
          e₁ ^ 2 * staggeredMaxwellEnergyRatio L Nf m₀ e₁ ξ₀ ≤
            e₂ ^ 2 * staggeredMaxwellEnergyRatio L Nf m₀ e₂ ξ₀) ∧
        (staggeredUniformMaxwellRatioLowerBound L Nf ≤
            staggeredMaxwellEnergyRatio L Nf m₀ e₀ ξ₀ ∧
          staggeredMaxwellEnergyRatio L Nf m₀ e₀ ξ₀ ≤ 1) ∧
        (∀ (f : Site4D L → Fin 4 → Fin 4 → ℝ),
          staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => Real.exp (fieldStrengthPairing f A)) ≤
            Real.exp
              ((1 / 2 : ℝ) *
                freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2))) ∧
        (∀ (f : Site4D L → Fin 4 → Fin 4 → ℝ),
          (0 < freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2) →
            0 < staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
          staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2) ≤
            freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrengthPairing f A) ^ 2)) ∧
        (∀ (α : Fin 4) (q : Fin 4 → ℤ), 0 < axisMomentumSq L α q →
          0 < staggeredFullMomentumAxisZ3 L Nf m₀ e₀ ξ₀ α q ∧
          staggeredFullMomentumAxisZ3 L Nf m₀ e₀ ξ₀ α q ≤ 1) ∧
        (∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν →
          plaquetteVarianceLowerBound e₀ ≤
            staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) ∧
          staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) ≤
            freeMaxwellExpectation L e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2)) ∧
        ((∀ μ ν : Fin 4, L μ = L ν) →
          (∀ (σ : Equiv.Perm (Fin 4)) (G : PlaquetteConfigZ4 → ℝ) (B : ℝ),
            Continuous G →
            (∀ F : PlaquetteConfigZ4, |G F| ≤ B) →
            staggeredExpectation L Nf m₀ e₀ ξ₀
                (fun A => G (permPlaquetteConfigZ4 σ (torusPlaquetteConfigZ4 A))) =
              staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => G (torusPlaquetteConfigZ4 A))) ∧
          (∀ (x : Site4D L) (μ ν : Fin 4), μ ≠ ν →
            staggeredExpectation L Nf m₀ e₀ ξ₀ (fun A => (fieldStrength A μ ν x) ^ 2) =
              (1 / 2 : ℝ) * (1 - 1 / (Fintype.card (Site4D L) : ℝ)) *
                staggeredMaxwellEnergyRatio L Nf m₀ e₀ ξ₀)) ∧
        (∀ (α : Fin 4) (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4 → ℂ),
          IsPositiveHalfCylinderZ4 α supp Φ →
          (∀ x ∈ supp, x α < (2 * K α : ℤ)) →
          0 ≤ staggeredExpectation L Nf m₀ e₀ ξ₀
                (fun A =>
                  (star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A))) *
                    Φ (torusPlaquetteConfigZ4 A)).re) ∧
          staggeredExpectation L Nf m₀ e₀ ξ₀
            (fun A =>
              (star (Φ (reflectPlaquetteConfigZ4 α (torusPlaquetteConfigZ4 A))) *
                Φ (torusPlaquetteConfigZ4 A)).im) = 0)) := by
  intro K hK L inst hL Nf hNf m e₀ ξ hm he hξ
  have hs (μ : Fin 4) : 4≤L μ := by rw [hL]; have := hK μ; omega
  have hEven (μ : Fin 4) : 2∣L μ := ⟨2*K μ,by rw [hL]; omega⟩
  have hZ := staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ
  have hOrder := staggeredChargeOrder K hK hL Nf m ξ hm hξ
  have hEnergy := staggeredFiniteEnergyAndPlaquette K hK hL Nf hNf m e₀ ξ hm he hξ
  refine ⟨freeMaxwellPartitionFunction_pos e₀ ξ he hξ,hZ,
    (fun ξ' hξ' ↦ staggeredGaugeIndependent_actual K hK hL Nf m e₀ ξ ξ' he hξ hξ'),
    (fun h ↦ ⟨staggeredShiftedPartitionFunction_domination K hK hL Nf m e₀ ξ hm he hξ h,hOrder.2.2 h⟩),
    ⟨staggeredCompactHaarPartition_monomerDimer_lower hs hEven Nf hNf m hm,
      staggeredZeroModeAverage_upper hs hEven Nf m hm⟩,
    (fun e₁ e₂ he₁ he12 ↦ ⟨staggeredCompactHaarPartition_positive hs hEven Nf hNf m hm,
      staggeredCompactHaarPartition_le_ratio K hK hL Nf m e₂ ξ hm (he₁.trans_le he12) hξ,
      hOrder.1 e₁ e₂ he₁ he12,hOrder.2.1 e₁ he₁,
      staggeredRescaledEnergyRatio_monotone K hK hL Nf hNf m ξ hm hξ e₁ e₂ he₁ he12⟩),
    ⟨hEnergy.1,hEnergy.2.1⟩,
    (fun f ↦ (staggeredFieldStrength_domination_actual K hK hL Nf m e₀ ξ hm he hξ f).1),
    (fun f ↦ (staggeredFieldStrength_domination_actual K hK hL Nf m e₀ ξ hm he hξ f).2),
    staggeredFullMomentumAxisZ3_screening K hK hL Nf m e₀ ξ hm he hξ,
    hEnergy.2.2,hIso K hK L hL Nf hNf m e₀ ξ hm he hξ,?_⟩
  intro α supp Φ hΦ hupper
  simpa only [osPlaquetteObservable, mul_comm] using staggeredFinite_OS_actual K hK hL Nf hNf m e₀ ξ hm he hξ α supp Φ hΦ hupper

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
