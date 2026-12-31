/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellEnergyJensen

/-! # Single plaquette moments and the actual Maxwell energy sum -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def plaquetteDelta (x : Site4D L) (μ ν : Fin 4) : Site4D L→Fin 4→Fin 4→ℝ :=
  fun y i j ↦ if y=x ∧ i=μ ∧ j=ν then 1 else 0

theorem fieldStrengthPairing_delta (x : Site4D L) (μ ν : Fin 4) (A : NoncompactGaugeConfig L) :
    fieldStrengthPairing (plaquetteDelta x μ ν) A=fieldStrength A μ ν x := by
  classical
  unfold fieldStrengthPairing plaquetteDelta
  have hj (y : Site4D L) (i : Fin 4) : (∑ j : Fin 4,
      (if y=x ∧ i=μ ∧ j=ν then (1:ℝ) else 0)*fieldStrength A i j y)=
      if y=x ∧ i=μ then fieldStrength A i ν y else 0 := by
    by_cases hy : y=x <;> by_cases hi : i=μ <;> simp [hy,hi,ite_mul]
  simp_rw [hj]
  have hi (y : Site4D L) : (∑ i : Fin 4,if y=x ∧ i=μ then fieldStrength A i ν y else 0)=
      if y=x then fieldStrength A μ ν y else 0 := by
    by_cases hy : y=x <;> simp [hy]
  simp_rw [hi]
  simp

def plaquetteLinear (x : Site4D L) (μ ν : Fin 4) :
    NoncompactGaugeConfig L→ₗ[ℝ] ℝ :=
  fieldStrengthPairingLinear (plaquetteDelta x μ ν)

theorem plaquetteLinear_apply (x : Site4D L) (μ ν : Fin 4) (A : NoncompactGaugeConfig L) :
    plaquetteLinear x μ ν A=fieldStrength A μ ν x :=
  fieldStrengthPairing_delta x μ ν A

theorem plaquette_sq_le_energy (x : Site4D L) (μ ν : Fin 4) (A : NoncompactGaugeConfig L) :
    (fieldStrength A μ ν x)^2≤4*maxwellAction A := by
  have h := Finset.single_le_sum (f := fun y : Site4D L ↦ ∑ i : Fin 4,∑ j : Fin 4,
      (fieldStrength A i j y)^2)
    (fun y _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (mem_univ x)
  have h' := Finset.single_le_sum (f := fun i : Fin 4 ↦ ∑ j : Fin 4,(fieldStrength A i j x)^2)
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (mem_univ μ)
  have h'' := Finset.single_le_sum (f := fun j : Fin 4 ↦ (fieldStrength A μ j x)^2)
    (fun j _ ↦ sq_nonneg _) (mem_univ ν)
  unfold maxwellAction
  linarith

theorem weightedPlaquette_integrable (e₀ ξ : ℝ) (W : NoncompactGaugeConfig L→ℝ)
    (hW : Continuous W) (hW0 : ∀ A,0≤W A)
    (hI : IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*maxwellAction A) (zeroModeDomain L e₀))
    (x : Site4D L) (μ ν : Fin 4) :
    IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*(fieldStrength A μ ν x)^2) (zeroModeDomain L e₀) := by
  apply (hI.const_mul 4).mono'
  · have hF : Continuous (fun A : NoncompactGaugeConfig L ↦ fieldStrength A μ ν x) := by
      simp_rw [← plaquetteLinear_apply x μ ν]
      exact (plaquetteLinear x μ ν).continuous_of_finiteDimensional
    exact (((continuous_freeMaxwellBoltzmannWeight ξ).mul hW).mul (hF.pow 2)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun A ↦ by
      have hw : 0≤freeMaxwellBoltzmannWeight L ξ A*W A := mul_nonneg (Real.exp_nonneg _) (hW0 A)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
      have h := mul_le_mul_of_nonneg_left (plaquette_sq_le_energy x μ ν A) hw
      convert h using 1; ring

theorem fermionWeightedEnergy_sum (e₀ ξ : ℝ) (W : NoncompactGaugeConfig L→ℝ)
    (hW : Continuous W) (hW0 : ∀ A,0≤W A)
    (hI : IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*maxwellAction A) (zeroModeDomain L e₀)) :
    fermionWeightedExpectation e₀ ξ W maxwellAction =
      (1/4:ℝ)*∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,
        fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrength A μ ν x)^2) := by
  have hJ := weightedPlaquette_integrable e₀ ξ W hW hW0 hI
  let D := shiftedFermionIntegral e₀ ξ W 0
  let w (A : NoncompactGaugeConfig L) := freeMaxwellBoltzmannWeight L ξ A*W A
  let μ₀ := volume.restrict (zeroModeDomain L e₀)
  have hsum : (∫ A,w A*maxwellAction A ∂μ₀)=
      (1/4:ℝ)*∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,∫ A,w A*(fieldStrength A μ ν x)^2 ∂μ₀ := by
    have hi (x : Site4D L) (i j : Fin 4) :
        Integrable (fun A ↦ w A*(fieldStrength A i j x)^2) μ₀ := hJ x i j
    have hpoint (A : NoncompactGaugeConfig L) : w A*maxwellAction A =
        (1/4:ℝ)*∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,w A*(fieldStrength A μ ν x)^2 := by
      unfold maxwellAction
      simp only [← mul_sum]
      ring
    simp_rw [hpoint]
    rw [integral_const_mul,integral_finsetSum _ (fun x _ ↦ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi x i j)]
    simp_rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi _ i j)]
    simp_rw [integral_finsetSum _ (fun j _ ↦ hi _ _ j)]
  unfold fermionWeightedExpectation
  change (∫ A,w A*maxwellAction A ∂μ₀)/D =
    (1/4:ℝ)*∑ x : Site4D L,∑ i : Fin 4,∑ j : Fin 4,
      (∫ A,w A*(fieldStrength A i j x)^2 ∂μ₀)/D
  rw [hsum,mul_div_assoc]
  simp_rw [Finset.sum_div]

theorem freeMaxwellEnergy_sum (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (hN : 1<Fintype.card (Site4D L)) :
    freeMaxwellExpectation L e₀ ξ maxwellAction =
      (1/4:ℝ)*∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,
        freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2) := by
  have h := fermionWeightedEnergy_sum (L := L) e₀ ξ (fun _ ↦ 1) continuous_const (fun _ ↦ zero_le_one)
    (by simpa only [mul_one] using freeMaxwell_energy_integrable e₀ ξ he hξ hN)
  simpa [fermionWeightedExpectation,shiftedFermionIntegral,freeMaxwellExpectation,freeMaxwellPartitionFunction] using h

theorem fermionWeightedEnergy_le_free (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (hN : 1<Fintype.card (Site4D L)) (W : NoncompactGaugeConfig L→ℝ)
    (hW : Continuous W) (hW0 : ∀ A,0≤W A)
    (hI : IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*maxwellAction A) (zeroModeDomain L e₀))
    (hdom : ∀ x μ ν, fermionWeightedExpectation e₀ ξ W (fun A ↦ (fieldStrength A μ ν x)^2)≤
      freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrength A μ ν x)^2)) :
    fermionWeightedExpectation e₀ ξ W maxwellAction≤freeMaxwellExpectation L e₀ ξ maxwellAction := by
  rw [fermionWeightedEnergy_sum e₀ ξ W hW hW0 hI,freeMaxwellEnergy_sum e₀ ξ he hξ hN]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ hdom x μ ν)
    (by norm_num)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
