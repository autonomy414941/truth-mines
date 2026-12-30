/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FreeTransverseEnergy
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteMaxwellLaplaceDomination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Uniform Maxwell energy lower bound by the genuine Gaussian Laplace law -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def fermionWeightedExpectation (e₀ ξ : ℝ) (W O : NoncompactGaugeConfig L→ℝ) : ℝ :=
  (∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ A*W A*O A)/
    shiftedFermionIntegral e₀ ξ W 0

theorem fermionWeight_energy_integrable (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (hN : 1<Fintype.card (Site4D L))
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ)
    (hC : ∀ A, |W A|≤C) (hW0 : ∀ A, 0≤W A) :
    IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*maxwellAction A) (zeroModeDomain L e₀) := by
  have hi := (freeMaxwell_energy_integrable e₀ ξ he hξ hN).const_mul C
  apply hi.mono'
  · exact (((continuous_freeMaxwellBoltzmannWeight ξ).mul hW).mul continuous_maxwellAction).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun A ↦ by
      have hw : 0≤freeMaxwellBoltzmannWeight L ξ A := Real.exp_nonneg _
      have hM := maxwellAction_nonneg A
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hw (hW0 A)) hM)]
      rw [show C*(freeMaxwellBoltzmannWeight L ξ A*maxwellAction A)=
        freeMaxwellBoltzmannWeight L ξ A*C*maxwellAction A by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hC A)) hw) hM

/-- The determinant bound and the strictly positive compact Haar lower
bound enter only through the numerical upper bound B for the relative density. -/
theorem fermionWeightedEnergy_jensen_lower (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (hN : 1<Fintype.card (Site4D L))
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ)
    (hC : ∀ A, |W A|≤C) (hW0 : ∀ A, 0≤W A)
    (hZ : 0<shiftedFermionIntegral e₀ ξ W 0)
    (B : ℝ) (hB : 1≤B)
    (hcompare : C*freeMaxwellPartitionFunction L e₀ ξ≤B*shiftedFermionIntegral e₀ ξ W 0) :
    Real.exp (-1-2*Real.log B/(3*(Fintype.card (Site4D L)-1):ℕ))≤
      fermionWeightedExpectation e₀ ξ W maxwellAction/freeMaxwellExpectation L e₀ ξ maxwellAction := by
  let ν := volume.restrict (zeroModeDomain L e₀)
  let w (A : NoncompactGaugeConfig L) := freeMaxwellBoltzmannWeight L ξ A*W A
  have hw (A : NoncompactGaugeConfig L) : 0≤w A := mul_nonneg (Real.exp_nonneg _) (hW0 A)
  have hm : Measurable w := ((continuous_freeMaxwellBoltzmannWeight ξ).mul hW).measurable
  have hi : Integrable w ν := freeWeight_mul_integrableOn e₀ ξ he hξ W hW C hC
  have hZ' : 0<∫ A,w A ∂ν := by simpa [ν,w,shiftedFermionIntegral] using hZ
  let μ := boltzmannProbabilityMeasure ν w hw hi
  let d : ℕ := 3*(Fintype.card (Site4D L)-1)
  have hd : 0<d := Nat.mul_pos (by norm_num) (Nat.sub_pos_of_lt hN)
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  let c := 1+2*Real.log B/(d:ℝ)
  have hBp : 0<B := zero_lt_one.trans_le hB
  have hc : 0<c := by unfold c; have := Real.log_nonneg hB; positivity
  let t := Real.exp c-1
  have ht : 0<t := sub_pos.mpr (Real.one_lt_exp_iff.mpr hc)
  let X : NoncompactGaugeConfig L→ℝ := maxwellAction
  have hX : Integrable X (μ : Measure _) :=
    normalizedBoltzmann_integrable_of_mul ν w hw hm hi hZ' X
      (fermionWeight_energy_integrable e₀ ξ he hξ hN W hW C hC hW0)
  let P (A : NoncompactGaugeConfig L) := Real.exp (-t*X A)
  have hP : Continuous P := Real.continuous_exp.comp (continuous_const.mul continuous_maxwellAction)
  have hb (A : NoncompactGaugeConfig L) : |P A|≤1 := by
    unfold P X
    rw [abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (maxwellAction_nonneg A)
  have hIP : Integrable P (μ : Measure _) := Integrable.of_bound hP.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun A ↦ by simpa only [Real.norm_eq_abs] using hb A)
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) (hX.const_mul (-t)) hIP
  rw [integral_const_mul] at hJ
  change Real.exp (-t*(∫ A,X A ∂(μ : Measure _)))≤∫ A,P A ∂(μ : Measure _) at hJ
  have hden : (∫ A,w A ∂ν)=shiftedFermionIntegral e₀ ξ W 0 := by simp [ν,w,shiftedFermionIntegral]
  have hE : (∫ A,X A ∂(μ : Measure _))=fermionWeightedExpectation e₀ ξ W maxwellAction := by
    rw [integral_boltzmannProbabilityMeasure ν w hw hm hi hZ' _,hden]
    rfl
  have hIW : Integrable (fun A ↦ w A*P A) ν :=
    normalizedBoltzmann_mul_integrable_of_integrable ν w hw hm hi hZ' P hIP
  have hIF : Integrable (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*P A) ν :=
    freeWeight_mul_integrableOn e₀ ξ he hξ P hP 1 hb
  have hM : (∫ A,w A*P A ∂ν)≤C*∫ A,freeMaxwellBoltzmannWeight L ξ A*P A ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono hIW (hIF.const_mul C)
    intro A
    have hC' : W A≤C := (le_abs_self _).trans (hC A)
    have hf : 0≤freeMaxwellBoltzmannWeight L ξ A := Real.exp_nonneg _
    unfold w
    dsimp only
    rw [show C*(freeMaxwellBoltzmannWeight L ξ A*P A)=freeMaxwellBoltzmannWeight L ξ A*C*P A by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC' hf) (Real.exp_nonneg _)
  have hfree := freeMaxwell_energy_laplace (L := L) e₀ ξ t he hξ ht.le
  have hFZ := freeMaxwellPartitionFunction_pos (L := L) e₀ ξ he hξ
  have hF : (∫ A,freeMaxwellBoltzmannWeight L ξ A*P A ∂ν)=
      freeMaxwellPartitionFunction L e₀ ξ * (Real.sqrt (1+t))⁻¹^d := by
    change (∫ A,freeMaxwellBoltzmannWeight L ξ A*P A ∂ν)/freeMaxwellPartitionFunction L e₀ ξ =
      _ at hfree
    linarith [(div_eq_iff hFZ.ne').mp hfree]
  have hbound : (∫ A,P A ∂(μ : Measure _))≤B*(Real.sqrt (1+t))⁻¹^d := by
    rw [integral_boltzmannProbabilityMeasure ν w hw hm hi hZ' _,hden]
    apply (div_le_iff₀ hZ).mpr
    rw [hF] at hM
    have h := mul_le_mul_of_nonneg_right hcompare (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (1+t))) d)
    calc
      _ ≤ C*(freeMaxwellPartitionFunction L e₀ ξ * (Real.sqrt (1+t))⁻¹^d) := hM
      _ ≤ _ := by rw [← mul_assoc]; convert h using 1; ring
  rw [hE] at hJ
  have hlog := Real.log_le_log (Real.exp_pos _) (hJ.trans hbound)
  have hs : 0<Real.sqrt (1+t) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.log_exp,Real.log_mul hBp.ne' (pow_ne_zero _ (inv_ne_zero hs.ne')),
    Real.log_pow,Real.log_inv,Real.log_sqrt (by linarith : 0≤1+t),
    show 1+t=Real.exp c by unfold t; ring,Real.log_exp] at hlog
  have hmain : (d:ℝ)/2≤t*fermionWeightedExpectation e₀ ξ W maxwellAction := by
    have heq : Real.log B-(d:ℝ)*(c/2)=-(d:ℝ)/2 := by
      unfold c
      field_simp
      ring
    rw [show (d:ℝ)* (-(c/2))= -(d:ℝ)*(c/2) by ring] at hlog
    linarith
  rw [freeMaxwell_energy_mean (L := L) e₀ ξ he hξ]
  change Real.exp (-1-2*Real.log B/(d:ℝ))≤fermionWeightedExpectation e₀ ξ W maxwellAction/((d:ℝ)/2)
  have hx : 0≤fermionWeightedExpectation e₀ ξ W maxwellAction := by
    rw [← hE]
    exact integral_nonneg maxwellAction_nonneg
  apply (le_div_iff₀ (half_pos hd')).mpr
  have hE' : Real.exp (-1-2*Real.log B/(d:ℝ))=(1+t)⁻¹ := by
    rw [show -1-2*Real.log B/(d:ℝ)=-c by unfold c; ring,Real.exp_neg]
    congr 1
    unfold t
    ring
  rw [hE']
  have h := hmain.trans (show t*fermionWeightedExpectation e₀ ξ W maxwellAction≤
    (1+t)*fermionWeightedExpectation e₀ ξ W maxwellAction by nlinarith)
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ (by linarith : 0<1+t)).mpr
  simpa only [mul_comm] using h

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
