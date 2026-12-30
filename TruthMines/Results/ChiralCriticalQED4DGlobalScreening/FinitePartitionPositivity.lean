/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteMaxwellLaplaceDomination

/-!
# Strict positivity from the interior of the actual harmonic box

An interior positive determinant configuration provides an open
positive-measure set for the Maxwell-weighted law. A nonzero
linear field-strength test cannot vanish on that open set.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Set
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem mem_interior_zeroModeDomain (e₀ : ℝ) (A : NoncompactGaugeConfig L)
    (hA : ∀ μ, harmonicMean L A μ ∈ Ioo 0 (2*Real.pi/(e₀*(L μ:ℝ)))) :
    A∈interior (zeroModeDomain L e₀) := by
  let U := ⋂ μ : Fin 4, (fun B : NoncompactGaugeConfig L ↦ harmonicMean L B μ) ⁻¹'
    Ioo 0 (2*Real.pi/(e₀*(L μ:ℝ)))
  have ho : IsOpen U := isOpen_iInter_of_finite fun μ ↦ isOpen_Ioo.preimage
    ((continuous_apply μ).comp (harmonicMean L).continuous_of_finiteDimensional)
  have hs : U⊆zeroModeDomain L e₀ := by
    intro B hB
    rw [zeroModeDomain_iff_harmonicMean]
    intro μ
    exact Ioo_subset_Ico_self (Set.mem_iInter.mp hB μ)
  exact interior_maximal hs ho (Set.mem_iInter.mpr hA)

theorem integral_pos_of_interiorWitness (e₀ : ℝ) (F : NoncompactGaugeConfig L→ℝ)
    (hF : Continuous F) (hF0 : ∀ A, 0≤F A) (hI : IntegrableOn F (zeroModeDomain L e₀))
    (A : NoncompactGaugeConfig L) (hA : A∈interior (zeroModeDomain L e₀)) (hA0 : 0<F A) :
    0<∫ B in zeroModeDomain L e₀,F B := by
  let D := zeroModeDomain L e₀
  let U := Function.support F ∩ interior D
  have hU : IsOpen U := hF.isOpen_support.inter isOpen_interior
  have hne : U.Nonempty := ⟨A,hA0.ne',hA⟩
  rw [integral_pos_iff_support_of_nonneg hF0 hI]
  have hpos : 0<(volume : Measure (NoncompactGaugeConfig L)).restrict D U := by
    rw [Measure.restrict_apply hU.measurableSet,inter_eq_left.mpr (fun B hB ↦ interior_subset hB.2)]
    exact hU.measure_pos volume hne
  exact hpos.trans_le (measure_mono inter_subset_left)

theorem shiftedFermionIntegral_zero_pos_of_witness (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (hW0 : ∀ A, 0≤W A)
    (A : NoncompactGaugeConfig L) (hA : A∈interior (zeroModeDomain L e₀)) (hA0 : 0<W A) :
    0<shiftedFermionIntegral e₀ ξ W 0 := by
  simpa only [shiftedFermionIntegral,add_zero] using integral_pos_of_interiorWitness e₀
    (fun B ↦ freeMaxwellBoltzmannWeight L ξ B*W B)
    ((continuous_freeMaxwellBoltzmannWeight ξ).mul hW)
    (fun B ↦ mul_nonneg (Real.exp_nonneg _) (hW0 B))
    (freeWeight_mul_integrableOn e₀ ξ he hξ W hW C hC)
    A hA (mul_pos (Real.exp_pos _) hA0)

theorem fermion_linear_secondMoment_pos_of_witness (e₀ ξ : ℝ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (hW0 : ∀ A, 0≤W A)
    (ℓ : NoncompactGaugeConfig L→ₗ[ℝ] ℝ)
    (hℓ : 0<freeMaxwellExpectation L e₀ ξ (fun A ↦ (ℓ A)^2))
    (hI : IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*(ℓ A)^2)
      (zeroModeDomain L e₀))
    (A : NoncompactGaugeConfig L) (hA : A∈interior (zeroModeDomain L e₀)) (hA0 : 0<W A)
    (hZ : 0<shiftedFermionIntegral e₀ ξ W 0) :
    0<(∫ B in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ B*W B*(ℓ B)^2)/
      shiftedFermionIntegral e₀ ξ W 0 := by
  have hnonzero : ∃ B, ℓ B≠0 := by
    by_contra! h
    simpa [freeMaxwellExpectation,h] using hℓ
  obtain ⟨v,hv⟩ := hnonzero
  let U := {B : NoncompactGaugeConfig L | 0<W B} ∩ interior (zeroModeDomain L e₀)
  have hU : IsOpen U := (isOpen_lt continuous_const hW).inter isOpen_interior
  have hAU : A∈U := ⟨hA0,hA⟩
  have hne : ∃ B∈U, ℓ B≠0 := by
    by_cases h : ℓ A=0
    · let γ (t : ℝ) := A+t•v
      have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have h0 : (0:ℝ) ∈ γ ⁻¹' U := by simpa [γ] using hAU
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ) 0 h0
      let t := ε/2
      have ht : 0<t := by unfold t; positivity
      refine ⟨γ t,hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht,t] using half_lt_self hε),?_⟩
      unfold γ
      rw [map_add,map_smul,h,zero_add,smul_eq_mul]
      exact mul_ne_zero ht.ne' hv
    · exact ⟨A,hAU,h⟩
  obtain ⟨B,hB,hB0⟩ := hne
  refine div_pos (integral_pos_of_interiorWitness e₀ _
    (((continuous_freeMaxwellBoltzmannWeight ξ).mul hW).mul
      (ℓ.continuous_of_finiteDimensional.pow 2))
    (fun A ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hW0 A)) (sq_nonneg _))
    hI B hB.2 (mul_pos (mul_pos (Real.exp_pos _) hB.1) (sq_pos_of_ne_zero hB0))) hZ

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
