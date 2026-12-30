/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellCompleteSquare
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NonnegativeGaugeParameterIndependence

/-!
# Maxwell covariance as the actual mean-zero Poisson inverse

Feynman gauge is used only for this quadratic calculation. For gauge
invariant observables the existing native Coulomb disintegration
proves independence of the positive gauge parameter.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def linkSourceLinear (J : NoncompactGaugeConfig L) : NoncompactGaugeConfig L→ₗ[ℝ]ℝ where
  toFun A := ∑ x : Site4D L,∑ ν : Fin 4,J (x,ν)*A (x,ν)
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem linkSourceLinear_harmonic (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν, ∑ x : Site4D L,J (x,ν)=0) (c : Fin 4→ℝ) :
    linkSourceLinear J (harmonicEmbedding L c)=0 := by
  change (∑ x : Site4D L,∑ ν : Fin 4,J (x,ν)*c ν)=0
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hJ,zero_mul,Finset.sum_const_zero]

def sourcePotential (J : NoncompactGaugeConfig L) (hJ : ∀ ν, ∑ x : Site4D L,J (x,ν)=0) :
    NoncompactGaugeConfig L :=
  fun p ↦ ((siteLaplacianEquiv L).symm
    ⟨fun x ↦ -J (x,p.2),by change (∑ x : Site4D L,-J (x,p.2))=0; rw [Finset.sum_neg_distrib,hJ,neg_zero]⟩).val p.1

theorem sourcePotential_mean (J : NoncompactGaugeConfig L) (hJ : ∀ ν, ∑ x : Site4D L,J (x,ν)=0) :
    harmonicMean L (sourcePotential J hJ)=0 := by
  funext ν
  change (∑ x : Site4D L,sourcePotential J hJ (x,ν))/(Fintype.card (Site4D L):ℝ)=0
  have hz : (∑ x : Site4D L,sourcePotential J hJ (x,ν))=0 :=
    ((siteLaplacianEquiv L).symm
      ⟨fun x ↦ -J (x,ν),by change (∑ x : Site4D L,-J (x,ν))=0; rw [Finset.sum_neg_distrib,hJ,neg_zero]⟩).property
  rw [hz,zero_div]

theorem sourcePotential_poisson (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν, ∑ x : Site4D L,J (x,ν)=0) (ν : Fin 4) :
    gaugeDivergence (gaugeGradient (fun x ↦ sourcePotential J hJ (x,ν))) =
      fun x ↦ -J (x,ν) := by
  let χ : SiteZeroMean L := ⟨fun x ↦ -J (x,ν),by change (∑ x : Site4D L,-J (x,ν))=0; rw [Finset.sum_neg_distrib,hJ,neg_zero]⟩
  exact congrArg Subtype.val ((siteLaplacianEquiv L).apply_symm_apply χ)

theorem sourcePotential_pairing (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν, ∑ x : Site4D L,J (x,ν)=0) (A : NoncompactGaugeConfig L) :
    (∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,
        fwdDiff μ (fun y ↦ A (y,ν)) x *
          fwdDiff μ (fun y ↦ sourcePotential J hJ (y,ν)) x)=linkSourceLinear J A := by
  calc
    _ = ∑ ν : Fin 4,∑ x : Site4D L,∑ μ : Fin 4,
        gaugeGradient (fun y ↦ sourcePotential J hJ (y,ν)) (x,μ) *
          gaugeGradient (fun y ↦ A (y,ν)) (x,μ) := by
      simp_rw [gaugeGradient]
      calc
        _ = ∑ x : Site4D L,∑ ν : Fin 4,∑ μ : Fin 4,
            fwdDiff μ (fun y ↦ sourcePotential J hJ (y,ν)) x*fwdDiff μ (fun y ↦ A (y,ν)) x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          simp_rw [mul_comm]
        _ = _ := Finset.sum_comm
    _ = _ := by
      simp_rw [sum_gradient_mul,sourcePotential_poisson J hJ]
      simp only [neg_mul,Finset.sum_neg_distrib,neg_neg]
      change _=∑ x : Site4D L,∑ ν : Fin 4,J (x,ν)*A (x,ν)
      rw [Finset.sum_comm]

theorem sourcePotential_square_completion (J : NoncompactGaugeConfig L)
    (hJ : ∀ ν, ∑ x : Site4D L,J (x,ν)=0) (A : NoncompactGaugeConfig L) :
    maxwellAction (A-sourcePotential J hJ)+gaugeFixingAction 1 (A-sourcePotential J hJ) =
      maxwellAction A+gaugeFixingAction 1 A+
      (maxwellAction (sourcePotential J hJ)+gaugeFixingAction 1 (sourcePotential J hJ))-linkSourceLinear J A := by
  rw [maxwellAction_hodge,maxwellAction_hodge,maxwellAction_hodge,← sourcePotential_pairing J hJ A]
  have hf (x : Site4D L) (μ ν : Fin 4) : fwdDiff μ (fun y ↦ (A-sourcePotential J hJ) (y,ν)) x =
      fwdDiff μ (fun y ↦ A (y,ν)) x-fwdDiff μ (fun y ↦ sourcePotential J hJ (y,ν)) x := by
    unfold fwdDiff
    simp only [Pi.sub_apply]
    ring
  simp_rw [hf,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [mul_assoc,← Finset.mul_sum]
  ring

theorem freeMaxwellSource_variance (e₀ : ℝ) (he : 0<e₀)
    (J : NoncompactGaugeConfig L) (hJ : ∀ ν, ∑ x : Site4D L,J (x,ν)=0) :
    freeMaxwellExpectation L e₀ 1 (fun A ↦ (linkSourceLinear J A)^2)=
      linkSourceLinear J (sourcePotential J hJ) := by
  let V := sourcePotential J hJ
  let E := maxwellAction V+gaugeFixingAction 1 V
  let ℓ := linkSourceLinear J
  have hc (A : NoncompactGaugeConfig L) := sourcePotential_square_completion J hJ A
  have hv := sourcePotential_mean J hJ
  have heq (A : NoncompactGaugeConfig L) :
      freeMaxwellBoltzmannWeight L 1 A*Real.exp (ℓ A)=Real.exp E*freeMaxwellBoltzmannWeight L 1 (A-V) := by
    rw [freeMaxwellBoltzmannWeight,freeMaxwellBoltzmannWeight,← Real.exp_add,← Real.exp_add]
    congr 1
    change _=E-(maxwellAction (A-V)+gaugeFixingAction 1 (A-V))
    rw [hc]
    unfold E ℓ
    ring
  have hT := zeroModeDomain_measurePreserving_meanZeroShift e₀ (-V) (by rw [map_neg,hv,neg_zero])
  have hshift : (∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L 1 (A-V))=
      freeMaxwellPartitionFunction L e₀ 1 := by
    unfold freeMaxwellPartitionFunction
    simp_rw [sub_eq_add_neg]
    exact hT.integral_comp' _
  have hM := freeMaxwell_linear_mgf e₀ 1 he zero_lt_one ℓ (linkSourceLinear_harmonic J hJ)
  have hZ := freeMaxwellPartitionFunction_pos (L := L) e₀ 1 he zero_lt_one
  unfold freeMaxwellExpectation at hM
  simp_rw [heq] at hM
  rw [integral_const_mul,hshift,mul_div_cancel_right₀ _ hZ.ne'] at hM
  have h := Real.exp_injective hM
  have hV := hc V
  change maxwellAction (V-V)+gaugeFixingAction 1 (V-V)=E+E-ℓ V at hV
  simp [maxwellAction,gaugeFixingAction,fieldStrength,gaugeDivergence,fwdDiff,bwdDiff] at hV
  unfold freeMaxwellExpectation
  change (∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L 1 A*(ℓ A)^2)/freeMaxwellPartitionFunction L e₀ 1=ℓ V
  linarith

theorem fieldStrengthSource_gaugeOne (α : Fin 4) (M : ℕ)
    (μB : Measure (twoCutCoulomb (L := L) α M)) [Measure.IsAddHaarMeasure μB]
    (e₀ ξ : ℝ) (hξ : 0<ξ) (f : Site4D L→Fin 4→Fin 4→ℝ) :
    freeMaxwellExpectation L e₀ ξ (fun A ↦ (fieldStrengthPairing f A)^2)=
      freeMaxwellExpectation L e₀ 1 (fun A ↦ (fieldStrengthPairing f A)^2) := by
  let ℓ := fieldStrengthPairingLinear f
  have h := gaugeFixedNonnegativeIntegral_ratio_independent α M e₀ ξ 1 hξ zero_lt_one μB
    (fun A ↦ (ℓ A)^2) (fun _ ↦ 1) (ℓ.continuous_of_finiteDimensional.pow 2).measurable measurable_const
    (fun _ ↦ sq_nonneg _) (fun _ ↦ zero_le_one) (fun A χ ↦ by
      change (fieldStrengthPairing f (A+gaugeGradient χ))^2=_
      simp only [fieldStrengthPairing,fieldStrength_add_gradient]; rfl) (fun _ _ ↦ rfl)
  simpa [freeMaxwellExpectation,freeMaxwellPartitionFunction,ℓ,fieldStrengthPairingLinear] using h

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
