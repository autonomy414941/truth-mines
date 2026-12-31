/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteExternalDomination
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FreeMaxwellMoments

/-!
# Exact completion of the square on the harmonic fundamental domain

The mode chart of the original positive Maxwell quadratic form
gives the genuine mean-zero translation. It preserves the original
Lebesgue harmonic fundamental domain. The exponent is exactly one
half of the original free Maxwell second moment.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem zeroModeDomain_measurePreserving_meanZeroShift (e₀ : ℝ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0) :
    MeasurePreserving (MeasurableEquiv.addRight v)
      (volume.restrict (zeroModeDomain L e₀)) (volume.restrict (zeroModeDomain L e₀)) := by
  let T := MeasurableEquiv.addRight v
  let D := zeroModeDomain L e₀
  have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume v
  have hD : T ⁻¹' D=D := by
    ext A
    change A+v∈zeroModeDomain L e₀ ↔ A∈zeroModeDomain L e₀
    rw [zeroModeDomain_iff_harmonicMean,zeroModeDomain_iff_harmonicMean,map_add,hv,add_zero]
  refine ⟨T.measurable,?_⟩
  change Measure.map T (volume.restrict D)=volume.restrict D
  ext s hs
  rw [Measure.map_apply T.measurable hs,Measure.restrict_apply (T.measurable hs),Measure.restrict_apply hs]
  calc
    _ = volume (T ⁻¹' (s∩D)) := by rw [Set.preimage_inter,hD]
    _ = _ := by rw [← Measure.map_apply T.measurable (hs.inter (zeroModeDomain_measurable e₀)),hT.map_eq]

theorem maxwell_complete_square (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (ℓ : NoncompactGaugeConfig L→ₗ[ℝ] ℝ) (hℓ : ∀ c, ℓ (harmonicEmbedding L c)=0) :
    ∃ v : NoncompactGaugeConfig L, harmonicMean L v=0 ∧
      ∀ A, freeMaxwellBoltzmannWeight L ξ A * Real.exp (ℓ A) =
        Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ ξ (fun B ↦ (ℓ B)^2)) *
          freeMaxwellBoltzmannWeight L ξ (A-v) := by
  obtain ⟨a,b,ha,hQ⟩ := meanZeroMaxwell_positive_modes (L := L) ξ hξ
  let k i := modeLinear b ℓ (Pi.single i 1)
  let t i := k i/(2*a i)
  let v := maxwellModeChart b (0,t)
  let X (y : MeanZeroModeIndex L→ℝ) := ∑ i, k i*y i
  have hX : Continuous X := by unfold X; fun_prop
  have hsec : freeMaxwellExpectation L e₀ ξ (fun A ↦ (ℓ A)^2) = (modeSumVariance a ha k:ℝ) := by
    exact (freeMaxwellExpectation_modes_nonneg e₀ ξ he a ha b hQ
      (fun A ↦ (ℓ A)^2) (fun y ↦ (X y)^2)
      (ℓ.continuous_of_finiteDimensional.pow 2).measurable (hX.pow 2).measurable
      (fun _ ↦ sq_nonneg _)
      (fun z ↦ congrArg (fun r : ℝ ↦ r^2) (linearObservable_eq_modes b ℓ hℓ z))).trans
      (modeSum_secondMoment a ha k)
  have hvar : (1/2:ℝ)*freeMaxwellExpectation L e₀ ξ (fun A ↦ (ℓ A)^2) =
      ∑ i, k i^2/(4*a i) := by
    rw [hsec]
    change (1/2:ℝ)*(∑ i, k i^2*(positiveModeVariance (a i) (ha i):ℝ))=_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (1/2:ℝ)*(k i^2*(2*a i)⁻¹)=k i^2/(4*a i)
    field_simp [(ha i).ne']
    ring
  refine ⟨v,maxwellModeChart_mean b (0,t),?_⟩
  intro A
  obtain ⟨z,rfl⟩ := (maxwellModeChart b).surjective A
  unfold v freeMaxwellBoltzmannWeight
  rw [← Real.exp_add,← Real.exp_add,hvar,maxwellModeChart_action ξ a b hQ,
    ← map_sub,maxwellModeChart_action ξ a b hQ,linearObservable_eq_modes b ℓ hℓ]
  congr 1
  simp only [Prod.snd_sub]
  change -(∑ i, a i*(z.2 i)^2)+(∑ i, k i*z.2 i) =
    (∑ i, k i^2/(4*a i))-(∑ i, a i*(z.2 i-t i)^2)
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold t
  field_simp [(ha i).ne']
  ring

theorem maxwell_shiftedIntegral_complete_square (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (ℓ : NoncompactGaugeConfig L→ₗ[ℝ] ℝ) (hℓ : ∀ c, ℓ (harmonicEmbedding L c)=0) :
    ∃ v : NoncompactGaugeConfig L, harmonicMean L v=0 ∧
      ∀ W : NoncompactGaugeConfig L→ℝ,
        (∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ A*W A*Real.exp (ℓ A)) =
        Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ ξ (fun B ↦ (ℓ B)^2))*
          shiftedFermionIntegral e₀ ξ W v := by
  obtain ⟨v,hv,hpoint⟩ := maxwell_complete_square e₀ ξ he hξ ℓ hℓ
  refine ⟨v,hv,?_⟩
  intro W
  have htrans := (zeroModeDomain_measurePreserving_meanZeroShift e₀ v hv).integral_comp'
    (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*Real.exp (ℓ A))
  rw [← htrans]
  change (∫ A in zeroModeDomain L e₀, freeMaxwellBoltzmannWeight L ξ (A+v)*W (A+v)*
    Real.exp (ℓ (A+v))) = _
  have hpt (A : NoncompactGaugeConfig L) :
      freeMaxwellBoltzmannWeight L ξ (A+v)*W (A+v)*Real.exp (ℓ (A+v)) =
      Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ ξ (fun B ↦ (ℓ B)^2))*
        (freeMaxwellBoltzmannWeight L ξ A*W (A+v)) := by
    rw [mul_right_comm,hpoint,add_sub_cancel_right]
    ring
  simp_rw [hpt,integral_const_mul]
  rfl

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
