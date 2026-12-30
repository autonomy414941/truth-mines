/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombComplexIntegral
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicGaussianNormalization

/-!
# Diagonal coordinate changes for the actual Maxwell measure

The same Haar measure calculation applies both to the full mean-zero
Maxwell modes and to separately diagonalized transverse and divergence modes.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]
variable {ι : Type*} [Fintype ι]

/-- Pull back by an actual linear coordinate isomorphism, with the
physical harmonic domain and the specified quadratic form. -/
theorem maxwellDiagonalChart_measure (e₀ ξ : ℝ)
    (E : ((Fin 4→ℝ) × (ι→ℝ)) ≃ₗ[ℝ] NoncompactGaugeConfig L)
    (a : ι→ℝ) (ha : ∀ i, 0<a i)
    (hD : ∀ z, E z∈zeroModeDomain L e₀ ↔ z.1∈harmonicBox L e₀)
    (hQ : ∀ z, maxwellAction (E z)+gaugeFixingAction ξ (E z)=∑ i,a i*(z.2 i)^2) :
    ∃ k : ℝ≥0∞, 0<k ∧ k<∞ ∧
      Measure.map E.symm (originalMaxwellMeasure (L := L) e₀ ξ) =
        k • ((volume : Measure (Fin 4→ℝ)).restrict (harmonicBox L e₀)).prod
          (Measure.pi fun i ↦ normalModeMeasure (a i)) := by
  let μ := Measure.map E.symm (volume : Measure (NoncompactGaugeConfig L))
  let ν := (volume : Measure ((Fin 4→ℝ) × (ι→ℝ)))
  have : Measure.IsAddHaarMeasure μ := Measure.MapLinearEquiv.isAddHaarMeasure _ E.symm
  have : Measure.IsAddHaarMeasure ν := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Fin 4→ℝ)).prod (volume : Measure (ι→ℝ)))
    infer_instance
  let c := Measure.addHaarScalarFactor μ ν
  have hc : 0<c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have hmap : Measure.map E.symm (volume : Measure (NoncompactGaugeConfig L))=
      c • (volume : Measure ((Fin 4→ℝ) × (ι→ℝ))) := Measure.isAddLeftInvariant_eq_smul μ ν
  refine ⟨(c:ℝ≥0∞)*ENNReal.ofReal (∏ i, normalModeMass (a i)),?_ ,?_,?_⟩
  · exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne')
      (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ normalModeMass_pos _)).ne')
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  let T := E.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let U : Set ((Fin 4→ℝ) × (ι→ℝ)) := harmonicBox L e₀ ×ˢ Set.univ
  let f (y : ι→ℝ) := ENNReal.ofReal (Real.exp (-∑ i,a i*y i^2))
  have hU : MeasurableSet U := (harmonicBox_measurable L e₀).prod MeasurableSet.univ
  have hpre : zeroModeDomain L e₀=T ⁻¹' U := by
    ext A
    obtain ⟨z,rfl⟩ := T.symm.surjective A
    rw [Set.mem_preimage,MeasurableEquiv.apply_symm_apply]
    change E z∈zeroModeDomain L e₀ ↔ z∈U
    simpa [U] using hD z
  have hf : Measurable f := by unfold f; fun_prop
  have hW (A : NoncompactGaugeConfig L) : ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A)=f (T A).2 := by
    have h := hQ (E.symm A)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [freeMaxwellBoltzmannWeight,h]
    rfl
  unfold originalMaxwellMeasure
  simp_rw [hW]
  rw [hpre]
  change Measure.map T ((volume.restrict (T ⁻¹' U)).withDensity
    ((fun z : (Fin 4→ℝ) × (ι→ℝ) ↦ f z.2)∘T))=_
  rw [map_restrict_withDensity_equiv T volume U hU (fun z ↦ f z.2)]
  change ((Measure.map E.symm volume).restrict U).withDensity _ = _
  rw [hmap,Measure.restrict_smul]
  change (((c:ℝ≥0∞) • (volume : Measure ((Fin 4→ℝ) × (ι→ℝ))).restrict U).withDensity (fun z ↦ f z.2))=_
  rw [withDensity_smul_measure]
  have heq : (volume : Measure ((Fin 4→ℝ) × (ι→ℝ))).restrict U =
      ((volume : Measure (Fin 4→ℝ)).restrict (harmonicBox L e₀)).prod
        (volume : Measure (ι→ℝ)) := by
    change ((volume : Measure (Fin 4→ℝ)).prod (volume : Measure (ι→ℝ))).restrict
      (harmonicBox L e₀×ˢ Set.univ)=_
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [heq,← prod_withDensity_right hf]
  unfold f
  rw [diagonalModeDensity a ha,Measure.prod_smul_right,smul_smul]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
