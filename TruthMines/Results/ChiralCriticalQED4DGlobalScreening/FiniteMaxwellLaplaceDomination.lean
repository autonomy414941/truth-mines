/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellCompleteSquare
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FinitePlaquetteLaw
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.SubGaussianSecondMoment

/-!
# Sharp finite-volume Laplace and covariance domination

Completion of the square and the established external-field
maximum give the exact factor-one free Maxwell Laplace bound.
Actual exponential integrability, not a formal differentiation of
the partition function, permits the second-moment comparison.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem freeMaxwell_linear_square_smul (e₀ ξ : ℝ)
    (ℓ : NoncompactGaugeConfig L→ₗ[ℝ] ℝ) (t : ℝ) :
    freeMaxwellExpectation L e₀ ξ (fun A ↦ ((t•ℓ) A)^2) =
      t^2*freeMaxwellExpectation L e₀ ξ (fun A ↦ (ℓ A)^2) := by
  unfold freeMaxwellExpectation
  simp only [LinearMap.smul_apply,smul_eq_mul,mul_pow]
  have h (A : NoncompactGaugeConfig L) :
      (freeMaxwellBoltzmannWeight L ξ A*(t^2*ℓ A^2)) =
        t^2*(freeMaxwellBoltzmannWeight L ξ A*ℓ A^2) := by ring
  simp_rw [h,integral_const_mul]
  ring

theorem freeMaxwell_linear_square_nonneg (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (ℓ : NoncompactGaugeConfig L→ₗ[ℝ] ℝ) :
    0≤freeMaxwellExpectation L e₀ ξ (fun A ↦ (ℓ A)^2) :=
  div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    (freeMaxwellPartitionFunction_pos e₀ ξ he hξ).le

theorem freeWeight_mul_exp_integrableOn (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (ℓ : NoncompactGaugeConfig L→ₗ[ℝ] ℝ) (hℓ : ∀ c, ℓ (harmonicEmbedding L c)=0)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C) :
    IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*Real.exp (ℓ A))
      (zeroModeDomain L e₀) := by
  obtain ⟨v,hv,hpt⟩ := maxwell_complete_square e₀ ξ he hξ ℓ hℓ
  let d := Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ ξ (fun B ↦ (ℓ B)^2))
  let F (A : NoncompactGaugeConfig L) := freeMaxwellBoltzmannWeight L ξ A*W A*Real.exp (ℓ A)
  have h (A : NoncompactGaugeConfig L) :
      F (A+v)=d*(freeMaxwellBoltzmannWeight L ξ A*W (A+v)) := by
    unfold F d
    rw [mul_right_comm,hpt,add_sub_cancel_right]
    ring
  have hI := (freeWeight_mul_integrableOn e₀ ξ he hξ (fun A ↦ W (A+v))
    (hW.comp (continuous_id.add continuous_const)) C (fun A ↦ hC _)).const_mul d
  have hc : Integrable (F∘MeasurableEquiv.addRight v) (volume.restrict (zeroModeDomain L e₀)) :=
    hI.congr (Filter.Eventually.of_forall fun A ↦ by exact (h A).symm)
  exact ((zeroModeDomain_measurePreserving_meanZeroShift e₀ v hv).integrable_comp_emb
    (MeasurableEquiv.addRight v).measurableEmbedding).mp hc

omit [∀ μ, NeZero (L μ)] in
theorem normalizedBoltzmann_integrable_of_mul (μ : Measure (NoncompactGaugeConfig L))
    (w : NoncompactGaugeConfig L→ℝ) (hw : ∀ A, 0≤w A) (hm : Measurable w)
    (hi : Integrable w μ) (hZ : 0<∫ A,w A ∂μ) (F : NoncompactGaugeConfig L→ℝ)
    (hI : Integrable (fun A ↦ w A*F A) μ) :
    Integrable F (boltzmannProbabilityMeasure μ w hw hi : Measure _) := by
  let ν := boltzmannFiniteMeasure μ w hw hi
  have hn : ν≠0 := by
    intro hz
    have h := boltzmannFiniteMeasure_mass μ w hw hi
    change (ν : Measure (NoncompactGaugeConfig L)).real Set.univ = _ at h
    rw [hz] at h
    exact hZ.ne' (by simpa using h.symm)
  have hi' : Integrable F (ν : Measure (NoncompactGaugeConfig L)) := by
    change Integrable F (μ.withDensity fun A ↦ ENNReal.ofReal (w A))
    rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hw _),smul_eq_mul] using hI
  change Integrable F (ν.normalize : Measure (NoncompactGaugeConfig L))
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero ν hn]
  exact hi'.smul_measure ENNReal.coe_ne_top

omit [∀ μ, NeZero (L μ)] in
theorem normalizedBoltzmann_mul_integrable_of_integrable
    (μ : Measure (NoncompactGaugeConfig L)) (w : NoncompactGaugeConfig L→ℝ)
    (hw : ∀ A, 0≤w A) (hm : Measurable w) (hi : Integrable w μ)
    (hZ : 0<∫ A,w A ∂μ) (F : NoncompactGaugeConfig L→ℝ)
    (hI : Integrable F (boltzmannProbabilityMeasure μ w hw hi : Measure _)) :
    Integrable (fun A ↦ w A*F A) μ := by
  let ν := boltzmannFiniteMeasure μ w hw hi
  have hn : ν≠0 := by
    intro hz
    have h := boltzmannFiniteMeasure_mass μ w hw hi
    change (ν : Measure (NoncompactGaugeConfig L)).real Set.univ = _ at h
    rw [hz] at h
    exact hZ.ne' (by simpa using h.symm)
  change Integrable F (ν.normalize : Measure (NoncompactGaugeConfig L)) at hI
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero ν hn] at hI
  have hi' : Integrable F (ν : Measure (NoncompactGaugeConfig L)) :=
    (integrable_smul_measure
      (show ((ν.mass⁻¹ : ℝ≥0):ℝ≥0∞)≠0 by exact_mod_cast inv_ne_zero (ν.mass_nonzero_iff.mpr hn))
      ENNReal.coe_ne_top).mp hI
  change Integrable F (μ.withDensity fun A ↦ ENNReal.ofReal (w A)) at hi'
  rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hi'
  simpa only [ENNReal.toReal_ofReal (hw _),smul_eq_mul] using hi'

theorem finiteFermionLaplaceAndCovariance (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (hW0 : ∀ A, 0≤W A)
    (hZ : 0<shiftedFermionIntegral e₀ ξ W 0)
    (hdom : ∀ h, shiftedFermionIntegral e₀ ξ W h≤shiftedFermionIntegral e₀ ξ W 0)
    (ℓ : NoncompactGaugeConfig L→ₗ[ℝ] ℝ) (hℓ : ∀ c, ℓ (harmonicEmbedding L c)=0) :
    ((∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ A*W A*Real.exp (ℓ A))/
      shiftedFermionIntegral e₀ ξ W 0 ≤
        Real.exp ((1/2:ℝ)*freeMaxwellExpectation L e₀ ξ (fun A ↦ (ℓ A)^2))) ∧
    ((∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ A*W A*(ℓ A)^2)/
      shiftedFermionIntegral e₀ ξ W 0 ≤
        freeMaxwellExpectation L e₀ ξ (fun A ↦ (ℓ A)^2)) ∧
    IntegrableOn (fun A ↦ freeMaxwellBoltzmannWeight L ξ A*W A*(ℓ A)^2)
      (zeroModeDomain L e₀) := by
  let w (A : NoncompactGaugeConfig L) := freeMaxwellBoltzmannWeight L ξ A*W A
  let ν := volume.restrict (zeroModeDomain L e₀)
  have hw A : 0≤w A := mul_nonneg (Real.exp_nonneg _) (hW0 A)
  have hm : Measurable w := ((continuous_freeMaxwellBoltzmannWeight ξ).mul hW).measurable
  have hi : Integrable w ν := freeWeight_mul_integrableOn e₀ ξ he hξ W hW C hC
  have hZ' : 0<∫ A,w A ∂ν := by simpa [shiftedFermionIntegral,w,ν] using hZ
  let μ := boltzmannProbabilityMeasure ν w hw hi
  let V := freeMaxwellExpectation L e₀ ξ (fun A ↦ (ℓ A)^2)
  have hV : 0≤V := freeMaxwell_linear_square_nonneg e₀ ξ he hξ ℓ
  have hint (t : ℝ) : Integrable (fun A ↦ Real.exp (t*ℓ A)) (μ : Measure _) := by
    have hℓt (c : Fin 4→ℝ) : (t•ℓ) (harmonicEmbedding L c)=0 := by simp [hℓ]
    have hI := freeWeight_mul_exp_integrableOn e₀ ξ he hξ (t•ℓ) hℓt W hW C hC
    exact normalizedBoltzmann_integrable_of_mul ν w hw hm hi hZ' _
      (by simpa [w,ν,IntegrableOn,LinearMap.smul_apply,smul_eq_mul] using hI)
  have hmgf (t : ℝ) : (∫ A, Real.exp (t*ℓ A) ∂(μ : Measure _))≤Real.exp (V*t^2/2) := by
    have hℓt (c : Fin 4→ℝ) : (t•ℓ) (harmonicEmbedding L c)=0 := by simp [hℓ]
    obtain ⟨v,_,hI⟩ := maxwell_shiftedIntegral_complete_square e₀ ξ he hξ (t•ℓ) hℓt
    have h := hI W
    simp only [LinearMap.smul_apply,smul_eq_mul] at h
    have hh := freeMaxwell_linear_square_smul e₀ ξ ℓ t
    simp only [LinearMap.smul_apply,smul_eq_mul] at hh
    rw [integral_boltzmannProbabilityMeasure ν w hw hm hi hZ' _]
    change (∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ A*W A*
      Real.exp (t*ℓ A))/(∫ A,w A ∂ν)≤_
    rw [h,hh,show (1/2:ℝ)*(t^2*V)=V*t^2/2 by ring]
    have hden : ∫ A,w A ∂ν=shiftedFermionIntegral e₀ ξ W 0 := by simp [w,ν,shiftedFermionIntegral]
    rw [hden,div_le_iff₀ hZ, mul_comm (Real.exp _) _]
    simpa only [mul_comm (Real.exp _) (shiftedFermionIntegral e₀ ξ W 0)] using
      mul_le_mul_of_nonneg_right (hdom v) (Real.exp_nonneg (V*t^2/2))
  have hcov := subGaussian_secondMoment (μ : Measure _) ℓ
    ℓ.continuous_of_finiteDimensional.aestronglyMeasurable V hV hint hmgf
  have heI (O : NoncompactGaugeConfig L→ℝ) :
      (∫ A,O A ∂(μ : Measure _)) =
      (∫ A in zeroModeDomain L e₀,freeMaxwellBoltzmannWeight L ξ A*W A*O A)/
        shiftedFermionIntegral e₀ ξ W 0 := by
    rw [integral_boltzmannProbabilityMeasure ν w hw hm hi hZ' _]
    simp [w,ν,shiftedFermionIntegral]
  have hmg := hmgf 1
  simp only [one_mul,one_pow,mul_one] at hmg
  rw [heI] at hmg
  rw [heI] at hcov
  exact ⟨by simpa [V,div_eq_mul_inv,mul_comm] using hmg,hcov.2,
    normalizedBoltzmann_mul_integrable_of_integrable ν w hw hm hi hZ' _ hcov.1⟩

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
