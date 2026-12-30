/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellEnergyJensen
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NonnegativeGaugeParameterIndependence
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.AntitoneEnergyTilt

/-!
# The exact charge dilation on the physical harmonic domain

Changing the positive gauge parameter keeps the longitudinal
Gaussian term fixed under the dilation. The remaining change of
measure is precisely a decreasing exponential in the Maxwell energy.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem maxwellAction_dilate (r : ℝ) (A : NoncompactGaugeConfig L) :
    maxwellAction (r•A)=r^2*maxwellAction A := by
  unfold maxwellAction
  simp_rw [fieldStrength_smul,mul_pow,← Finset.mul_sum]
  ring

theorem gaugeFixingAction_dilate (ξ r : ℝ) (A : NoncompactGaugeConfig L) :
    gaugeFixingAction ξ (r•A)=gaugeFixingAction (ξ*r^2) A := by
  have hd (x : Site4D L) : gaugeDivergence (r•A) x=r*gaugeDivergence A x :=
    congrFun (map_smul (gaugeDivergenceLinear L) r A) x
  unfold gaugeFixingAction
  simp_rw [hd,mul_pow,← Finset.mul_sum]
  ring

theorem zeroModeDomain_dilate (e₁ e₂ : ℝ) (he₁ : 0<e₁) (he₂ : 0<e₂)
    (A : NoncompactGaugeConfig L) :
    (e₂/e₁)•A∈zeroModeDomain L e₁ ↔ A∈zeroModeDomain L e₂ := by
  rw [zeroModeDomain_iff_harmonicMean,zeroModeDomain_iff_harmonicMean,map_smul]
  apply forall_congr'
  intro i
  change ((e₂/e₁)*harmonicMean L A i∈Set.Ico 0 (2*Real.pi/(e₁*(L i:ℝ)))) ↔ _
  have hr : 0<e₂/e₁ := div_pos he₂ he₁
  have hi : 2*Real.pi/(e₁*(L i:ℝ))=(e₂/e₁)*(2*Real.pi/(e₂*(L i:ℝ))) := by
    field_simp [he₁.ne',he₂.ne',show (L i:ℝ)≠0 by exact_mod_cast NeZero.ne (L i)]
  rw [hi]
  simp only [Set.mem_Ico,mul_nonneg_iff_of_pos_left hr]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    by_contra! hn
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left hn hr.le) h.2
  · intro h
    exact ⟨h.1,mul_lt_mul_of_pos_left h.2 hr⟩

theorem integral_zeroModeDomain_dilate (e₁ e₂ : ℝ) (he₁ : 0<e₁) (he₂ : 0<e₂) :
    ∃ c : ℝ, 0<c ∧ ∀ F : NoncompactGaugeConfig L→ℝ,
      (∫ A in zeroModeDomain L e₁,F A) =
        c*∫ A in zeroModeDomain L e₂,F ((e₂/e₁)•A) := by
  let E := LinearEquiv.smulOfNeZero ℝ (NoncompactGaugeConfig L) (e₂/e₁) (div_pos he₂ he₁).ne'
  let T := E.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hT (A : NoncompactGaugeConfig L) : T A=(e₂/e₁)•A := rfl
  let μ := Measure.map E.symm (volume : Measure (NoncompactGaugeConfig L))
  have : Measure.IsAddHaarMeasure μ := Measure.MapLinearEquiv.isAddHaarMeasure _ E.symm
  let k := Measure.addHaarScalarFactor μ volume
  have hk : 0<k := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  have hmap : Measure.map T.symm (volume : Measure (NoncompactGaugeConfig L))=k•volume :=
    Measure.isAddLeftInvariant_eq_smul μ volume
  have hpre : zeroModeDomain L e₁=T.symm ⁻¹' zeroModeDomain L e₂ := by
    ext A
    obtain ⟨x,rfl⟩ := T.surjective A
    rw [Set.mem_preimage,MeasurableEquiv.symm_apply_apply,hT]
    exact zeroModeDomain_dilate e₁ e₂ he₁ he₂ x
  have hm : Measure.map T.symm ((volume : Measure (NoncompactGaugeConfig L)).restrict (zeroModeDomain L e₁))=
      k•volume.restrict (zeroModeDomain L e₂) := by
    rw [hpre]
    have h := map_restrict_withDensity_equiv T.symm volume (zeroModeDomain L e₂)
      (zeroModeDomain_measurable e₂) (fun _ ↦ (1:ℝ≥0∞))
    simpa [Function.comp_def,hmap,Measure.restrict_smul] using h
  refine ⟨(k:ℝ),NNReal.coe_pos.mpr hk,?_⟩
  intro F
  let G (A : NoncompactGaugeConfig L) := F (T A)
  have h := integral_map_equiv T.symm G (μ := volume.restrict (zeroModeDomain L e₁))
  simp only [G,MeasurableEquiv.apply_symm_apply] at h
  rw [hm] at h
  change (∫ A,F (T A) ∂((k:ℝ≥0∞)•volume.restrict (zeroModeDomain L e₂))) = _ at h
  rw [integral_smul_measure] at h
  simpa [hT,ENNReal.coe_toReal,smul_eq_mul] using h.symm

theorem freeMaxwellBoltzmannWeight_dilate (ξ r : ℝ) (hr : 0<r) (A : NoncompactGaugeConfig L) :
    freeMaxwellBoltzmannWeight L (ξ/r^2) (r•A)=
      freeMaxwellBoltzmannWeight L ξ A*Real.exp (-(r^2-1)*maxwellAction A) := by
  rw [freeMaxwellBoltzmannWeight,maxwellAction_dilate,gaugeFixingAction_dilate,
    div_mul_cancel₀ _ (pow_ne_zero _ hr.ne'),freeMaxwellBoltzmannWeight,← Real.exp_add]
  congr 1
  ring

/-- Both the numerator and denominator use the same physical dilation
constant. No normalization of a divergent unconstrained harmonic integral occurs. -/
theorem fermionWeightedEnergy_dilate (e₁ e₂ ξ : ℝ) (he₁ : 0<e₁) (he₂ : 0<e₂)
    (W : NoncompactGaugeConfig L→ℝ) :
    fermionWeightedExpectation e₁ (ξ/(e₂/e₁)^2) (fun A ↦ W (e₁•A)) maxwellAction =
      (e₂/e₁)^2 * ((∫ A in zeroModeDomain L e₂,freeMaxwellBoltzmannWeight L ξ A*W (e₂•A)*
          (maxwellAction A*Real.exp (-((e₂/e₁)^2-1)*maxwellAction A)))/
        (∫ A in zeroModeDomain L e₂,freeMaxwellBoltzmannWeight L ξ A*W (e₂•A)*
          Real.exp (-((e₂/e₁)^2-1)*maxwellAction A))) := by
  obtain ⟨c,hc,hint⟩ := integral_zeroModeDomain_dilate (L := L) e₁ e₂ he₁ he₂
  let r := e₂/e₁
  have hr : 0<r := div_pos he₂ he₁
  have her : e₁*r=e₂ := by unfold r; field_simp
  unfold fermionWeightedExpectation shiftedFermionIntegral
  simp only [add_zero]
  rw [hint,hint]
  have hW (A : NoncompactGaugeConfig L) : W (e₁•(r•A))=W (e₂•A) := by
    rw [smul_smul,her]
  have hnum (A : NoncompactGaugeConfig L) :
      freeMaxwellBoltzmannWeight L (ξ/r^2) (r•A)*W (e₁•(r•A))*maxwellAction (r•A)=
        r^2*(freeMaxwellBoltzmannWeight L ξ A*W (e₂•A)*
          (maxwellAction A*Real.exp (-(r^2-1)*maxwellAction A))) := by
    rw [freeMaxwellBoltzmannWeight_dilate ξ r hr,hW,maxwellAction_dilate]
    ring
  have hden (A : NoncompactGaugeConfig L) :
      freeMaxwellBoltzmannWeight L (ξ/r^2) (r•A)*W (e₁•(r•A))=
        freeMaxwellBoltzmannWeight L ξ A*W (e₂•A)*Real.exp (-(r^2-1)*maxwellAction A) := by
    rw [freeMaxwellBoltzmannWeight_dilate ξ r hr,hW]
    ring
  change (c*∫ A in zeroModeDomain L e₂,freeMaxwellBoltzmannWeight L (ξ/r^2) (r•A)*
    W (e₁•(r•A))*maxwellAction (r•A))/(c*∫ A in zeroModeDomain L e₂,
      freeMaxwellBoltzmannWeight L (ξ/r^2) (r•A)*W (e₁•(r•A)))=_
  simp_rw [hnum,hden]
  rw [integral_const_mul,mul_div_mul_left _ _ hc.ne',mul_div_assoc]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
