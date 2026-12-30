/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CompactHaarPartitionLower
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PhysicalHarmonicBoxNormalization

/-!
# Normalized charge dependence in the actual harmonic and Gaussian coordinates

One fixed diagonalization of the Maxwell quadratic form is used
for all positive charges. The zero-mode interval normalization and
the rescaling of the variable in the fermion determinant are exact.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem originalMaxwellMeasure_harmonicChart_of_modes (e₀ ξ : ℝ)
    (a : MeanZeroModeIndex L→ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) +
        gaugeFixingAction ξ (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) =
          ∑ i, a i*y i^2) :
    ∃ k : ℝ≥0∞, 0<k ∧ k<∞ ∧
      Measure.map (maxwellModeChart b).symm (originalMaxwellMeasure (L := L) e₀ ξ) =
        k • ((volume : Measure (Fin 4→ℝ)).restrict (harmonicBox L e₀)).prod
          (Measure.pi fun i ↦ normalModeMeasure (a i)) := by
  obtain ⟨c,hc,hmap⟩ := maxwellModeChart_volume b
  refine ⟨(c:ℝ≥0∞)*ENNReal.ofReal (∏ i, normalModeMass (a i)),?_ ,?_,?_⟩
  · exact mul_pos (ENNReal.coe_pos.mpr hc) (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ normalModeMass_pos _))
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  let T := (maxwellModeChart b).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let E : Set (MaxwellChartSpace L) := harmonicBox L e₀ ×ˢ Set.univ
  let f (y : MeanZeroModeIndex L→ℝ) := ENNReal.ofReal (Real.exp (-∑ i, a i*y i^2))
  have hE : MeasurableSet E := (harmonicBox_measurable L e₀).prod MeasurableSet.univ
  have hD : zeroModeDomain L e₀=T ⁻¹' E := by
    ext A
    obtain ⟨z,rfl⟩ := T.symm.surjective A
    rw [Set.mem_preimage,MeasurableEquiv.apply_symm_apply]
    change maxwellModeChart b z∈zeroModeDomain L e₀ ↔ z∈E
    exact Set.ext_iff.mp (maxwellModeChart_preimage e₀ b) z
  have hf : Measurable f := by
    unfold f
    fun_prop
  have hW (A : NoncompactGaugeConfig L) : ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A)=f (T A).2 := by
    have h := maxwellModeChart_action ξ a b hQ ((maxwellModeChart b).symm A)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [freeMaxwellBoltzmannWeight,h]
    rfl
  unfold originalMaxwellMeasure
  simp_rw [hW]
  rw [hD]
  change Measure.map T ((volume.restrict (T ⁻¹' E)).withDensity _) = _
  rw [map_restrict_withDensity_equiv T volume E hE (fun z ↦ f z.2)]
  change ((Measure.map (maxwellModeChart b).symm volume).restrict E).withDensity _ = _
  rw [hmap,Measure.restrict_smul,Measure.withDensity_smul_measure]
  have heq : (volume : Measure (MaxwellChartSpace L)).restrict E =
      ((volume : Measure (Fin 4→ℝ)).restrict (harmonicBox L e₀)).prod
        (volume : Measure (MeanZeroModeIndex L→ℝ)) := by
    change ((volume : Measure (Fin 4→ℝ)).prod
      (volume : Measure (MeanZeroModeIndex L→ℝ))).restrict (harmonicBox L e₀×ˢ Set.univ)=_
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [heq,← Measure.prod_withDensity_right hf]
  unfold f
  rw [diagonalModeDensity a ha,Measure.prod_smul_right,smul_smul]

def physicalHarmonicPeriods (L : Fin 4→ℕ) (e₀ : ℝ) (i : Fin 4) : ℝ :=
  2*Real.pi/(e₀*(L i:ℝ))

theorem physicalHarmonicPeriods_pos (e₀ : ℝ) (he : 0<e₀) (i : Fin 4) :
    0<physicalHarmonicPeriods L e₀ i :=
  div_pos (mul_pos two_pos Real.pi_pos) (mul_pos he (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))))

theorem originalMaxwell_average_of_modes (e₀ ξ : ℝ) (he : 0<e₀)
    (a : MeanZeroModeIndex L→ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) +
        gaugeFixingAction ξ (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) =
          ∑ i, a i*y i^2)
    (F : NoncompactGaugeConfig L→ℝ) :
    (∫ A,F A ∂originalMaxwellMeasure e₀ ξ)/freeMaxwellPartitionFunction L e₀ ξ =
      ∫ z,F (maxwellModeChart b z)
        ∂(Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L e₀ i))).prod
          (Measure.pi fun i ↦ normalModeMeasure (a i)) := by
  obtain ⟨k,hk,hkf,hmap⟩ := originalMaxwellMeasure_harmonicChart_of_modes e₀ ξ a ha b hQ
  let T := (maxwellModeChart b).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let μ := originalMaxwellMeasure (L := L) e₀ ξ
  let ν := Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L e₀ i))
  let ρ := Measure.pi fun i ↦ normalModeMeasure (a i)
  have (i : Fin 4) : IsProbabilityMeasure (normalizedInterval (physicalHarmonicPeriods L e₀ i)) :=
    normalizedInterval_probability _ (physicalHarmonicPeriods_pos e₀ he i)
  have (i : MeanZeroModeIndex L) : IsProbabilityMeasure (normalModeMeasure (a i)) :=
    positiveMode_isProbability _ (ha i)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have : IsProbabilityMeasure (ν.prod ρ) := inferInstance
  let v := volume (harmonicBox L e₀)
  have hV := harmonicBox_volume_pos_finite (L := L) e₀ he
  have hnorm : (volume : Measure (Fin 4→ℝ)).restrict (harmonicBox L e₀)=v•ν :=
    normalizedBox_mass _ (physicalHarmonicPeriods_pos e₀ he)
  have hmap' : Measure.map T μ=(k*v)•(ν.prod ρ) := by
    change Measure.map (maxwellModeChart b).symm μ=_
    rw [hmap,hnorm,Measure.prod_smul_left,smul_smul]
  have hmass : freeMaxwellPartitionFunction L e₀ ξ=(k*v).toReal := by
    have h := congrArg (fun μ : Measure (MaxwellChartSpace L) ↦ μ Set.univ) hmap'
    rw [Measure.map_apply T.measurable MeasurableSet.univ,Set.preimage_univ,
      Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] at h
    rw [← originalMaxwellMeasure_real_mass (L := L) e₀ ξ,Measure.real]
    exact congrArg ENNReal.toReal h
  have hpos : 0<(k*v).toReal := ENNReal.toReal_pos
    (mul_ne_zero hk.ne' hV.1.ne') (ENNReal.mul_lt_top hkf hV.2).ne
  let G (z : MaxwellChartSpace L) := F (maxwellModeChart b z)
  have hG (A : NoncompactGaugeConfig L) : G (T A)=F A := by
    change F (maxwellModeChart b ((maxwellModeChart b).symm A))=F A
    rw [LinearEquiv.apply_symm_apply]
  simp_rw [← hG]
  rw [← integral_map_equiv T G,hmap',integral_smul_measure,hmass,smul_eq_mul]
  exact mul_div_cancel_left₀ _ hpos.ne'

theorem normalizedMaxwellCharge_integral (e₀ ξ : ℝ) (he : 0<e₀)
    (a : MeanZeroModeIndex L→ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) +
        gaugeFixingAction ξ (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) =
          ∑ i, a i*y i^2)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (h : NoncompactGaugeConfig L) :
    shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) (e₀⁻¹•h)/
      freeMaxwellPartitionFunction L e₀ ξ =
      ∫ z,W (maxwellModeChart b (z.1,e₀•z.2)+h)
        ∂(Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L 1 i))).prod
          (Measure.pi fun i ↦ normalModeMeasure (a i)) := by
  let ν := Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L e₀ i))
  let ν₁ := Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L 1 i))
  let ρ := Measure.pi fun i ↦ normalModeMeasure (a i)
  have (i : Fin 4) : IsProbabilityMeasure (normalizedInterval (physicalHarmonicPeriods L e₀ i)) :=
    normalizedInterval_probability _ (physicalHarmonicPeriods_pos e₀ he i)
  have (i : Fin 4) : IsProbabilityMeasure (normalizedInterval (physicalHarmonicPeriods L 1 i)) :=
    normalizedInterval_probability _ (physicalHarmonicPeriods_pos 1 zero_lt_one i)
  have (i : MeanZeroModeIndex L) : IsProbabilityMeasure (normalModeMeasure (a i)) :=
    positiveMode_isProbability _ (ha i)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have : IsProbabilityMeasure ν₁ := by unfold ν₁; infer_instance
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  let F (z : MaxwellChartSpace L) := W (maxwellModeChart b (e₀•z)+h)
  let G (z : MaxwellChartSpace L) := W (maxwellModeChart b (z.1,e₀•z.2)+h)
  have hF : Continuous F :=
    hW.comp (((maxwellModeChart b).continuous_of_finiteDimensional.comp
      (continuous_const.smul continuous_id)).add continuous_const)
  have hG : Continuous G :=
    hW.comp (((maxwellModeChart b).continuous_of_finiteDimensional.comp
      (continuous_fst.prodMk (continuous_const.smul continuous_snd))).add continuous_const)
  have hIF : Integrable F (ν.prod ρ) := Integrable.of_bound hF.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ by simpa [F,Real.norm_eq_abs] using hC _)
  have hIG : Integrable G (ν₁.prod ρ) := Integrable.of_bound hG.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ by simpa [G,Real.norm_eq_abs] using hC _)
  have hscale : Measure.map (fun x : Fin 4→ℝ ↦ e₀•x) ν=ν₁ := by
    have h := normalizedBox_dilate (physicalHarmonicPeriods L e₀) (physicalHarmonicPeriods_pos e₀ he) e₀ he
    have heq (i : Fin 4) : e₀*physicalHarmonicPeriods L e₀ i=physicalHarmonicPeriods L 1 i := by
      unfold physicalHarmonicPeriods
      field_simp [he.ne',show (L i:ℝ)≠0 by exact_mod_cast NeZero.ne (L i)]
    simp_rw [heq] at h
    exact h
  have hZ := originalMaxwell_average_of_modes e₀ ξ he a ha b hQ
    (fun A ↦ W (e₀•A+h))
  simp only [originalMaxwell_integral_real] at hZ
  have hLshift (A : NoncompactGaugeConfig L) : W (e₀•(A+e₀⁻¹•h))=W (e₀•A+h) := by
    rw [smul_add,smul_smul,mul_inv_cancel₀ he.ne',one_smul]
  unfold shiftedFermionIntegral
  simp_rw [hLshift]
  rw [hZ]
  change (∫ z,F z ∂ν.prod ρ) = ∫ z,G z ∂ν₁.prod ρ
  rw [integral_prod_symm F hIF,integral_prod_symm G hIG]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ by
    let H (x : Fin 4→ℝ) := G (x,y)
    have hH : Continuous H := hG.comp (continuous_id.prodMk continuous_const)
    have heq (x : Fin 4→ℝ) : F (x,y)=H (e₀•x) := rfl
    simp_rw [heq]
    rw [← integral_map (show Measurable (fun x : Fin 4→ℝ ↦ e₀•x) from
      (continuous_const.smul continuous_id).measurable).aemeasurable hH.aestronglyMeasurable,hscale]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
