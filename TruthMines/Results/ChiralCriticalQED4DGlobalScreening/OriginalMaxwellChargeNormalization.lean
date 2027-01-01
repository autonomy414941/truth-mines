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

def physicalHarmonicPeriods (L : Fin 4→ℕ) (e₀ : ℝ) (i : Fin 4) : ℝ :=
  2*Real.pi/(e₀*(L i:ℝ))

theorem physicalHarmonicPeriods_pos (e₀ : ℝ) (he : 0<e₀) (i : Fin 4) :
    0<physicalHarmonicPeriods L e₀ i :=
  div_pos (mul_pos two_pos Real.pi_pos) (mul_pos he (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))))

theorem maxwellDiagonalChart_average {ι : Type*} [Fintype ι] (e₀ ξ : ℝ) (he : 0<e₀)
    (E : ((Fin 4→ℝ) × (ι→ℝ)) ≃ₗ[ℝ] NoncompactGaugeConfig L)
    (a : ι→ℝ) (ha : ∀ i, 0<a i)
    (hD : ∀ z, E z∈zeroModeDomain L e₀ ↔ z.1∈harmonicBox L e₀)
    (hQ : ∀ z, maxwellAction (E z)+gaugeFixingAction ξ (E z)=∑ i,a i*(z.2 i)^2)
    (F : NoncompactGaugeConfig L→ℝ) :
    (∫ A,F A ∂originalMaxwellMeasure e₀ ξ)/freeMaxwellPartitionFunction L e₀ ξ =
      ∫ z,F (E z)
        ∂(Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L e₀ i))).prod
          (Measure.pi fun i ↦ normalModeMeasure (a i)) := by
  obtain ⟨k,hk,hkf,hmap⟩ := maxwellDiagonalChart_measure e₀ ξ E a ha hD hQ
  let T := E.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let μ := originalMaxwellMeasure (L := L) e₀ ξ
  let ν := Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L e₀ i))
  let ρ := Measure.pi fun i ↦ normalModeMeasure (a i)
  have (i : Fin 4) : IsProbabilityMeasure (normalizedInterval (physicalHarmonicPeriods L e₀ i)) :=
    normalizedInterval_probability _ (physicalHarmonicPeriods_pos e₀ he i)
  have (i : ι) : IsProbabilityMeasure (normalModeMeasure (a i)) :=
    positiveMode_isProbability _ (ha i)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have : IsProbabilityMeasure (ν.prod ρ) := inferInstance
  let v := volume (harmonicBox L e₀)
  have hV := harmonicBox_volume_pos_finite (L := L) e₀ he
  have hnorm : (volume : Measure (Fin 4→ℝ)).restrict (harmonicBox L e₀)=v•ν :=
    normalizedBox_mass _ (physicalHarmonicPeriods_pos e₀ he)
  have hmap' : Measure.map T μ=(k*v)•(ν.prod ρ) := by
    change Measure.map E.symm μ=_
    rw [hmap,hnorm,Measure.prod_smul_left,smul_smul]
  have hmass : freeMaxwellPartitionFunction L e₀ ξ=(k*v).toReal := by
    have h := congrArg (fun μ : Measure (((Fin 4→ℝ) × (ι→ℝ))) ↦ μ Set.univ) hmap'
    rw [Measure.map_apply T.measurable MeasurableSet.univ,Set.preimage_univ,
      Measure.smul_apply,measure_univ (μ := ν.prod ρ),smul_eq_mul,mul_one] at h
    rw [← originalMaxwellMeasure_real_mass (L := L) e₀ ξ,Measure.real]
    exact congrArg ENNReal.toReal h
  have hpos : 0<(k*v).toReal := ENNReal.toReal_pos
    (mul_ne_zero hk.ne' hV.1.ne') (ENNReal.mul_lt_top hkf hV.2).ne
  let G (z : ((Fin 4→ℝ) × (ι→ℝ))) := F (E z)
  have hG (A : NoncompactGaugeConfig L) : G (T A)=F A := by
    change F (E (E.symm A))=F A
    rw [LinearEquiv.apply_symm_apply]
  have hI : (∫ A, F A ∂μ) = ∫ z, G z ∂Measure.map T μ := by
    rw [integral_map_equiv T G]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun A ↦ (hG A).symm))
  change (∫ A, F A ∂μ) / freeMaxwellPartitionFunction L e₀ ξ = ∫ z, G z ∂ν.prod ρ
  rw [hI,hmap',integral_smul_measure,hmass,smul_eq_mul]
  exact mul_div_cancel_left₀ _ hpos.ne'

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
  apply maxwellDiagonalChart_average e₀ ξ he (maxwellModeChart b) a ha
  · intro z
    simpa using (Set.ext_iff.mp (maxwellModeChart_preimage e₀ b) z)
  · exact maxwellModeChart_action ξ a b hQ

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
  have hce : Continuous (fun _ : MaxwellChartSpace L ↦ e₀) := continuous_const
  have hch : Continuous (fun _ : MaxwellChartSpace L ↦ h) := continuous_const
  have hF : Continuous F :=
    hW.comp (((maxwellModeChart b).continuous_of_finiteDimensional.comp
      (hce.smul continuous_id)).add hch)
  have hG : Continuous G :=
    hW.comp (((maxwellModeChart b).continuous_of_finiteDimensional.comp
      (continuous_fst.prodMk (hce.smul continuous_snd))).add hch)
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
  simp only [← map_smul]
  change (∫ z,F z ∂ν.prod ρ) = ∫ z,G z ∂ν₁.prod ρ
  rw [integral_prod_symm F hIF,integral_prod_symm G hIG]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ by
    let H (x : Fin 4→ℝ) := G (x,y)
    have hH : Continuous H := hG.comp (continuous_id.prodMk continuous_const)
    have heq (x : Fin 4→ℝ) : F (x,y)=H (e₀•x) := rfl
    simp_rw [heq]
    rw [← integral_map (show Measurable (fun x : Fin 4→ℝ ↦ e₀•x) from
      ((show Continuous (fun _ : Fin 4→ℝ ↦ e₀) from continuous_const).smul continuous_id).measurable).aemeasurable hH.aestronglyMeasurable,hscale]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
