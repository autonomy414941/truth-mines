/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.OriginalMaxwellChargeNormalization
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaussianProductConvolution

/-!
# Gaussian-convolution monotonicity of the normalized partition

The mean-zero Gaussian covariance grows under the positive charge
scaling. The additional independent Gaussian field is an admissible
external shift for the smaller-charge partition, so the exact
external-field maximum proves the monotonicity.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def chargeModeVariance (a : MeanZeroModeIndex L→ℝ) (ha : ∀ i, 0<a i) (e₀ : ℝ)
    (i : MeanZeroModeIndex L) : ℝ≥0 :=
  (NNReal.mk (e₀^2) (sq_nonneg e₀))*positiveModeVariance (a i) (ha i)

def gaussianShiftedAverage (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (v : MeanZeroModeIndex L→ℝ≥0) (W : NoncompactGaugeConfig L→ℝ) (h : NoncompactGaugeConfig L) : ℝ :=
  ∫ z,W (maxwellModeChart b z+h)
    ∂(Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L 1 i))).prod
      (centeredGaussianProduct v)

theorem normalizedMaxwellCharge_integral_scaled (e₀ ξ : ℝ) (he : 0<e₀)
    (a : MeanZeroModeIndex L→ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) +
        gaugeFixingAction ξ (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) =
          ∑ i, a i*y i^2)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (h : NoncompactGaugeConfig L) :
    shiftedFermionIntegral e₀ ξ (fun A ↦ W (e₀•A)) (e₀⁻¹•h)/
      freeMaxwellPartitionFunction L e₀ ξ =
      gaussianShiftedAverage b (chargeModeVariance a ha e₀) W h := by
  let ν := Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L 1 i))
  let ρ := Measure.pi fun i ↦ normalModeMeasure (a i)
  let σ := centeredGaussianProduct (chargeModeVariance a ha e₀)
  let F (z : MaxwellChartSpace L) := W (maxwellModeChart b z+h)
  have hF : Continuous F := hW.comp ((maxwellModeChart b).continuous_of_finiteDimensional.add continuous_const)
  have (i : MeanZeroModeIndex L) : IsProbabilityMeasure (normalModeMeasure (a i)) := positiveMode_isProbability _ (ha i)
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have hρ : ρ=centeredGaussianProduct (fun i ↦ positiveModeVariance (a i) (ha i)) := by
    unfold ρ centeredGaussianProduct
    congr 1
    funext i
    exact dite_eq_left (ha i)
  have hm : Measure.map (fun y : MeanZeroModeIndex L→ℝ ↦ e₀•y) ρ=σ := by
    rw [hρ,centeredGaussianProduct_dilate]
    rfl
  have hp : Measure.map (Prod.map id (fun y : MeanZeroModeIndex L→ℝ ↦ e₀•y)) (ν.prod ρ)=
      ν.prod σ := by
    rw [← Measure.map_prod_map ν ρ measurable_id
      (show Measurable (fun y : MeanZeroModeIndex L→ℝ ↦ e₀•y) from ((show Continuous (fun _ : MeanZeroModeIndex L→ℝ ↦ e₀) from continuous_const).smul continuous_id).measurable),
      Measure.map_id,hm]
  rw [normalizedMaxwellCharge_integral e₀ ξ he a ha b hQ W hW C hC h]
  change (∫ z,F (Prod.map id (fun y ↦ e₀•y) z) ∂ν.prod ρ)=∫ z,F z ∂ν.prod σ
  rw [← hp,integral_map (measurable_id.prodMap
    (show Measurable (fun y : MeanZeroModeIndex L→ℝ ↦ e₀•y) from
      ((show Continuous (fun _ : MeanZeroModeIndex L→ℝ ↦ e₀) from continuous_const).smul continuous_id).measurable)).aemeasurable hF.aestronglyMeasurable]

theorem gaussianShiftedAverage_add (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (v w : MeanZeroModeIndex L→ℝ≥0) (W : NoncompactGaugeConfig L→ℝ)
    (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C) (h : NoncompactGaugeConfig L) :
    gaussianShiftedAverage b (v+w) W h =
      ∫ δ, gaussianShiftedAverage b v W (h+maxwellModeChart b (0,δ)) ∂centeredGaussianProduct w := by
  let ν := Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L 1 i))
  let μ := centeredGaussianProduct v
  let ρ := centeredGaussianProduct w
  let σ := centeredGaussianProduct (v+w)
  have (i : Fin 4) : IsProbabilityMeasure (normalizedInterval (physicalHarmonicPeriods L 1 i)) :=
    normalizedInterval_probability _ (physicalHarmonicPeriods_pos 1 zero_lt_one i)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have : IsProbabilityMeasure μ := inferInstance
  have : IsProbabilityMeasure ρ := inferInstance
  let F (z : MaxwellChartSpace L) := W (maxwellModeChart b z+h)
  let P (z : (Fin 4→ℝ) × ((MeanZeroModeIndex L→ℝ)×(MeanZeroModeIndex L→ℝ))) :=
    F (z.1,z.2.1+z.2.2)
  have hF : Continuous F := hW.comp ((maxwellModeChart b).continuous_of_finiteDimensional.add continuous_const)
  have hP : Continuous P := hF.comp
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)))
  have hI : Integrable P (ν.prod (μ.prod ρ)) :=
    Integrable.of_bound hP.aestronglyMeasurable C (Filter.Eventually.of_forall fun z ↦ by
      simpa [P,F,Real.norm_eq_abs] using hC _)
  have hm : Measure.map (Prod.map id (fun z : (MeanZeroModeIndex L→ℝ)×(MeanZeroModeIndex L→ℝ) ↦ z.1+z.2))
      (ν.prod (μ.prod ρ))=ν.prod σ := by
    rw [← Measure.map_prod_map ν (μ.prod ρ) measurable_id
      (show Measurable (fun z : (MeanZeroModeIndex L→ℝ)×(MeanZeroModeIndex L→ℝ) ↦ z.1+z.2)
        from measurable_fst.add measurable_snd),Measure.map_id,centeredGaussianProduct_add]
  change (∫ z,F z ∂ν.prod σ)=_
  rw [← hm,integral_map (show Measurable (Prod.map id (fun z : (MeanZeroModeIndex L→ℝ)×(MeanZeroModeIndex L→ℝ) ↦ z.1+z.2) :
      (Fin 4→ℝ) × _ → MaxwellChartSpace L) from measurable_id.prodMap
        (show Measurable (fun z : (MeanZeroModeIndex L→ℝ)×(MeanZeroModeIndex L→ℝ) ↦ z.1+z.2) from measurable_fst.add measurable_snd)).aemeasurable
    hF.aestronglyMeasurable]
  change (∫ z,P z ∂ν.prod (μ.prod ρ))=_
  rw [integral_prod_symm P hI]
  rw [integral_prod_symm _ hI.integral_prod_right]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun δ ↦ by
    let G (z : MaxwellChartSpace L) := W (maxwellModeChart b z+(h+maxwellModeChart b (0,δ)))
    have hg : Continuous G :=
      hW.comp ((maxwellModeChart b).continuous_of_finiteDimensional.add continuous_const)
    have hgI : Integrable G (ν.prod μ) := Integrable.of_bound hg.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z ↦ by simpa [G,Real.norm_eq_abs] using hC _)
    change (∫ y,∫ x,P (x,(y,δ)) ∂ν ∂μ)=∫ z,G z ∂ν.prod μ
    rw [integral_prod_symm G hgI]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y ↦ by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        unfold P F G
        dsimp only
        rw [show (x,y+δ)=(x,y)+(0,δ) by simp,map_add]
        congr 1
        abel

theorem shiftedFermionIntegral_charge_monotone (ξ : ℝ) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (hdom : ∀ e>0, ∀ h, shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) h≤
      shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) 0)
    (e₁ e₂ : ℝ) (he₁ : 0<e₁) (he : e₁≤e₂) :
    shiftedFermionIntegral e₂ ξ (fun A ↦ W (e₂•A)) 0/freeMaxwellPartitionFunction L e₂ ξ ≤
      shiftedFermionIntegral e₁ ξ (fun A ↦ W (e₁•A)) 0/freeMaxwellPartitionFunction L e₁ ξ := by
  have he₂ := he₁.trans_le he
  obtain ⟨a,b,ha,hQ⟩ := meanZeroMaxwell_positive_modes (L := L) ξ hξ
  let v := chargeModeVariance a ha e₁
  let w := chargeModeVariance a ha e₂-v
  have hv (i : MeanZeroModeIndex L) : v i≤chargeModeVariance a ha e₂ i := by
    unfold v chargeModeVariance
    exact mul_le_mul_of_nonneg_right (show NNReal.mk (e₁^2) (sq_nonneg e₁)≤NNReal.mk (e₂^2) (sq_nonneg e₂) from pow_le_pow_left₀ he₁.le he 2) (by positivity)
  have hsum : v+w=chargeModeVariance a ha e₂ := by
    funext i
    exact add_tsub_cancel_of_le (hv i)
  have heq (e : ℝ) (he : 0<e) (h : NoncompactGaugeConfig L) :
      shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) (e⁻¹•h)/
        freeMaxwellPartitionFunction L e ξ = gaussianShiftedAverage b (chargeModeVariance a ha e) W h :=
    normalizedMaxwellCharge_integral_scaled e ξ he a ha b hQ W hW C hC h
  have h₁ := heq e₁ he₁ 0
  have h₂ := heq e₂ he₂ 0
  simp only [smul_zero] at h₁ h₂
  rw [h₁,h₂,← hsum,gaussianShiftedAverage_add b v w W hW C hC 0]
  have hbound (δ : MeanZeroModeIndex L→ℝ) :
      gaussianShiftedAverage b v W (0+maxwellModeChart b (0,δ))≤gaussianShiftedAverage b v W 0 := by
    rw [← heq e₁ he₁ _,← h₁]
    exact div_le_div_of_nonneg_right (hdom e₁ he₁ _) (freeMaxwellPartitionFunction_pos _ _ he₁ hξ).le
  have hF : Continuous (fun δ : MeanZeroModeIndex L→ℝ ↦ gaussianShiftedAverage b v W
      (0+maxwellModeChart b (0,δ))) := by
    unfold gaussianShiftedAverage
    have (i : Fin 4) : IsProbabilityMeasure (normalizedInterval (physicalHarmonicPeriods L 1 i)) :=
      normalizedInterval_probability _ (physicalHarmonicPeriods_pos 1 zero_lt_one i)
    have hc : Continuous (fun p : (MeanZeroModeIndex L→ℝ) × MaxwellChartSpace L ↦
        W (maxwellModeChart b p.2+(0+maxwellModeChart b (0,p.1)))) := by
      have hT : Continuous (maxwellModeChart b) := (maxwellModeChart b).continuous_of_finiteDimensional
      exact hW.comp ((hT.comp continuous_snd).add
        (continuous_const.add (hT.comp (continuous_const.prodMk continuous_fst))))
    apply continuous_of_dominated (bound := fun _ : MaxwellChartSpace L ↦ C)
    · intro δ
      exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro δ
      exact Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hC _
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun z ↦ hc.comp (continuous_id.prodMk continuous_const)
  have hB (δ : MeanZeroModeIndex L→ℝ) :
      |gaussianShiftedAverage b v W (0+maxwellModeChart b (0,δ))|≤C := by
    unfold gaussianShiftedAverage
    have (i : Fin 4) : IsProbabilityMeasure (normalizedInterval (physicalHarmonicPeriods L 1 i)) :=
      normalizedInterval_probability _ (physicalHarmonicPeriods_pos 1 zero_lt_one i)
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    let ν := (Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L 1 i))).prod
      (centeredGaussianProduct v)
    let P (z : MaxwellChartSpace L) := ‖W (maxwellModeChart b z+(0+maxwellModeChart b (0,δ)))‖
    have hi : (∫ z,P z ∂ν)≤∫ _ : MaxwellChartSpace L,C ∂ν :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ norm_nonneg _)
        (integrable_const C) (Filter.Eventually.of_forall fun z ↦ by simpa only [P,Real.norm_eq_abs] using hC _)
    simpa [ν,P] using hi
  have hI : Integrable (fun δ : MeanZeroModeIndex L→ℝ ↦ gaussianShiftedAverage b v W
      (0+maxwellModeChart b (0,δ))) (centeredGaussianProduct w) :=
    Integrable.of_bound hF.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun δ ↦ by simpa [Real.norm_eq_abs] using hB δ)
  simpa [integral_const] using integral_mono hI (integrable_const _) hbound

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
