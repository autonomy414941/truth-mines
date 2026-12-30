/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.OriginalMaxwellChargeNormalization

/-!
# Exact zero-charge limit of the shifted partition ratio

All harmonic angles have the same physical normalized range as the
charge tends to zero. Bounded determinant continuity and the fixed
diagonal Gaussian probability law give a dominated-convergence
limit, including an arbitrary fixed external link-angle field.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem normalizedBox_dilate_each {ι : Type*} [Fintype ι] (T e : ι→ℝ)
    (hT : ∀ i, 0<T i) (he : ∀ i, 0<e i) :
    Measure.map (fun x : ι→ℝ ↦ fun i ↦ e i*x i)
      (Measure.pi fun i ↦ normalizedInterval (T i)) =
      Measure.pi fun i ↦ normalizedInterval (e i*T i) := by
  have (i : ι) : IsProbabilityMeasure (normalizedInterval (T i)) :=
    normalizedInterval_probability _ (hT i)
  have (i : ι) : SigmaFinite ((normalizedInterval (T i)).map (fun x : ℝ ↦ e i*x)) := by
    rw [normalizedInterval_dilate (T i) (e i) (hT i) (he i)]
    have := normalizedInterval_probability _ (mul_pos (he i) (hT i))
    infer_instance
  rw [Measure.pi_map_pi (f := fun (i : ι) (x : ℝ) ↦ e i*x)
    (fun i ↦ (show Measurable (fun x : ℝ ↦ e i*x) from measurable_const.mul measurable_id).aemeasurable)]
  simp_rw [normalizedInterval_dilate _ _ (hT _) (he _)]

def shiftedZeroModeIntegral (W : NoncompactGaugeConfig L→ℝ) (h : NoncompactGaugeConfig L) :=
  ∫ φ : Fin 4→ℝ, W (h+harmonicEmbedding L (fun i ↦ φ i/(L i:ℝ)))
    ∂Measure.pi (fun _ : Fin 4 ↦ normalizedInterval (2*Real.pi))

theorem shiftedZeroModeIntegral_eq_physical (W : NoncompactGaugeConfig L→ℝ)
    (hW : Continuous W) (h : NoncompactGaugeConfig L) :
    shiftedZeroModeIntegral W h =
      ∫ θ, W (h+harmonicEmbedding L θ) ∂Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L 1 i)) := by
  let D (θ : Fin 4→ℝ) (i : Fin 4) := (L i:ℝ)*θ i
  let H (φ : Fin 4→ℝ) := W (h+harmonicEmbedding L (fun i ↦ φ i/(L i:ℝ)))
  let ν := Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L 1 i))
  let ρ := Measure.pi (fun _ : Fin 4 ↦ normalizedInterval (2*Real.pi))
  have hD : Continuous D := by unfold D; fun_prop
  have hH : Continuous H := by
    unfold H
    exact hW.comp (continuous_const.add ((harmonicEmbedding L).continuous_of_finiteDimensional.comp
      (continuous_pi fun _ ↦ (continuous_apply _).div_const _)))
  have hm (i : Fin 4) : (L i:ℝ)*physicalHarmonicPeriods L 1 i=2*Real.pi := by
    unfold physicalHarmonicPeriods
    field_simp [show (L i:ℝ)≠0 by exact_mod_cast NeZero.ne (L i)]
  have hd : Measure.map D ν=ρ := by
    have h := normalizedBox_dilate_each (physicalHarmonicPeriods L 1) (fun i ↦ (L i:ℝ))
      (physicalHarmonicPeriods_pos 1 zero_lt_one)
      (fun i ↦ Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (L i))))
    simp_rw [hm] at h
    exact h
  change (∫ φ,H φ ∂ρ)=_
  rw [← hd,integral_map hD.measurable.aemeasurable hH.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun θ ↦ by
    unfold H D
    have heq : (fun i : Fin 4 ↦ (L i:ℝ)*θ i/(L i:ℝ))=θ := by
      funext i
      exact mul_div_cancel_left₀ (θ i) (show (L i:ℝ)≠0 by exact_mod_cast NeZero.ne (L i))
    dsimp only
    rw [heq]

theorem shiftedPartitionRatio_tendsto_zero (ξ : ℝ) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (h : NoncompactGaugeConfig L) (e : ℕ→ℝ) (he : ∀ n, 0<e n)
    (hle : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n ↦ shiftedFermionIntegral (e n) ξ (fun A ↦ W (e n•A)) ((e n)⁻¹•h)/
      freeMaxwellPartitionFunction L (e n) ξ) atTop (𝓝 (shiftedZeroModeIntegral W h)) := by
  obtain ⟨a,b,ha,hQ⟩ := meanZeroMaxwell_positive_modes (L := L) ξ hξ
  let ν := Measure.pi (fun i ↦ normalizedInterval (physicalHarmonicPeriods L 1 i))
  let ρ := Measure.pi fun i ↦ normalModeMeasure (a i)
  have (i : Fin 4) : IsProbabilityMeasure (normalizedInterval (physicalHarmonicPeriods L 1 i)) :=
    normalizedInterval_probability _ (physicalHarmonicPeriods_pos 1 zero_lt_one i)
  have (i : MeanZeroModeIndex L) : IsProbabilityMeasure (normalModeMeasure (a i)) :=
    positiveMode_isProbability _ (ha i)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  let P (t : ℝ) (z : MaxwellChartSpace L) := W (maxwellModeChart b (z.1,t•z.2)+h)
  have hP (t : ℝ) : Continuous (P t) :=
    hW.comp (((maxwellModeChart b).continuous_of_finiteDimensional.comp
      (continuous_fst.prodMk ((show Continuous (fun _ : MaxwellChartSpace L ↦ t) from continuous_const).smul continuous_snd))).add
      (show Continuous (fun _ : MaxwellChartSpace L ↦ h) from continuous_const))
  have hI : Integrable (P 0) (ν.prod ρ) := Integrable.of_bound (hP 0).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ by simpa [P,Real.norm_eq_abs] using hC _)
  have hzero : (∫ z,P 0 z ∂ν.prod ρ)=shiftedZeroModeIntegral W h := by
    rw [shiftedZeroModeIntegral_eq_physical W hW h,integral_prod (P 0) hI]
    have heq (z : MaxwellChartSpace L) : P 0 z=W (h+harmonicEmbedding L z.1) := by
      unfold P
      rw [zero_smul,maxwellModeChart_apply]
      simp [add_comm]
    simp_rw [heq]
    simp [integral_const,measureReal_def,measure_univ,ν]
  rw [← hzero]
  simp_rw [normalizedMaxwellCharge_integral (e _) ξ (he _) a ha b hQ W hW C hC h]
  change Tendsto (fun n ↦ ∫ z,P (e n) z ∂ν.prod ρ) atTop (𝓝 (∫ z,P 0 z ∂ν.prod ρ))
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ C)
  · intro n
    exact (hP (e n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Filter.Eventually.of_forall fun z ↦ by simpa [P,Real.norm_eq_abs] using hC _
  · exact Filter.Eventually.of_forall fun z ↦ by
      have hc : Continuous (fun t : ℝ ↦ P t z) := by
        unfold P
        exact hW.comp (((maxwellModeChart b).continuous_of_finiteDimensional.comp
          ((show Continuous (fun _ : ℝ ↦ z.1) from continuous_const).prodMk
            (continuous_id.smul (show Continuous (fun _ : ℝ ↦ z.2) from continuous_const)))).add
          (show Continuous (fun _ : ℝ ↦ h) from continuous_const))
      exact hc.continuousAt.tendsto.comp hle

theorem shiftedZeroModeIntegral_domination (ξ : ℝ) (hξ : 0<ξ)
    (W : NoncompactGaugeConfig L→ℝ) (hW : Continuous W) (C : ℝ) (hC : ∀ A, |W A|≤C)
    (hdom : ∀ e>0, ∀ h, shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) h≤
      shiftedFermionIntegral e ξ (fun A ↦ W (e•A)) 0)
    (h : NoncompactGaugeConfig L) :
    shiftedZeroModeIntegral W h≤shiftedZeroModeIntegral W 0 := by
  let e (n : ℕ) := ((n:ℝ)+1)⁻¹
  have he (n : ℕ) : 0<e n := by unfold e; positivity
  have hle : Tendsto e atTop (𝓝 0) := by
    unfold e
    exact tendsto_inv_atTop_zero.comp (atTop.tendsto_atTop_add_const_right 1 tendsto_natCast_atTop_atTop)
  apply le_of_tendsto_of_tendsto'
    (shiftedPartitionRatio_tendsto_zero ξ hξ W hW C hC h e he hle)
    (shiftedPartitionRatio_tendsto_zero ξ hξ W hW C hC 0 e he hle)
  intro n
  simp only [smul_zero]
  exact div_le_div_of_nonneg_right (hdom (e n) (he n) _) (freeMaxwellPartitionFunction_pos _ _ (he n) hξ).le

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
