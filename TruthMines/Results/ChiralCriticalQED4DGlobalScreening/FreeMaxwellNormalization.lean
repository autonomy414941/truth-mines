/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellGaussianChart
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.GaussianModes
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Normalization of the specified free Maxwell law

The frozen harmonic-domain Lebesgue integral is transformed to the
positive Gaussian mode law. The finite nonzero Haar and harmonic
volume factors are not silently normalized away.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem harmonicBox_volume_pos_finite (e₀ : ℝ) (he : 0 < e₀) :
    0 < volume (harmonicBox L e₀) ∧ volume (harmonicBox L e₀) < ∞ := by
  have hL (μ : Fin 4) : 0 < (L μ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (L μ))
  have hp (μ : Fin 4) : 0 < 2 * Real.pi / (e₀ * (L μ : ℝ)) :=
    div_pos (mul_pos two_pos Real.pi_pos) (mul_pos he (hL μ))
  rw [harmonicBox, volume_pi_pi]
  simp only [Real.volume_Ico, sub_zero, ← ENNReal.ofReal_prod_of_nonneg (fun μ _ ↦ (hp μ).le)]
  exact ⟨ENNReal.ofReal_pos.mpr (Finset.prod_pos fun μ _ ↦ hp μ), ENNReal.ofReal_lt_top⟩

/-- The transformed restriction of the frozen Lebesgue domain is
precisely the harmonic-box restriction in Gaussian coordinates. -/
theorem maxwellModeChart_restrict_volume (e₀ : ℝ)
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L)) :
    ∃ c : NNReal, 0 < c ∧
      Measure.map (maxwellModeChart b).symm
        ((volume : Measure (NoncompactGaugeConfig L)).restrict (zeroModeDomain L e₀)) =
          c • (volume : Measure (MaxwellChartSpace L)).restrict
            (harmonicBox L e₀ ×ˢ Set.univ) := by
  obtain ⟨c, hc, hmap⟩ := maxwellModeChart_volume b
  let T := (maxwellModeChart b).toContinuousLinearEquiv
  let E : Set (MaxwellChartSpace L) := harmonicBox L e₀ ×ˢ Set.univ
  have hE : MeasurableSet E := (harmonicBox_measurable L e₀).prod MeasurableSet.univ
  have hD : zeroModeDomain L e₀ = T.symm ⁻¹' E := by
    ext A
    have hh := maxwellModeChart_preimage e₀ b
    change A ∈ zeroModeDomain L e₀ ↔ (maxwellModeChart b).symm A ∈ E
    rw [← show (maxwellModeChart b) ⁻¹' zeroModeDomain L e₀ = E from hh]
    simp
  refine ⟨c, hc, ?_⟩
  change Measure.map T.symm (volume.restrict (zeroModeDomain L e₀)) =
    c • volume.restrict E
  ext s hs
  rw [Measure.map_apply T.symm.continuous.measurable hs, Measure.restrict_apply (T.symm.continuous.measurable hs),
    hD, ← Set.preimage_inter, ← Measure.map_apply T.symm.continuous.measurable (hs.inter hE)]
  change (Measure.map (maxwellModeChart b).symm volume) (s ∩ E) = _
  rw [hmap, Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hs]

/-- Every nonnegative harmonic-independent observable is integrated
against the actual independent positive Gaussian law, with a single
finite nonzero normalization factor. -/
theorem freeMaxwell_lintegral_modes (e₀ ξ : ℝ) (he : 0 < e₀)
    (a : MeanZeroModeIndex L → ℝ) (ha : ∀ i, 0 < a i)
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) +
        gaugeFixingAction ξ (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) =
          ∑ i, a i * (y i) ^ 2) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ (H : NoncompactGaugeConfig L → ℝ≥0∞) (F : (MeanZeroModeIndex L → ℝ) → ℝ≥0∞),
        Measurable F → (∀ z, H (maxwellModeChart b z) = F z.2) →
        (∫⁻ A in zeroModeDomain L e₀, ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A) * H A) =
          C * ∫⁻ y, F y ∂Measure.pi (fun i ↦ normalModeMeasure (a i)) := by
  obtain ⟨c, hc, hmap⟩ := maxwellModeChart_restrict_volume e₀ b
  let M : ℝ≥0∞ := ENNReal.ofReal (∏ i, normalModeMass (a i))
  let V : ℝ≥0∞ := volume (harmonicBox L e₀)
  have hV := harmonicBox_volume_pos_finite (L := L) e₀ he
  have hM : 0 < M := ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ normalModeMass_pos (a i))
  refine ⟨(c : ℝ≥0∞) * V * M, ?_, ?_, ?_⟩
  · have hc' : 0 < (c : ℝ≥0∞) := ENNReal.coe_pos.mpr hc
    exact ENNReal.mul_pos (ENNReal.mul_pos hc'.ne' hV.1.ne').ne' hM.ne' 
  · apply lt_top_iff_ne_top.mpr
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hV.2.ne) ENNReal.ofReal_ne_top
  · intro H F hF hHF
    let T := (maxwellModeChart b).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    let g : (MeanZeroModeIndex L → ℝ) → ℝ≥0∞ :=
      fun y ↦ ENNReal.ofReal (Real.exp (-∑ i, a i * (y i)^2)) * F y
    have hg : Measurable g := by
      unfold g
      have hg₁ : Continuous (fun y : MeanZeroModeIndex L → ℝ ↦ Real.exp (-∑ i, a i * (y i)^2)) := by
        fun_prop
      exact hg₁.measurable.ennreal_ofReal.mul hF
    have heval (z : MaxwellChartSpace L) :
        ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ (maxwellModeChart b z)) *
          H (maxwellModeChart b z) = g z.2 := by
      rw [freeMaxwellBoltzmannWeight, maxwellModeChart_action ξ a b hQ, hHF]
    calc
      _ = ∫⁻ z, g z.2 ∂Measure.map T.symm (volume.restrict (zeroModeDomain L e₀)) := by
        rw [lintegral_map_equiv]
        apply lintegral_congr
        intro A
        have h := heval ((maxwellModeChart b).symm A)
        rw [LinearEquiv.apply_symm_apply] at h
        exact h
      _ = (c : ℝ≥0∞) * ∫⁻ z in harmonicBox L e₀ ×ˢ Set.univ, g z.2 := by
        change (∫⁻ z, g z.2 ∂Measure.map (maxwellModeChart b).symm _) = _
        rw [hmap, lintegral_smul_measure]
        rfl
      _ = (c : ℝ≥0∞) * (V * ∫⁻ y, g y) := by
        change (c : ℝ≥0∞) * ∫⁻ z, g z.2 ∂((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (MeanZeroModeIndex L → ℝ))).restrict (harmonicBox L e₀ ×ˢ Set.univ) = _
        rw [← Measure.prod_restrict, Measure.restrict_univ]
        congr 1
        have hm : Measurable (fun z : MaxwellChartSpace L ↦ g z.2) := hg.comp measurable_snd
        rw [lintegral_prod (fun z : MaxwellChartSpace L ↦ g z.2) hm.aemeasurable]
        change (∫⁻ _x : (Fin 4 → ℝ) in harmonicBox L e₀, ∫⁻ y, g y) = V * ∫⁻ y, g y
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ = _ := by
        have heq := gaussian_lintegral_from_modes
          (MeasurableEquiv.refl (MeanZeroModeIndex L → ℝ)) (MeasurePreserving.id volume) a
          (fun i ↦ (ha i).le) (fun y ↦ ∑ i, a i * (y i)^2)
          (fun _ ↦ rfl) Set.univ MeasurableSet.univ F hF
        simp only [Set.preimage_univ, Measure.restrict_univ] at heq
        change (∫⁻ y, g y) = M * ∫⁻ y, F y ∂Measure.pi (fun i ↦ normalModeMeasure (a i)) at heq
        rw [heq]
        ac_rfl

/-- The original free partition function is genuinely positive and
finite, as a Lebesgue integral on the stated domain. -/
theorem freeMaxwellPartitionFunction_pos (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ) :
    0 < freeMaxwellPartitionFunction L e₀ ξ := by
  obtain ⟨a, b, ha, hQ⟩ := meanZeroMaxwell_positive_modes (L := L) ξ hξ
  obtain ⟨C, hC, hCf, hformula⟩ := freeMaxwell_lintegral_modes e₀ ξ he a ha b hQ
  have (i : MeanZeroModeIndex L) : IsProbabilityMeasure (normalModeMeasure (a i)) := by
    rw [normalModeMeasure, dite_eq_left (ha i)]
    infer_instance
  have : IsProbabilityMeasure (Measure.pi (fun i ↦ normalModeMeasure (a i))) := inferInstance
  have hf := hformula (fun _ ↦ 1) (fun _ ↦ 1) measurable_const (fun _ ↦ rfl)
  simp only [mul_one, lintegral_const, measure_univ] at hf
  unfold freeMaxwellPartitionFunction
  rw [integral_eq_lintegral_of_nonneg_ae]
  · rw [hf]
    exact ENNReal.toReal_pos hC.ne' hCf.ne
  · exact Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  · exact (Real.continuous_exp.comp ((continuous_maxwellAction (L := L)).add
      (continuous_gaugeFixingAction (L := L) ξ)).neg).aestronglyMeasurable

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
