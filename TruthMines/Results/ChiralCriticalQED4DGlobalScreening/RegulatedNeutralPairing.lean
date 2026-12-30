/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteHalfRegulator
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NeutralWeightedReflectionCS
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Retained-tuple Gaussian pairing on the finite regulated half space

The Fourier identity is applied separately to every neutral tuple.
The resulting inner product proves positivity and Cauchy–Schwarz for
the original real-space integral with its boundary coupling.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ComplexConjugate

variable {ι J Ω : Type*} [Fintype ι] [Fintype J]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [SecondCountableTopology Ω]

/-- The pairing before applying the Gaussian Fourier transform. -/
def regulatedNeutralPairing (μ : Measure Ω) (B : Ω → ι → ℝ)
    (w : J → ℝ) (F G : J → Ω → ℂ) : ℂ :=
  ∑ j, (w j : ℂ) * ∫ z : Ω×Ω, F j z.1 * star (G j z.2) *
    boundaryDifferenceGaussian (B z.1) (B z.2) ∂μ.prod μ

theorem regulatedNeutralPairing_eq (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Ω → ι → ℝ) (hB : Continuous B) (w : J → ℝ) (F G : J → Ω → ℂ)
    (hF : ∀ j, Continuous (F j)) (hG : ∀ j, Continuous (G j))
    (C D : J → ℝ) (hC0 : ∀ j, 0≤C j) (hD0 : ∀ j, 0≤D j)
    (hC : ∀ j x, ‖F j x‖≤C j) (hD : ∀ j x, ‖G j x‖≤D j) :
    regulatedNeutralPairing μ B w F G =
      neutralWeightedPairing (boundaryMomentumMeasure ι) w
        (fun j ↦ halfFourierAmplitude μ B (F j)) (fun j ↦ halfFourierAmplitude μ B (G j)) := by
  unfold regulatedNeutralPairing neutralWeightedPairing
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [boundaryFourier_pair μ B hB _ _ (hF j) (hG j) (C j) (D j)
    (hC0 j) (hD0 j) (hC j) (hD j)]

theorem regulatedNeutralPairing_self_nonneg (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Ω → ι → ℝ) (hB : Continuous B) (w : J → ℝ) (hw : ∀ j, 0≤w j)
    (F : J → Ω → ℂ) (hF : ∀ j, Continuous (F j))
    (C : J → ℝ) (hC0 : ∀ j, 0≤C j) (hC : ∀ j x, ‖F j x‖≤C j) :
    0≤(regulatedNeutralPairing μ B w F F).re ∧ (regulatedNeutralPairing μ B w F F).im=0 := by
  rw [regulatedNeutralPairing_eq μ B hB w F F hF hF C C hC0 hC0 hC hC]
  exact neutralWeightedPairing_self_nonneg _ w hw _
    (fun j ↦ halfFourierAmplitude_memLp μ B hB _ (hF j) (C j) (hC j))

theorem regulatedNeutralPairing_cauchySchwarz (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Ω → ι → ℝ) (hB : Continuous B) (w : J → ℝ) (hw : ∀ j, 0≤w j)
    (F G : J → Ω → ℂ) (hF : ∀ j, Continuous (F j)) (hG : ∀ j, Continuous (G j))
    (C D : J → ℝ) (hC0 : ∀ j, 0≤C j) (hD0 : ∀ j, 0≤D j)
    (hC : ∀ j x, ‖F j x‖≤C j) (hD : ∀ j x, ‖G j x‖≤D j) :
    ‖regulatedNeutralPairing μ B w F G‖^2 ≤
      (regulatedNeutralPairing μ B w F F).re*(regulatedNeutralPairing μ B w G G).re := by
  rw [regulatedNeutralPairing_eq μ B hB w F G hF hG C D hC0 hD0 hC hD,
    regulatedNeutralPairing_eq μ B hB w F F hF hF C C hC0 hC0 hC hC,
    regulatedNeutralPairing_eq μ B hB w G G hG hG D D hD0 hD0 hD hD]
  exact neutralWeightedPairing_cauchySchwarz _ w hw _ _
    (fun j ↦ halfFourierAmplitude_memLp μ B hB _ (hF j) (C j) (hC j))
    (fun j ↦ halfFourierAmplitude_memLp μ B hB _ (hG j) (D j) (hD j))

/-- The finite sum is also the integral of the original paired
kernel. The equality uses actual integrability, not a formal exchange. -/
theorem regulatedNeutralPairing_integral (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Ω → ι → ℝ) (hB : Continuous B) (w : J → ℝ) (F G : J → Ω → ℂ)
    (hF : ∀ j, Continuous (F j)) (hG : ∀ j, Continuous (G j))
    (C D : J → ℝ) (hC0 : ∀ j, 0≤C j)
    (hC : ∀ j x, ‖F j x‖≤C j) (hD : ∀ j x, ‖G j x‖≤D j) :
    regulatedNeutralPairing μ B w F G =
      ∫ z : Ω×Ω, (∑ j, (w j : ℂ)*F j z.1*star (G j z.2)) *
        boundaryDifferenceGaussian (B z.1) (B z.2) ∂μ.prod μ := by
  let f (j : J) (z : Ω×Ω) :=
    (w j : ℂ)*(F j z.1*star (G j z.2)*boundaryDifferenceGaussian (B z.1) (B z.2))
  have hi (j : J) : Integrable (f j) (μ.prod μ) := by
    have hc : Continuous (f j) := by unfold f boundaryDifferenceGaussian; fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable (|w j| *C j*D j) ?_
    exact Filter.Eventually.of_forall fun z ↦ by
      have hk : ‖boundaryDifferenceGaussian (B z.1) (B z.2)‖≤1 := by
        unfold boundaryDifferenceGaussian
        rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num)
      unfold f
      simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ |w j| *(C j*D j*1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul (hC j _) (hD j _) (norm_nonneg _) (hC0 j)) hk
              (norm_nonneg _) (mul_nonneg (hC0 j) ((norm_nonneg _).trans (hD j z.2)))) (abs_nonneg _)
        _ = _ := by ring
  have he (z : Ω×Ω) : (∑ j, (w j : ℂ)*F j z.1*star (G j z.2)) *
      boundaryDifferenceGaussian (B z.1) (B z.2) = ∑ j, f j z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold f
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ ↦ hi j)]
  unfold regulatedNeutralPairing
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold f
  rw [integral_const_mul]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
