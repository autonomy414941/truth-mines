/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FreeMaxwellMoments
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Positive Gaussian crossing integrals and boundary Fourier kernel

The actual positive mode law gives a strictly positive Fourier
transform on every real linear character. The finite-dimensional
Hubbard--Stratonovich identity for the difference of half boundary
fields uses ordinary probability measures and bounded characters.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {ι : Type*} [Fintype ι]

/-- Exact complex Fourier integral of the independent positive
Gaussian modes, for every real frequency vector. -/
theorem modeSum_fourier (a : ι → ℝ) (ha : ∀ i, 0 < a i) (k : ι → ℝ) :
    (∫ y : ι → ℝ, Complex.exp (((∑ i, k i * y i : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi (fun i ↦ normalModeMeasure (a i))) =
      Complex.exp (-((modeSumVariance a ha k : ℝ) : ℂ) / 2) := by
  have (i : ι) : IsProbabilityMeasure (normalModeMeasure (a i)) :=
    positiveMode_isProbability (a i) (ha i)
  have he : (fun y : ι → ℝ ↦ Complex.exp (((∑ i, k i * y i : ℝ) : ℂ) * Complex.I)) =
      fun y ↦ ∏ i, Complex.exp (((k i * y i : ℝ) : ℂ) * Complex.I) := by
    funext y
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
  rw [he, integral_fintype_prod_eq_prod
    (f := fun i (x : ℝ) ↦ Complex.exp (((k i * x : ℝ) : ℂ) * Complex.I))]
  have hf (i : ι) :
      (∫ x : ℝ, Complex.exp (((k i * x : ℝ) : ℂ) * Complex.I) ∂normalModeMeasure (a i)) =
        Complex.exp (-((positiveModeVariance (a i) (ha i) : ℝ) : ℂ) * (k i : ℂ)^2 / 2) := by
    rw [normalModeMeasure, dite_eq_left (ha i)]
    push_cast
    rw [← charFun_apply_real, charFun_gaussianReal]
    simp
    ring_nf
  simp_rw [hf, ← Complex.exp_sum]
  congr 1
  change (∑ i : ι, -((positiveModeVariance (a i) (ha i) : ℝ) : ℂ) * (k i : ℂ)^2 / 2) =
    -((∑ i : ι, (k i)^2 * (positiveModeVariance (a i) (ha i) : ℝ) : ℝ) : ℂ) / 2
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The crossing-gradient Fourier damping factor is strictly positive
even when the linear character is constant. -/
theorem modeSum_fourier_positive (a : ι → ℝ) (ha : ∀ i, 0 < a i) (k : ι → ℝ) :
    0 < (∫ y : ι → ℝ, Complex.exp (((∑ i, k i * y i : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi (fun i ↦ normalModeMeasure (a i))).re := by
  rw [modeSum_fourier a ha k]
  have he : -((modeSumVariance a ha k : ℝ) : ℂ) / 2 =
      ((-(modeSumVariance a ha k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.exp_ofReal_re]
  exact Real.exp_pos _

/-- A normalized Fourier character of a finite real boundary
configuration. -/
def boundaryCharacter (k x : ι → ℝ) : ℂ :=
  Complex.exp (((∑ i, k i * x i : ℝ) : ℂ) * Complex.I)

theorem boundaryCharacter_conj_mul (k x y : ι → ℝ) :
    boundaryCharacter k x * star (boundaryCharacter k y) = boundaryCharacter k (x-y) := by
  unfold boundaryCharacter
  change _ * (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]
  push_cast
  congr 1
  ring

theorem boundaryCharacter_norm (k x : ι → ℝ) : ‖boundaryCharacter k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [Fintype ι] in
private theorem unitModeMeasure (i : ι) :
    normalModeMeasure ((fun _ : ι ↦ (1 / 2 : ℝ)) i) = gaussianReal 0 1 := by
  rw [normalModeMeasure, dite_eq_left (by norm_num)]
  congr 1
  apply NNReal.eq
  change (2 * (1/2 : ℝ))⁻¹ = 1
  norm_num

/-- Exact bounded Fourier representation of the Gaussian difference
kernel used at a pair of reflected boundary slices. -/
theorem boundaryGaussian_kernel (x y : ι → ℝ) :
    (∫ k : ι → ℝ, boundaryCharacter k x * star (boundaryCharacter k y)
      ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) =
      ((Real.exp (-(∑ i, (x i - y i)^2) / 2) : ℝ) : ℂ) := by
  have hμ : (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)) =
      Measure.pi (fun i ↦ normalModeMeasure ((fun _ : ι ↦ (1/2 : ℝ)) i)) := by
    congr 1
    funext i
    exact (unitModeMeasure i).symm
  rw [hμ]
  simp_rw [boundaryCharacter_conj_mul]
  have he (k : ι → ℝ) : boundaryCharacter k (x-y) =
      Complex.exp (((∑ i, (x i-y i) * k i : ℝ) : ℂ) * Complex.I) := by
    unfold boundaryCharacter
    congr 3
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp_rw [he]
  rw [modeSum_fourier (fun _ : ι ↦ (1/2 : ℝ)) (fun _ ↦ by norm_num)]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  have hV : (modeSumVariance (fun _ : ι ↦ (1/2 : ℝ)) (fun _ ↦ by norm_num)
      (fun i ↦ x i - y i) : ℝ) = ∑ i, (x i-y i)^2 := by
    change (∑ i, (x i - y i)^2 * (2 * (1/2 : ℝ))⁻¹) = _
    norm_num
  rw [hV]
  push_cast
  rfl

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
