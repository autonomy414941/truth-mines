/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.GaussianCrossingKernel
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NeutralWeightedReflectionCS
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Real-space boundary Gaussian as the exact retained-tuple Fourier pairing

For any finite half measure, a continuous bounded half amplitude
and the actual boundary trace map give an (L^2) Fourier-side
amplitude. Fubini with the independent probability Gaussian on
boundary momenta identifies the full two-half integral with the
same-tuple weighted Hilbert pairing. This proves reflection
Cauchy--Schwarz on the regulated finite measures.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate ENNReal NNReal

variable {ι Ω : Type*} [Fintype ι]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- Actual standard Gaussian product used for the boundary Fourier
identity. -/
def boundaryMomentumMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

instance boundaryMomentumMeasure_isProbability :
    IsProbabilityMeasure (boundaryMomentumMeasure ι) := by
  unfold boundaryMomentumMeasure
  infer_instance

/-- The exact boundary-difference Gaussian kernel. -/
def boundaryDifferenceGaussian (x y : ι → ℝ) : ℂ :=
  Real.exp (- (∑ i, (x i-y i)^2)/2)

/-- Fourier-side half amplitude with the original half measure. -/
def halfFourierAmplitude (μ : Measure Ω) (B : Ω → ι → ℝ) (F : Ω → ℂ) (k : ι → ℝ) : ℂ :=
  ∫ x, F x * boundaryCharacter k (B x) ∂μ

theorem halfFourierAmplitude_continuous (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Ω → ι → ℝ) (hB : Continuous B) (F : Ω → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ x, ‖F x‖≤C) :
    Continuous (halfFourierAmplitude μ B F) := by
  unfold halfFourierAmplitude
  apply continuous_of_dominated (bound := fun _ ↦ C)
  · intro k
    have h : Continuous (fun x ↦ F x*boundaryCharacter k (B x)) := by
      unfold boundaryCharacter
      fun_prop
    exact h.aestronglyMeasurable
  · intro k
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul,boundaryCharacter_norm,mul_one]
      exact hC x
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun x ↦ by
      unfold boundaryCharacter
      fun_prop

theorem halfFourierAmplitude_norm_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Ω → ι → ℝ) (hB : Continuous B) (F : Ω → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ x, ‖F x‖≤C) (k : ι → ℝ) :
    ‖halfFourierAmplitude μ B F k‖≤C*(μ.real Set.univ) := by
  have hm : Continuous (fun x ↦ F x*boundaryCharacter k (B x)) := by
    unfold boundaryCharacter
    fun_prop
  have hi : Integrable (fun x ↦ F x*boundaryCharacter k (B x)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ by rw [norm_mul,boundaryCharacter_norm,mul_one]; exact hC x)
  calc
    _ ≤ ∫ x, ‖F x*boundaryCharacter k (B x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x : Ω, C ∂μ := integral_mono hi.norm (integrable_const _)
      (fun x ↦ by rw [norm_mul,boundaryCharacter_norm,mul_one]; exact hC x)
    _ = _ := by rw [integral_const,smul_eq_mul,mul_comm]

theorem halfFourierAmplitude_memLp (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Ω → ι → ℝ) (hB : Continuous B) (F : Ω → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ x, ‖F x‖≤C) :
    MemLp (halfFourierAmplitude μ B F) 2 (boundaryMomentumMeasure ι) :=
  MemLp.of_bound (halfFourierAmplitude_continuous μ B hB F hF C hC).aestronglyMeasurable
    (C*(μ.real Set.univ))
    (Filter.Eventually.of_forall (halfFourierAmplitude_norm_le μ B hB F hF C hC))

/-- The actual real-space two-half Gaussian integral equals the
Fourier-space integral of the same pair of half amplitudes. -/
theorem boundaryFourier_pair [SecondCountableTopology Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Ω → ι → ℝ) (hB : Continuous B)
    (F G : Ω → ℂ) (hF : Continuous F) (hG : Continuous G)
    (C D : ℝ) (hC0 : 0≤C) (_hD0 : 0≤D)
    (hC : ∀ x, ‖F x‖≤C) (hD : ∀ x, ‖G x‖≤D) :
    (∫ z : Ω×Ω, F z.1 * star (G z.2) * boundaryDifferenceGaussian (B z.1) (B z.2)
      ∂μ.prod μ) =
      ∫ k, halfFourierAmplitude μ B F k * star (halfFourierAmplitude μ B G k)
        ∂boundaryMomentumMeasure ι := by
  let ν := boundaryMomentumMeasure ι
  let g (z : (Ω×Ω)×(ι→ℝ)) :=
    F z.1.1 * star (G z.1.2) * (boundaryCharacter z.2 (B z.1.1)*star (boundaryCharacter z.2 (B z.1.2)))
  have hg : Continuous g := by unfold g boundaryCharacter; fun_prop
  have hgi : Integrable g ((μ.prod μ).prod ν) := by
    refine Integrable.of_bound hg.aestronglyMeasurable (C*D) ?_
    exact Filter.Eventually.of_forall fun z ↦ by
      unfold g
      simp only [norm_mul,norm_star,boundaryCharacter_norm,mul_one]
      exact mul_le_mul (hC _) (hD _) (norm_nonneg _) hC0
  calc
    _ = ∫ z : Ω×Ω, ∫ k, g (z,k) ∂ν ∂μ.prod μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ by
        change _ = ∫ k, (F z.1*star (G z.2))*
          (boundaryCharacter k (B z.1)*star (boundaryCharacter k (B z.2))) ∂ν
        rw [integral_const_mul]
        change _ = _ * (∫ k, boundaryCharacter k (B z.1)*star (boundaryCharacter k (B z.2))
          ∂Measure.pi (fun _ ↦ gaussianReal 0 1))
        rw [boundaryGaussian_kernel]
        rfl
    _ = ∫ p, g p ∂(μ.prod μ).prod ν := (integral_prod g hgi).symm
    _ = ∫ k, ∫ z, g (z,k) ∂μ.prod μ ∂ν := integral_prod_symm g hgi
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun k ↦ by
        have he : (fun z : Ω×Ω ↦ g (z,k)) =
            fun z ↦ (F z.1*boundaryCharacter k (B z.1))*star (G z.2*boundaryCharacter k (B z.2)) := by
          funext z
          unfold g
          rw [star_mul]
          ring
        change (∫ z, g (z,k) ∂μ.prod μ) = _
        rw [he]
        rw [integral_prod_mul (f := fun x ↦ F x*boundaryCharacter k (B x))
          (g := fun y ↦ star (G y*boundaryCharacter k (B y)))]
        unfold halfFourierAmplitude
        have hs : (∫ y, star (G y*boundaryCharacter k (B y)) ∂μ) =
            star (∫ y, G y*boundaryCharacter k (B y) ∂μ) := integral_conj
        rw [hs]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
