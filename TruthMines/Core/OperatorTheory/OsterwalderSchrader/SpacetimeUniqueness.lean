module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeCharacters
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Uniqueness of the mixed spectral measure and the joint continuous calculus

All integer spatial characters, including those at time zero, matter: these are complex
moments, not real temporal autocorrelations. The same separating family determines the
operator-valued calculus.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

open MeasureTheory
open scoped CStarAlgebra

theorem dense_span_atoms : Dense (Submodule.span ℂ (Set.range atom) : Set C(SpectralBox, ℂ)) := by
  have h := continuous_atoms_dense
  rwa [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination] at h

section IntegralOnCompactMetric

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def integralFunctional (μ : Measure K) [IsFiniteMeasure μ] :
    C(K, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

theorem integralFunctional_apply (μ : Measure K) [IsFiniteMeasure μ]
    (f : C(K, ℂ)) : integralFunctional μ f = ∫ p, f p ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) μ (𝕜 := ℂ) f)

end IntegralOnCompactMetric

/-- The full Fourier–Hausdorff moment array determines a finite positive Borel measure
on the transfer interval times the Brillouin torus. -/
theorem measure_eq_of_joint_moments {μ ν : Measure SpectralBox} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ n a, ∫ p, kernel n a p ∂μ = ∫ p, kernel n a p ∂ν) : μ = ν := by
  have hI : integralFunctional μ = integralFunctional ν := by
    apply ContinuousLinearMap.ext_on dense_span_atoms
    rintro _ ⟨i, rfl⟩
    exact (integralFunctional_apply μ (atom i)).trans
      ((h i.1 i.2).trans (integralFunctional_apply ν (atom i)).symm)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(SpectralBox, ℂ) := ⟨fun p => (f p : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hg : ∫ p, g p ∂μ = ∫ p, g p ∂ν := by
    rw [← integralFunctional_apply, ← integralFunctional_apply, hI]
  apply Complex.ofReal_injective
  calc
    _ = ∫ p, g p ∂μ := integral_ofReal.symm
    _ = ∫ p, g p ∂ν := hg
    _ = _ := integral_ofReal

/-- The four physical generators (equivalently the time coordinate and all spatial
characters) fix the entire unital continuous functional calculus. -/
theorem calculus_eq_of_coordinates {A : Type*} [CStarAlgebra A]
    (Φ Ψ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] A) (ht : Φ lambda = Ψ lambda)
    (hs : ∀ a, Φ (character a) = Ψ (character a)) : Φ = Ψ := by
  let f : C(SpectralBox, ℂ) →L[ℂ] A := ⟨Φ.toLinearMap, map_continuous Φ⟩
  let g : C(SpectralBox, ℂ) →L[ℂ] A := ⟨Ψ.toLinearMap, map_continuous Ψ⟩
  have e : f = g := by
    apply ContinuousLinearMap.ext_on dense_span_atoms
    rintro _ ⟨i, rfl⟩
    change Φ (atom i) = Ψ (atom i)
    simp only [atom, kernel, map_mul, map_pow, ht, hs]
  exact DFunLike.ext Φ Ψ fun p => congrArg (fun L : C(SpectralBox, ℂ) →L[ℂ] A => L p) e

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
