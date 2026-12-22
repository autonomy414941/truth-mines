module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeMeasure

/-!
# Complex Gram coefficients and intertwining for the joint vector measure

Using the full complex vector state, rather than only diagonal real moments, keeps
the relative phases of spatial translations. Intertwining for continuous test
functions extends to every square-integrable function.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

open MeasureTheory
open scoped CStarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

section GramOnCompactMetric

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Multiplication on L² really multiplies representatives of continuous tests. -/
theorem multiplier_toLp (ν : Measure K) [IsFiniteMeasure ν] (g h : C(K, ℂ)) :
    multiplier ν g (ContinuousMap.toLp 2 ν ℂ h) = ContinuousMap.toLp 2 ν ℂ (g*h) := by
  apply Lp.ext
  filter_upwards [multiplier_ae ν g (ContinuousMap.toLp 2 ν ℂ h),
    ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) h,
    ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) (g*h)] with p hm hh hk
  exact hm.trans ((congrArg (g p * ·) hh).trans hk.symm)

/-- The Gram pairing of every two continuous spectral tests equals the original
Hilbert pairing; neither test is required to be real. -/
theorem vectorMeasure_gram (Φ : C(K, ℂ) →⋆ₐ[ℂ] Op) (x : H) (g h : C(K, ℂ)) :
    inner ℂ (Φ g x) (Φ h x) =
      inner ℂ (ContinuousMap.toLp 2 (vectorMeasure Φ x) ℂ g) (ContinuousMap.toLp 2 (vectorMeasure Φ x) ℂ h) := by
  let ν := vectorMeasure Φ x
  calc
    _ = inner ℂ x (Φ (star g * h) x) := by
      rw [map_mul, map_star]
      exact (ContinuousLinearMap.adjoint_inner_right (Φ g) x (Φ h x)).symm
    _ = ∫ p, (star g * h) p ∂ν := (integral_vectorMeasure Φ x _).symm
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) g,
        ContinuousMap.coeFn_toLp (p := 2) ν (𝕜 := ℂ) h] with p hg hh
      rw [hg, hh]
      exact mul_comm _ _

end GramOnCompactMetric

/-- An orbit correspondence on the dense Fourier–Hausdorff system agrees on every
continuous test and intertwines multiplication on the entire L² space. -/
theorem intertwines_of_atoms (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] Op) (x : H) (ν : Measure SpectralBox)
    [IsFiniteMeasure ν] (W : Lp ℂ 2 ν →L[ℂ] H)
    (hw : ∀ i : Index, W (ContinuousMap.toLp 2 ν ℂ (atom i)) = Φ (atom i) x)
    (g : C(SpectralBox, ℂ)) (f : Lp ℂ 2 ν) : W (multiplier ν g f) = Φ g (W f) := by
  let Q := ContinuousMap.toLp 2 ν ℂ (E := ℂ)
  let P : C(SpectralBox, ℂ) →L[ℂ] Op := ⟨Φ.toLinearMap, map_continuous Φ⟩
  let eval := (ContinuousLinearMap.apply ℂ H x).comp P
  have agree : W.comp Q = eval := by
    apply ContinuousLinearMap.ext_on dense_span_atoms
    rintro _ ⟨i, rfl⟩
    exact hw i
  have allTests (h : C(SpectralBox, ℂ)) : W (Q h) = Φ h x :=
    congrArg (fun A : C(SpectralBox, ℂ) →L[ℂ] H => A h) agree
  have dense : DenseRange Q :=
    ContinuousMap.toLp_denseRange ℂ ν ℂ (by norm_num : (2 : ENNReal) ≠ ⊤)
  refine dense.induction_on (p := fun y => W (multiplier ν g y) = Φ g (W y)) f
    (isClosed_eq (W.continuous.comp (multiplier ν g).continuous) ((Φ g).continuous.comp W.continuous)) ?_
  intro h
  change W (multiplier ν g (ContinuousMap.toLp 2 ν ℂ h)) = Φ g (W (Q h))
  rw [multiplier_toLp, allTests h]
  exact (allTests (g*h)).trans (congrArg (fun A : Op => A x) (map_mul Φ g h))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
