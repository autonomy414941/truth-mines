module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Compact time moments separate finite measures

The zeroth moment is retained. This remains valid for measures with atoms at zero or one and
does not need a discrete spectrum, an absolute continuity assumption, or a probability norm.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicSpectrum

open MeasureTheory
open scoped Polynomial

private theorem continuous_timeIntegral (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    Continuous fun f : C(unitInterval, ℝ) => ∫ t, f t ∂ν := by
  have he : (fun f : C(unitInterval, ℝ) => ∫ t, f t ∂ν) =
      (fun g : Lp ℝ 1 ν => ∫ t, g t ∂ν) ∘ (ContinuousMap.toLp 1 ν ℝ) := by
    funext f
    exact (integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) ν (𝕜 := ℝ) f)).symm
  rw [he]
  exact continuous_integral.comp (ContinuousMap.toLp 1 ν ℝ).continuous

private theorem integrable_timePolynomial (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (p : ℝ[X]) : Integrable (fun t : unitInterval => p.eval t.val) ν :=
  (p.toContinuousMapOn _).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem polynomial_moment_eq {μ ν : Measure unitInterval}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ t, (t : ℝ)^n ∂μ = ∫ t, (t : ℝ)^n ∂ν) (p : ℝ[X]) :
    ∫ t : unitInterval, p.eval t.val ∂μ = ∫ t : unitInterval, p.eval t.val ∂ν := by
  induction p using Polynomial.induction_on' with
  | add P Q hP hQ =>
      simp only [Polynomial.eval_add]
      rw [integral_add (integrable_timePolynomial μ P) (integrable_timePolynomial μ Q),
        integral_add (integrable_timePolynomial ν P) (integrable_timePolynomial ν Q), hP, hQ]
  | monomial n a =>
      simp only [Polynomial.eval_monomial]
      rw [integral_const_mul, integral_const_mul, h n]

/-- Two finite positive Borel measures on the closed unit interval agree if all of their
moments agree. Stone–Weierstrass here is the compact *real* interval theorem. -/
theorem measure_eq_of_moments {μ ν : Measure unitInterval}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ t, (t : ℝ)^n ∂μ = ∫ t, (t : ℝ)^n ∂ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hpolys : (polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set C(unitInterval, ℝ)) ⊆
      {g : C(unitInterval, ℝ) | ∫ t, g t ∂μ = ∫ t, g t ∂ν} := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    exact polynomial_moment_eq h p
  exact (closure_minimal hpolys (isClosed_eq (continuous_timeIntegral μ)
    (continuous_timeIntegral ν))) (continuousMap_mem_polynomialFunctions_closure 0 1 f.toContinuousMap)

/-- The positive vector measure is the unique finite measure giving all transfer moments. -/
theorem vectorMeasure_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (x : H)
    (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ t, (t : ℝ)^n ∂ν = (inner ℂ x ((T^n) x)).re) :
    ν = vectorMeasure T hT hn x :=
  measure_eq_of_moments fun n => (h n).trans (moment_vectorMeasure T hT hn x n).symm

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicSpectrum
