/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Fourier synthesis in a Banach representation

A Schwartz family of actual vectors can be Fourier-synthesized with
column translations. At a row whose evaluation transforms by its
additive character, inversion recovers exactly the family at that row.
The assertion is vector-valued, so it also preserves simultaneous
tests in all remaining adelic variables.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped FourierTransform ComplexInnerProductSpace SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {V E Y : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable (ρ : V→(E→L[ℂ] E))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace E] in
private theorem continuous_isometric_evaluation
    (hρ : ∀ x : E, Continuous fun u=>ρ u x)
    (hnorm : ∀ u x, ‖ρ u x‖=‖x‖)
    {f : V→E} (hf : Continuous f) :
    Continuous fun u=>ρ u (f u) := by
  apply continuous_iff_continuousAt.mpr
  intro u₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hdist (u : V) (x y : E) : dist (ρ u x) (ρ u y) = dist x y := by
    simp only [dist_eq_norm,←map_sub,hnorm]
  filter_upwards [Metric.tendsto_nhds.mp (hf.continuousAt (x:=u₀)) (ε/2) (by positivity),
    Metric.tendsto_nhds.mp ((hρ (f u₀)).continuousAt (x:=u₀)) (ε/2) (by positivity)]
    with u h₁ h₂
  calc
    dist (ρ u (f u)) (ρ u₀ (f u₀)) ≤
        dist (ρ u (f u)) (ρ u (f u₀)) + dist (ρ u (f u₀)) (ρ u₀ (f u₀)) :=
      dist_triangle _ _ _
    _ = dist (f u) (f u₀) + dist (ρ u (f u₀)) (ρ u₀ (f u₀)) := by rw [hdist]
    _ < ε := by linarith

/-- Superpose all actual column translates with the Fourier transform
of a vector-valued Schwartz family. -/
def rowFourierSynthesis (w : 𝓢(V,E)) : E :=
  ∫ u, ρ u ((𝓕 w) u)

omit [CompleteSpace E] in
theorem integrable_rowFourierSynthesis
    (hρ : ∀ x : E, Continuous fun u=>ρ u x)
    (hnorm : ∀ u x, ‖ρ u x‖=‖x‖) (w : 𝓢(V,E)) :
    Integrable (fun u=>ρ u ((𝓕 w) u)) := by
  exact (𝓕 w).integrable.mono
    (continuous_isometric_evaluation ρ hρ hnorm (𝓕 w).continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u=>(hnorm u _).le)

/-- Exact Fourier synthesis at every row. The character convention is
that of the inverse transform with Euclidean self-dual Haar measure.
No condition on injectivity of the bounded linear evaluation is needed. -/
theorem rowFourierSynthesis_evaluate
    (hρ : ∀ x : E, Continuous fun u=>ρ u x)
    (hnorm : ∀ u x, ‖ρ u x‖=‖x‖)
    (L : E→L[ℂ] Y) (y : V)
    (hL : ∀ u x, L (ρ u x) =
      Complex.exp (↑(2 * Real.pi * inner ℝ u y) * Complex.I) • L x)
    (w : 𝓢(V,E)) :
    L (rowFourierSynthesis ρ w) = L (w y) := by
  have hi := integrable_rowFourierSynthesis ρ hρ hnorm w
  have hi₁ : Integrable (fun u=>Complex.exp (↑(2 * Real.pi * inner ℝ u y) *
      Complex.I) • (𝓕 w) u) := by
    have hnorm' (u : V) :
        ‖Complex.exp (↑(2 * Real.pi * inner ℝ u y) * Complex.I)‖=1 := by
      rw [Complex.norm_exp]
      simp
    have hFw : Integrable (fun u : V=>(𝓕 w : 𝓢(V,E)) u) := (𝓕 w).integrable
    apply hFw.mono
    · have hp : Continuous (fun u : V=>Complex.exp
          (↑(2 * Real.pi * inner ℝ u y) * Complex.I)) := by
        fun_prop
      exact (hp.smul (𝓕 w).continuous).aestronglyMeasurable
    · exact Eventually.of_forall fun u=>by rw [norm_smul,hnorm',one_mul]
  calc
    _ = ∫ u, L (ρ u ((𝓕 w) u)) := (L.integral_comp_comm hi).symm
    _ = ∫ u, L (Complex.exp (↑(2 * Real.pi * inner ℝ u y) * Complex.I) • (𝓕 w) u) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun u=>by
        change L (ρ u ((𝓕 w) u)) = L (Complex.exp
          (↑(2 * Real.pi * inner ℝ u y) * Complex.I) • (𝓕 w) u)
        rw [hL,map_smul]
    _ = L (∫ u, Complex.exp (↑(2 * Real.pi * inner ℝ u y) * Complex.I) • (𝓕 w) u) :=
      L.integral_comp_comm hi₁
    _ = L ((𝓕⁻ (𝓕 w)) y) := by rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
    _ = L (w y) := by rw [FourierTransform.fourierInv_fourier_eq]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
