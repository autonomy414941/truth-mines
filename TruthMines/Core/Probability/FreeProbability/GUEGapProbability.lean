/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUEHermiteKernel
public import TruthMines.Core.Probability.PointProcess.ProjectionGap

/-! # GUE finite-rank gap probabilities for arbitrary Borel sets -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Complex
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.ProjectionKernel

/-- The probability that no actual GUE eigenvalue lies in a Borel set
is the finite determinant of the Hermite Gram matrix on its complement. -/
theorem gueEigenvalueLaw_gap (N : ℕ) [NeZero N] {A : Set ℝ} (hA : MeasurableSet A) :
    ((gueEigenvalueLaw N) (gapSet (r:=N) A)).toReal=
      (Matrix.of fun i j : Fin N=>∫ x in Aᶜ,normalizedHermite i.val x*normalizedHermite j.val x
        ∂standardNormal).det.re := by
  rw [gueEigenvalueLaw_eq_projection,law_gap (gueFeatures N) gueFeatures_pair_integrable hA]
  simp only [gueFeatures,normalizedHermite_star]

end TruthMines.Core.Probability.GaussianSpectral
