module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Green's autoconvolution problem

We center and rescale the interval to `[-1, 1]` and compare the p-th powers of
the norms. The gap between the unrestricted and reflection-symmetric problems
is unchanged in sign by either convention.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace TruthMines.Autoconvolution

/-- A probability density on the interval, extended by zero to the line. -/
def Density (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, 1 < |x| → f x = 0) ∧ (∫ x, f x) = 1

/-- Real convolution with respect to Lebesgue measure. -/
def conv (f g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f y * g (x - y)

/-- Autoconvolution on the real line with respect to Lebesgue measure. -/
def selfConv (f : ℝ → ℝ) := conv f f

/-- The p-th power of the norm, used only with its integrability condition. -/
def energy (p : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x, selfConv f x ^ p

end TruthMines.Autoconvolution
