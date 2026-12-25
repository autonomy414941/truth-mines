module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Statements for Sharp Two-Term Asymptotics for Witsenhausen's Original Scaling

Declares the scalar Gaussian Witsenhausen control problem (`risk`, `loss`,
`cost`, `value`, `spacing`) and the claims `Claim.value_bounds` and
`Claim.optimal_cost_asymptotic`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TruthMines.Results.Witsenhausen

/-- Conditional cost of the second controller when the first outputs `u`. -/
def risk (g : ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((u - g y) ^ 2) ∂gaussianReal u 1

/-- Total conditional cost at source `x`. -/
def loss (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (a * (f x - x) ^ 2) + risk g (f x)

/-- Expected two-stage cost for a source with standard deviation `σ > 0`. -/
def cost (a σ : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, loss a f g x ∂gaussianReal 0 (σ.toNNReal ^ 2)

/-- Infimum over both Borel policies. -/
def value (a σ : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℝ → ℝ) (_ : Measurable f) (g : ℝ → ℝ) (_ : Measurable g), cost a σ f g

/-- Balanced lattice spacing for `s = log (1 / a)`. -/
def spacing (s : ℝ) : ℝ := √(8 * s + 4 * log s)

/-- Two-sided bounds at an arbitrary positive source standard deviation.
The parameter `s` is the logarithm of the inverse first-stage weight. -/
def Claim.value_bounds : Prop :=
  ∀ {σ a s : ℝ}, 0 < σ → 0 < a → 2 ≤ s → s = log (1 / a) →
    ENNReal.ofReal (a * ((2 * s + log s) / 3 - 11 - (spacing s) ^ 3 / (12 * σ))) ≤ value a σ ∧
    value a σ ≤ ENNReal.ofReal (a * ((2 * s + log s) / 3 + 17))

/-- The optimal scalar cost with the usual squared coefficient `k²`.
The additive error after division by `k²` is uniformly bounded, including
along the original curve `σ = 1 / k`. Thus both unbounded terms are sharp. -/
def Claim.optimal_cost_asymptotic : Prop :=
  ∀ {k σ : ℝ}, 0 < k → 1 ≤ k * σ → 1 ≤ log (1 / k) →
    value (k ^ 2) σ ≠ ∞ ∧
    |(value (k ^ 2) σ).toReal / k ^ 2 - (4 * log (1 / k) + log (2 * log (1 / k))) / 3| ≤ 17

end TruthMines.Results.Witsenhausen
