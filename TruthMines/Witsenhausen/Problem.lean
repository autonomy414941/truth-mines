module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Scalar Gaussian Witsenhausen problem

The first controller, observing the source x, pays a (f(x) − x)² to put the
state at f(x). The second controller observes this state in independent
standard Gaussian noise. We use a for the **squared** coefficient k² in
Grover, Park and Sahai, "The finite-dimensional Witsenhausen counterexample"
(https://arxiv.org/abs/1003.0514). The source parameter σ is a standard
deviation. Extended nonnegative integrals allow all measurable policies,
including those of infinite cost.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TruthMines.Witsenhausen

/-- Conditional cost of the second controller when the first outputs u. -/
def risk (g : ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((u - g y) ^ 2) ∂gaussianReal u 1

/-- Total conditional cost at source x. -/
def loss (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (a * (f x - x) ^ 2) + risk g (f x)

/-- Expected two-stage cost for a source with standard deviation σ > 0. -/
def cost (a σ : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, loss a f g x ∂gaussianReal 0 (σ.toNNReal ^ 2)

/-- Infimum over both Borel policies. -/
def value (a σ : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℝ → ℝ) (_ : Measurable f) (g : ℝ → ℝ) (_ : Measurable g), cost a σ f g

lemma risk_noise {g : ℝ → ℝ} (hg : Measurable g) (u : ℝ) :
    risk g u = ∫⁻ z, ENNReal.ofReal ((u - g (z + u)) ^ 2) ∂gaussianReal 0 1 := by
  have H := gaussianReal_map_add_const (μ := 0) (v := 1) u
  rw [zero_add] at H
  rw [risk, ← H, lintegral_map (by fun_prop) (by fun_prop)]

lemma loss_measurable (a : ℝ) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (loss a f g) := by
  have h : Measurable (risk g) := by
    simp_rw [funext (risk_noise hg)]
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop
  unfold loss
  exact Measurable.add (by fun_prop) (h.comp hf)

lemma normal_integral {p : ℝ → ℝ≥0∞} (hp : Measurable p) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫⁻ x, p x ∂gaussianReal m v) = ∫⁻ x, ENNReal.ofReal (gaussianPDFReal m v x) * p x := by
  rw [gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hp]
  rfl

lemma normal_formula (m x : ℝ) :
    gaussianPDFReal m 1 x = (√(2 * π))⁻¹ * exp (-((x - m)^2) / 2) := by
  simp [gaussianPDFReal]

lemma normal_factor_lower : 1 / 3 ≤ (√(2 * π))⁻¹ := by
  rw [← one_div, one_div_le_one_div (by positivity) (by positivity)]
  exact (sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩)

lemma normal_factor_upper : (√(2 * π))⁻¹ ≤ 1 / 2 := by
  rw [← one_div, one_div_le_one_div (by positivity) (by positivity)]
  exact le_sqrt_of_sq_le (by linarith [pi_gt_three])

end TruthMines.Witsenhausen
