import TruthMines.Frontier
import TruthMines.ErdosMatchingNearPerfect.ExponentialWindow
import TruthMines.ErdosMatchingNearPerfect.FiveUniform

/-! # Explicit near-perfect clique windows for the Erdős matching conjecture -/

set_option autoImplicit false

namespace TruthMines.ErdosMatchingNearPerfect

/-- For every uniformity `k ≥ 5`, matching threshold `s ≥ k`, and vertex count
`n ≥ k * (s + 1)` satisfying `k * (exp (b / u) - 1) * exp (k^2 / u) ≤ 1` with
`b = n - (k * (s + 1) - 1)` and `u = s - k + 1`, the Erdős matching number
`erdosMatchingNum k n s` equals the core clique size `(k * (s + 1) - 1).choose k`. -/
@[open_question, search_keys "Erdős matching conjecture" "Erdos matching conjecture for almost perfect matchings" "Kolupaev Kupavskii"]
def ErdosMatchingNearPerfectExponential : Prop :=
  ∀ k s n : ℕ,
    5 ≤ k →
    k ≤ s →
    k * (s + 1) ≤ n →
    (k : ℝ) *
      (Real.exp (((n - (k * (s + 1) - 1) : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) - 1) *
      Real.exp (((k ^ 2 : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) ≤ 1 →
    erdosMatchingNum k n s = (k * (s + 1) - 1).choose k

theorem erdosMatchingNearPerfectExponential_proved :
    ErdosMatchingNearPerfectExponential :=
  erdos_matching_near_perfect

/-- Explicit quadratic-threshold near-perfect window for the Erdős matching conjecture:
for all `k ≥ 5`, `s ≥ 2 * k ^ 2 + k - 1`, and `k * (s + 1) ≤ n` with excess
`n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k)`, `erdosMatchingNum k n s` equals
`(k * (s + 1) - 1).choose k`. -/
@[open_question, search_keys "Erdős matching conjecture" "Erdos matching conjecture" "Erdős matching clique side" "almost perfect matchings"]
def ErdosMatchingQuadraticWindow : Prop :=
  ∀ k s n : ℕ,
    5 ≤ k →
    2 * k ^ 2 + k - 1 ≤ s →
    k * (s + 1) ≤ n →
    n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k) →
    erdosMatchingNum k n s = (k * (s + 1) - 1).choose k

theorem erdosMatchingQuadraticWindow_proved :
    ErdosMatchingQuadraticWindow :=
  erdos_matching_quadratic_window

/-- Explicit five-uniform near-perfect window for the Erdős matching conjecture:
for every `s ≥ 138` and `5 * (s + 1) ≤ n ≤ 5 * (s + 1) + (s + 1) / 6`,
`erdosMatchingNum 5 n s = (5 * s + 4).choose 5`. -/
@[open_question, search_keys "Erdős matching conjecture" "five-uniform Erdős matching" "Erdos matching conjecture for almost perfect matchings"]
def ErdosMatchingFiveUniformWindow : Prop :=
  ∀ s n : ℕ,
    138 ≤ s →
    5 * (s + 1) ≤ n →
    n ≤ 5 * (s + 1) + (s + 1) / 6 →
    erdosMatchingNum 5 n s = (5 * s + 4).choose 5

theorem erdosMatchingFiveUniformWindow_proved :
    ErdosMatchingFiveUniformWindow :=
  erdos_matching_five_uniform

end TruthMines.ErdosMatchingNearPerfect
