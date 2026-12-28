module

public import TruthMines.Results.KrzyzUniformBound.Statement

/-!
# Open Questions for the Uniform All-n Krzyż Coefficient Bound

The settled eighth-coefficient and uniform all-`n` upper bounds live in `Statement.lean`
and `Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.KrzyzUniformBound

/-- **Krzyż's Conjecture for the Eighth Coefficient (`n = 8`)**:
Does every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1` satisfy
`‖iteratedDeriv 8 f 0 / 8!‖ ≤ 2 / e`? -/
def KrzyzEighthCoefficientConjecture : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
      ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ ≤ 2 / Real.exp 1

/-- **Krzyż Coefficient Bound Conjecture (1968)**:
Does every holomorphic `f : 𝔻 → ℂ` with `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1` satisfy
`‖iteratedDeriv n f 0 / n!‖ ≤ 2 / e` for all `n ≥ 1`? -/
def KrzyzConjecture : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
    ∀ n : ℕ, 1 ≤ n →
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 2 / Real.exp 1

end TruthMines.Results.KrzyzUniformBound
