module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits.AbcRadical

set_option autoImplicit false

/-!
# Statements: Sub-Exponential `abc` Inequality over Number Fields

Public definitions and claim statements for `TruthMines.Results.NumberFieldSubexponentialAbc`.
-/

@[expose] public section

open TruthMines.Core.NumberTheory (logarithmicRadical)

namespace TruthMines.Results.NumberFieldSubexponentialAbc.Claim

open TruthMines.Core
open TruthMines.Core.NumberTheory

/-- **Quantitative Unconditional Sub-Exponential `abc` Bound over Arbitrary Number Fields**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`), there exists `C_K > 0`
such that for all `x ∈ K \ {0, 1}` with `W = max (logarithmicRadical x) 16`,
`Real.posLog (absoluteLogHeight x) ≤ C_K * (W * Real.log (Real.log W) / Real.log W)`. -/
def numberFieldAbcSubexponentialQuantitative : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        let W := max (logarithmicRadical x) 16
        Real.posLog (absoluteLogHeight x) ≤
          C_K * (W * Real.log (Real.log W) / Real.log W)

/-- **`ε`-Sub-Exponential `abc` Bound over Arbitrary Algebraic Number Fields**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and every `ε > 0`,
there exists `C > 0` such that for all `x ∈ K \ {0, 1}`,
`absoluteLogHeight x ≤ C * Real.exp (ε * logarithmicRadical x)`. -/
def numberFieldAbcSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ x : K, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤ C * Real.exp (ε * logarithmicRadical x)

/-- **Homogeneous Triple Sub-Exponential `abc` Bound over Arbitrary Number Fields**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and every `ε > 0`,
there exists `C > 0` such that for all `a, b, c ∈ K \ {0}` with `a + b = c`,
`Height.logHeight ![a, b, c] / (Module.finrank ℚ K : ℝ) ≤ C * Real.exp (ε * logarithmicRadical (a / c))`. -/
def numberFieldAbcTripleSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (a b c : K), a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
          Height.logHeight ![a, b, c] / (Module.finrank ℚ K : ℝ) ≤
            C * Real.exp (ε * logarithmicRadical (a / c))

end TruthMines.Results.NumberFieldSubexponentialAbc.Claim
