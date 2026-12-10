import TruthMines.Frontier
import TruthMines.NumberFieldSubexponentialAbc.SubexponentialBound

/-!
# Named Questions and Frontier for the Sub-Exponential `abc` Inequality over Number Fields

For an arbitrary algebraic number field `K` (`[Field K] [NumberField K]`), let `h_K(x)` denote the
absolute logarithmic Weil height `absoluteLogHeight x` and `rad_K(x)` denote the normalized
logarithmic radical `logarithmicRadical x` (the sum of log norms of primes where
`v x ≠ 1` or `v (1 - x) ≠ 1`, divided by `[K : ℚ]`).

The standing published unconditional bounds over general number fields `K` (Győry–Yu 2006;
Győry 2008, 2022) are exponential in `rad_K(x)`: `log⁺ h_K(x) ≪_K rad_K(x)`. Over `ℚ`, Zhang
(Nov 2026) and Pasten (Dec 2026) proved unconditional sub-exponential bounds.

This module registers our formally verified unconditional sub-exponential `abc` bounds over every
number field `K` (with zero hypotheses on class number or unit rank):

* `NumberFieldAbcSubexponentialQuantitative`:
  `Real.posLog (absoluteLogHeight x) ≤ C_K * (W * Real.log (Real.log W) / Real.log W)`
  for `W = max (logarithmicRadical x) 16`.
* `NumberFieldAbcSubexponential`:
  `∀ ε > 0, ∃ C > 0, ∀ x : K, x ≠ 0 → x ≠ 1 → absoluteLogHeight x ≤ C * Real.exp (ε * logarithmicRadical x)`.
* `NumberFieldAbcTripleSubexponential`:
  homogeneous `a + b = c` (`a, b, c ∈ K \ {0}`) projective height bound.

together with the remaining open tightenings for `#frontier`:

* `NumberFieldAbcLogDenominatorQuestion`: dropping the `Real.log (Real.log W)` numerator factor to
  `Real.posLog (absoluteLogHeight x) ≤ C_K * (W / Real.log W)`.
* `NumberFieldAbcConjecture`: the linear number-field `abc` conjecture
  `absoluteLogHeight x ≤ (1 + ε) * logarithmicRadical x + C`.
-/

set_option autoImplicit false

namespace TruthMines.NumberFieldSubexponentialAbc

/-! ## Settled questions -/

/-- **Quantitative Unconditional Sub-Exponential `abc` Bound over Arbitrary Number Fields**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`), there exists `C_K > 0`
such that for all `x ∈ K \ {0, 1}` with `W = max (logarithmicRadical x) 16`,
`Real.posLog (absoluteLogHeight x) ≤ C_K * (W * Real.log (Real.log W) / Real.log W)`. -/
@[open_question, search_keys "abc inequality" "number field" "subexponential" "Gyory Yu 2006" "logarithmicRadical"]
def NumberFieldAbcSubexponentialQuantitative : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        let W := max (logarithmicRadical x) 16
        Real.posLog (absoluteLogHeight x) ≤
          C_K * (W * Real.log (Real.log W) / Real.log W)

/-- Proof of `NumberFieldAbcSubexponentialQuantitative` from
`number_field_abc_subexponential_quantitative`. -/
theorem numberFieldAbcSubexponentialQuantitative_proved :
    NumberFieldAbcSubexponentialQuantitative :=
  fun K _ _ => number_field_abc_subexponential_quantitative K

/-- **`ε`-Sub-Exponential `abc` Bound over Arbitrary Algebraic Number Fields**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and every `ε > 0`,
there exists `C > 0` such that for all `x ∈ K \ {0, 1}`,
`absoluteLogHeight x ≤ C * Real.exp (ε * logarithmicRadical x)`. -/
@[open_question, search_keys "abc inequality" "number field" "subexponential" "absoluteLogHeight" "exp"]
def NumberFieldAbcSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ x : K, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤ C * Real.exp (ε * logarithmicRadical x)

/-- Proof of `NumberFieldAbcSubexponential` from `number_field_abc_subexponential`. -/
theorem numberFieldAbcSubexponential_proved :
    NumberFieldAbcSubexponential :=
  fun K _ _ => number_field_abc_subexponential K

/-- **Homogeneous Triple Sub-Exponential `abc` Bound over Arbitrary Number Fields**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and every `ε > 0`,
there exists `C > 0` such that for all `a, b, c ∈ K \ {0}` with `a + b = c`,
`Height.logHeight ![a, b, c] / (Module.finrank ℚ K : ℝ) ≤ C * Real.exp (ε * logarithmicRadical (a / c))`. -/
@[open_question, search_keys "abc conjecture" "number field" "a + b = c" "subexponential" "logHeight"]
def NumberFieldAbcTripleSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (a b c : K), a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
          Height.logHeight ![a, b, c] / (Module.finrank ℚ K : ℝ) ≤
            C * Real.exp (ε * logarithmicRadical (a / c))

/-- Proof of `NumberFieldAbcTripleSubexponential` from
`number_field_abc_triple_subexponential`. -/
theorem numberFieldAbcTripleSubexponential_proved :
    NumberFieldAbcTripleSubexponential :=
  fun K _ _ => number_field_abc_triple_subexponential K

/-! ## Open next questions in the vein -/

/-- **Pure `W / log W` Sub-Exponential `abc` Bound over Arbitrary Number Fields**:
Does every algebraic number field `K : Type` (`[Field K] [NumberField K]`) admit `C_K > 0` such
that for all `x ∈ K \ {0, 1}` with `W = max (logarithmicRadical x) 16`,
`Real.posLog (absoluteLogHeight x) ≤ C_K * (W / Real.log W)` (removing the `log log W` factor)? -/
@[open_question, search_keys "abc inequality" "number field" "log R / log log R" "Pasten 2026" "Zhang 2026"]
def NumberFieldAbcLogDenominatorQuestion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        let W := max (logarithmicRadical x) 16
        Real.posLog (absoluteLogHeight x) ≤ C_K * (W / Real.log W)

/-- **Linear `abc` Conjecture over Algebraic Number Fields (Oesterlé–Masser–Vojta)**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and every `ε > 0`,
does there exist `C > 0` such that for all `x ∈ K \ {0, 1}`,
`absoluteLogHeight x ≤ (1 + ε) * logarithmicRadical x + C`? -/
@[open_question, search_keys "abc conjecture" "number field" "Oesterle Masser" "Vojta"]
def NumberFieldAbcConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ x : K, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤ (1 + ε) * logarithmicRadical x + C

end TruthMines.NumberFieldSubexponentialAbc
