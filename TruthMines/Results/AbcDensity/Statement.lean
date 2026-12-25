module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.Core.NumberTheory.AbcCounting.SignedTriples

/-!
# Statements for Secondary Terms in Counts of `abc` Triples

Declares the secondary-exponent lower bounds (`Claim.mazur_lower`, `Claim.product_lower`) and
sharp limiting constants (`Claim.mazur_limit`, `Claim.product_limit`).
-/

@[expose] public section

open Filter Real TruthMines.Core.NumberTheory.AbcCounting
open scoped Topology

noncomputable section

namespace TruthMines.Results.AbcDensity

def exponent (a b c : ℝ) :=
  2 * (√(2 * (1 - a)) + √(2 * (1 - b)) + √(2 * (1 - c)))

/-! ## Claims -/

/-- Kane's count of primitive signed triples, for every fixed positive
`D = a + b + c - 1`. The secondary exponent can approach
`2√2 (√(1 - a) + √(1 - b) + √(1 - c))` from below. -/
def Claim.mazur_lower : Prop :=
  ∀ {a b c r : ℝ}, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
    0 < c → c ≤ 1 → 1 < a + b + c → r < exponent a b c →
    ∀ᶠ X : ℝ in atTop, X ^ (a + b + c - 1) * exp (r * √(log X / log (log X))) <
      ((mazur a b c X).ncard : ℝ)

/-- Count by the strict inequality `rad(abc) < c^t`. The secondary
exponent can approach `2√(6(3 - t))` for every fixed `1 < t ≤ 3`. -/
def Claim.product_lower : Prop :=
  ∀ {r t : ℝ}, 1 < t → t ≤ 3 → r < 2 * √(6 * (3 - t)) →
    ∀ᶠ X : ℝ in atTop, X ^ (t - 1) * exp (r * √(log X / log (log X))) <
      ((box t X).ncard : ℝ)

/-- Sharp secondary term in Kane's individual-radical formulation. -/
def Claim.mazur_limit : Prop :=
  ∀ {a b c : ℝ}, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
    0 < c → c ≤ 1 → 2 ≤ a + b + c →
    Tendsto (fun X : ℝ => log (((mazur a b c X).ncard : ℝ) / X ^ (a + b + c - 1)) /
      √(log X / log (log X))) atTop
      (𝓝 (2 * (√(2 * (1 - a)) + √(2 * (1 - b)) + √(2 * (1 - c)))))

/-- Sharp secondary term for positive primitive triples with
`rad(abc)` strictly less than `c^t`. -/
def Claim.product_limit : Prop :=
  ∀ {t : ℝ}, 2 ≤ t → t ≤ 3 →
    Tendsto (fun X : ℝ => log (((box t X).ncard : ℝ) / X ^ (t - 1)) /
      √(log X / log (log X))) atTop (𝓝 (2 * √(6 * (3 - t))))

end TruthMines.Results.AbcDensity
