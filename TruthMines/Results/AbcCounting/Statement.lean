module

public import TruthMines.Core.NumberTheory.AbcCounting.SignedTriples
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card

/-!
# Statements for Sharp Exponents of `abc` Triple Counts

Defines Mazur's `Powered` predicate and `poweredTriples`, and states the two-sided
exponent theorems for Mazur's counting question (`mazur_count`, `powered_count`),
product-radical boxes (`power_count`), and `abc`-hits at `r = 1` (`abc_hits`).
-/

@[expose] public noncomputable section

open Filter Real
  TruthMines.Core.NumberTheory
  TruthMines.Core.NumberTheory.AbcCounting

namespace TruthMines.Results.AbcCounting

def Powered (a : ℝ) (x : ℤ) : Prop :=
  x ≠ 0 ∧ a * log (ABC.radical x.natAbs) ≤ log x.natAbs

def poweredTriples (a b c X : ℝ) : Set Signed :=
  {u | Primitive u ∧ (peak u : ℝ) < X ∧
    Powered a u.1 ∧ Powered b u.2.1 ∧ Powered c u.2.2}

/-! ## Claims -/

/-- Mazur's counting question in the notation of Kane's Conjecture 2. -/
def Claim.mazur_count : Prop :=
  ∀ {a b c ε : ℝ},
    0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
    0 < c → c ≤ 1 → 1 < a + b + c → 0 < ε →
    ∀ᶠ X : ℝ in atTop, X ^ (a + b + c - 1 - ε) < ((mazur a b c X).ncard : ℝ) ∧
      ((mazur a b c X).ncard : ℝ) < X ^ (a + b + c - 1 + ε)

/-- Mazur's original power parameters and strict height cutoff. -/
def Claim.powered_count : Prop :=
  ∀ {a b c ε : ℝ}, 1 ≤ a → 1 ≤ b → 1 ≤ c →
    1 < a⁻¹ + b⁻¹ + c⁻¹ → 0 < ε →
    ∀ᶠ X : ℝ in atTop, X ^ (a⁻¹ + b⁻¹ + c⁻¹ - 1 - ε) < ((poweredTriples a b c X).ncard : ℝ) ∧
      ((poweredTriples a b c X).ncard : ℝ) < X ^ (a⁻¹ + b⁻¹ + c⁻¹ - 1 + ε)

/-- For `r > 1`, the exponent is `min(r - 1, 2)`. -/
def Claim.power_count : Prop :=
  ∀ {r ε : ℝ}, 1 < r → 0 < ε →
    ∀ᶠ X : ℝ in atTop, X ^ (min r 3 - 1 - ε) < ((box r X).ncard : ℝ) ∧
      ((box r X).ncard : ℝ) < X ^ (min r 3 - 1 + ε)

/-- At `r = 1` the number of hits grows faster than any power of `log X`
and slower than every positive power of `X`. -/
def Claim.abc_hits : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ X : ℝ in atTop, exp (6.78078 * (√(log X) / log (log X))) < ((box 1 X).ncard : ℝ) ∧
      ((box 1 X).ncard : ℝ) < X ^ ε

end TruthMines.Results.AbcCounting
