module

public import TruthMines.Core.NumberTheory.AbcCounting.PrimeWordCollisions
public import Mathlib.Data.Set.Card

/-!
# Statements for Quantitative Counts of Exceptional `abc` Triples

Defines `window` and `coefficient` and states the scale-uniform and height-band
exponential counting lower bounds with simultaneous logarithmic gain and multiplicity budget.
-/

@[expose] public noncomputable section

open Filter Real UniqueFactorizationMonoid
  TruthMines.Core.NumberTheory.AbcCounting.PrimeWords

namespace TruthMines.Results.AbcSpectrum

abbrev Triple := ℕ × ℕ × ℕ

/-- Triples in a logarithmic height interval with logarithmic gain above `L`. -/
def window (h H L : ℝ) : Set Triple :=
  {t | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ t.1.Coprime t.2.1 ∧
    h < log t.2.2 ∧ log t.2.2 ≤ H ∧
    log (radical (t.1 * t.2.1 * t.2.2) : ℕ) + L < log t.2.2}

/-- The height coefficient of the spherical test after optimizing the scale. -/
def coefficient : ℝ := 0.85172 * exp (-0.89510)

/-! ## Claims -/

/-- At every large enough scale there are exponentially many distinct primitive
triples even after imposing a prescribed exponential gain over the radical. -/
def Claim.scale_count : Prop :=
  ∀ {a d k : ℝ}, coefficient < a → 0 < d → d < 2 → k < 1 →
    ∀ᶠ X in atTop, ∀ {H L U : ℝ}, 0 ≤ L → 0 ≤ U → a * X^2 ≤ H →
      L + U ≤ d * (X/log X) → exp U < ((window (k*X) H L).ncard : ℝ)

/-- For every sufficiently large log height bound `H`, there are more than
`exp U` primitive `abc` triples with `H/2 < log c ≤ H` and logarithmic gain
above `L`, simultaneously for all `L, U ≥ 0` with `L + U ≤ r √H / log H`. -/
def Claim.height_count : Prop :=
  ∀ {r : ℝ}, 0 < r → coefficient * r^2 < 16 →
    ∀ᶠ H in atTop, ∀ {L U : ℝ}, 0 ≤ L → 0 ≤ U → L+U ≤ r * (√H / log H) →
      exp U < ((window (H/2) H L).ncard : ℝ)

end TruthMines.Results.AbcSpectrum
