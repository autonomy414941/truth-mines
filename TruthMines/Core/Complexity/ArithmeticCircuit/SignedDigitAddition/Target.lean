module

public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Parhami's carry-free addition of supplied signed-digit words

A radix-r digit is an integer from -a to b, inclusive. In the first
digit stage the supplied position sum p is split into a transfer and
its remainder, using p alone. In the second stage either extreme of
the allowed incoming transfer interval must be absorbed without a
further transfer. The applicability theorem concerns this particular
published two-stage rule, not other possible algorithms.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition

/-- Digits are the full integer interval specified by the representation. -/
abbrev Digit (a b : ℤ) := Set.Icc (-a) b

/-- Size of the alphabet minus the radix. -/
def redundancy (r a b : ℤ) : ℤ := a+b+1-r

/-- Applicability at a fixed transfer interval. The outgoing transfer
is a function only of the raw sum of the two supplied digits. -/
def TwoStage (r a b l u : ℤ) (transfer : ℤ → ℤ) : Prop :=
  0≤l ∧ l≤a ∧ 0≤u ∧ u≤b ∧
  ∀ p : ℤ, -2*a≤p → p≤2*b →
    -l≤transfer p ∧ transfer p≤u ∧
    ∀ q : ℤ, -l≤q → q≤u → -a≤p-r*transfer p+q ∧ p-r*transfer p+q≤b

/-- Exact applicability of Algorithm 1 in Parhami (1990), §III,
Theorem 1, on the entire generalized digit alphabet. -/
def ParhamiTwoStage : Prop :=
  ∀ r a b : ℤ, 2≤r → 0≤a → 0≤b → r≤a+b →
    ((∃ (l u : ℤ) (transfer : ℤ → ℤ), TwoStage r a b l u transfer) ↔
      2<r ∧ 2≤redundancy r a b ∧ (a=1 ∨ b=1 → 3≤redundancy r a b))

/-- It suffices, and is necessary, to leave room for both extremes
of the very same incoming transfer interval. -/
theorem absorb_iff {a b l u w : ℤ} (hl : 0≤l) (hu : 0≤u) :
    (∀ q : ℤ, -l≤q → q≤u → -a≤w+q ∧ w+q≤b) ↔
      -a+l≤w ∧ w≤b-u := by
  constructor
  · intro h
    have h₁ := (h (-l) le_rfl (by omega)).1
    have h₂ := (h u (by omega) le_rfl).2
    omega
  · intro h q hq hq'; omega

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
