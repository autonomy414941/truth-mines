module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Periodic
public import Mathlib.RingTheory.Algebraic.Basic
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec

/-!
# Statement: Block complexity in real algebraic bases

Specification for greedy β-expansions, superlinear block complexity over curve periods
and algebraic numbers, transcendence of aperiodic automatic greedy expansions,
nonintegral bases, and rational unity expansions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaExpansions

/-- Some suffix has a positive period. -/
def HasPeriodicTail (d : ℕ → ℤ) : Prop :=
  ∃ N P : ℕ, 0 < P ∧ Function.Periodic (fun k : ℕ => d (N + k)) P

/-- Iterates of the β-transformation, including its value at the right endpoint. -/
def state (β x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => Int.fract (β * state β x n)

/-- Greedy Rényi digits. -/
def greedy (β x : ℝ) (i : ℕ) := ⌊β * state β x i⌋

end TruthMines.BetaExpansions

namespace TruthMines.Results.BetaExpansions

open Filter
open TruthMines.Core.Combinatorics.Words
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open TruthMines.BetaExpansions

def Claim.greedy_growth : Prop :=
  ∀ {β x : ℝ}, IsAlgebraic ℚ β → 1 < β → x ∈ Set.Icc (0 : ℝ) 1 →
    IsAlgebraic PeriodComplex (x : ℂ) → ¬ HasPeriodicTail (greedy β x) →
    Tendsto (fun n : ℕ => (words (greedy β x) n : ℝ) / n) atTop atTop

def Claim.algebraic_growth : Prop :=
  ∀ {β x : ℝ}, IsAlgebraic ℚ β → 1 < β → x ∈ Set.Icc (0 : ℝ) 1 →
    IsAlgebraic ℚ x → ¬ HasPeriodicTail (greedy β x) →
    Tendsto (fun n : ℕ => (words (greedy β x) n : ℝ) / n) atTop atTop

def Claim.automatic_transcendence : Prop :=
  ∀ {β x : ℝ} {q : ℕ}, IsAlgebraic ℚ β → 1 < β → x ∈ Set.Icc (0 : ℝ) 1 →
    1 < q → IsAutomatic q (greedy β x) → ¬ HasPeriodicTail (greedy β x) →
    Transcendental PeriodComplex (x : ℂ)

def Claim.unity_growth : Prop :=
  ∀ {β : ℝ}, IsAlgebraic ℚ β → 1 < β → ¬ HasPeriodicTail (greedy β 1) →
    Tendsto (fun n : ℕ => (words (greedy β 1) n : ℝ) / n) atTop atTop

def Claim.automatic_unity : Prop :=
  ∀ {β : ℝ} {q : ℕ}, 1 < β → 1 < q → IsAutomatic q (greedy β 1) →
    ¬ HasPeriodicTail (greedy β 1) → Transcendental ℚ β

def Claim.nonintegral_growth : Prop :=
  ∀ {β x : ℝ}, IsAlgebraic ℚ β → 1 < β → ¬ IsIntegral ℤ β →
    x ∈ Set.Ioc (0 : ℝ) 1 → IsIntegral ℤ x⁻¹ →
    Tendsto (fun n : ℕ => (words (greedy β x) n : ℝ) / n) atTop atTop

def Claim.rational_unity_growth : Prop :=
  ∀ (b : ℚ), 1 < b → b.den ≠ 1 →
    Tendsto (fun n : ℕ => (words (greedy b 1) n : ℝ) / n) atTop atTop

end TruthMines.Results.BetaExpansions
