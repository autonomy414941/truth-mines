module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
public import TruthMines.Core.NumberTheory.Transcendence.Curves.PeriodDefs
public import TruthMines.Results.BetaExpansions.Statement
public import TruthMines.Results.EFunctions.Statement

/-!
# Statements: Superlogarithmic Hamming Distance in Algebraic Bases

Public definitions and claim statements for `TruthMines.Results.BetaDistance`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.BetaExpansions
open Filter Real Finset
open scoped Classical

open TruthMines.Core.Combinatorics.Words

/-- The output of the filter Q on a word. The term indexed by k
samples the digit k steps ahead. -/
def signal (S : Finset ℕ) (q : ℕ → ℤ) (d : ℕ → ℤ) (i : ℕ) :=
  ∑ k ∈ S, q k * d (i+k)

/-- Only the length-N prefixes enter into the distance. -/
def distance (d w : ℕ → ℤ) (N : ℕ) := #{i ∈ range N | d i ≠ w i}

/-- Adjacent unequal pairs wholly inside the first N digits. -/
def changes (d : ℕ → ℤ) (N : ℕ) := #{i ∈ range (N-1) | d i ≠ d (i+1)}

end TruthMines.BetaDistance

namespace TruthMines.Results.BetaDistance.Claim

open TruthMines.BetaDistance TruthMines.BetaExpansions
open TruthMines.Core.NumberTheory.Transcendence TruthMines.Core.Combinatorics.Words
open Filter Real

/-- For every nonzero integer filter Q, every comparison
word with at most Bm distinct factors of each length m has more than
C log N discrepancies against the first N filtered digits, eventually
and uniformly in the word. Take Q = 1 to compare the raw digits. -/
def distance_growth : Prop :=
  ∀ {β x : ℝ} {S : Finset ℕ} {q : ℕ → ℤ},
    IsAlgebraic ℚ β → 1 < β → x ∈ Set.Icc (0 : ℝ) 1 →
    (IsAlgebraic Curves.periodField (x : ℂ) ∨ IsAlgebraic TruthMines.EFunctions.eExtension (x : ℂ)) →
    ¬ HasPeriodicTail (greedy β x) →
    (∃ k ∈ S, q k ≠ 0) → ∀ (B : ℕ) (C : ℝ),
    ∀ᶠ N in atTop, ∀ w, PrefixBound w N B →
      C * log N < (distance (signal S q (greedy β x)) w N : ℝ)

/-- Every nonperiodic expansion covered by the theorem has
superlogarithmically many digit changes. -/
def changes_growth : Prop :=
  ∀ {β x : ℝ},
    IsAlgebraic ℚ β → 1 < β → x ∈ Set.Icc (0 : ℝ) 1 →
    (IsAlgebraic Curves.periodField (x : ℂ) ∨ IsAlgebraic TruthMines.EFunctions.eExtension (x : ℂ)) →
    ¬ HasPeriodicTail (greedy β x) →
    Tendsto (fun N : ℕ => (changes (greedy β x) N : ℝ) / log N) atTop atTop

end TruthMines.Results.BetaDistance.Claim
