module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import TruthMines.Core.Automata.Basic

/-!
# Definitions and Claims for Reset-Threshold Bounds of Regular Synchronizing Automata

Defines Rystsov's regular automata predicates (`IsRegularCollection`, `IsRegularWithBound`,
`IsRegular`), the Černý witness `cernyAutomaton`, the dual-complement rank lower bound
`dualRankLower`, and all nine headline claims.
-/

open scoped BigOperators
open TruthMines.Core.Automata

@[expose] public section

namespace TruthMines.Results.RegularAutomataReset

/-- `W` is a regular collection of words of multiplicity `m ≥ 1` for `A` if for every ordered
pair of states `(p, r)` there are exactly `m` words in `W` sending `p` to `r`. -/
def IsRegularCollection {Q α : Type*} [DecidableEq Q]
    (A : Automaton Q α) (W : Finset (List α)) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ p r : Q, (W.filter (fun w => A.eval p w = r)).card = m

/-- `A` admits a regular word collection whose words all have length at most `ℓ`. -/
def IsRegularWithBound {Q α : Type*} [DecidableEq Q]
    (A : Automaton Q α) (ℓ : ℕ) : Prop :=
  ∃ (W : Finset (List α)) (m : ℕ),
    (∀ w ∈ W, w.length ≤ ℓ) ∧ IsRegularCollection A W m

/-- An automaton `A` is *regular* (Rystsov 1995; Volkov `arXiv:2508.15655`, Entry D4) if there
exists a finite set of words `W` containing the empty word, all of length strictly less than
`|Q|`, and an integer `m ≥ 1` such that for any `p, r ∈ Q` there are exactly `m` words in `W`
sending `p` to `r`. -/
def IsRegular {Q α : Type*} [DecidableEq Q] [Fintype Q] (A : Automaton Q α) : Prop :=
  ∃ (W : Finset (List α)) (m : ℕ),
    ([] : List α) ∈ W ∧
    (∀ w ∈ W, w.length < Fintype.card Q) ∧
    1 ≤ m ∧
    ∀ p r : Q, (W.filter (fun w => A.eval p w = r)).card = m

/-- The `n`-state Černý automaton (`n ≥ 2`): `false` merges `0 ↦ 1` while fixing all other states,
and `true` shifts `q ↦ (q + 1) mod n`. -/
def cernyAutomaton (n : ℕ) (hn : 2 ≤ n) : Automaton (Fin n) Bool where
  step q b :=
    match b with
    | false => if q.val = 0 then ⟨1, by omega⟩ else q
    | true => ⟨(q.val + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Dual-complement preimage rank lower bound `max(⌈n / k⌉, ⌈n / (n - k)⌉)`. -/
def dualRankLower (n k : ℕ) : ℕ :=
  max ((n + k - 1) / k) ((n + (n - k) - 1) / (n - k))

/-- Parameterized discrete reset-threshold bound for automata with a regular word collection
of maximum word length `ℓ`. -/
def Claim.resetThreshold_le_of_isRegularWithBound.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {A : Automaton Q α} {ℓ : ℕ},
    IsRegularWithBound A ℓ → A.IsSynchronizing →
    A.resetThreshold ≤
      1 + ∑ k ∈ Finset.Ico 2 (Fintype.card Q),
            (Fintype.card Q + 1 + ℓ - dualRankLower (Fintype.card Q) k)

/-- Discrete reset-threshold bound for regular synchronizing automata (Volkov Entry D4). -/
def Claim.regular_resetThreshold_le_sum.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {A : Automaton Q α},
    IsRegular A → A.IsSynchronizing →
    A.resetThreshold ≤
      1 + ∑ k ∈ Finset.Ico 2 (Fintype.card Q),
            (2 * Fintype.card Q - dualRankLower (Fintype.card Q) k)

/-- Harmonic upper bound on the reset threshold of regular synchronizing automata (`n ≥ 2`). -/
def Claim.regular_resetThreshold_le_harmonic.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    {A : Automaton Q α},
    2 ≤ Fintype.card Q → IsRegular A → A.IsSynchronizing →
    (A.resetThreshold : ℚ) ≤
      2 * (Fintype.card Q : ℚ) ^ 2 -
        2 * (Fintype.card Q : ℚ) * harmonic (Fintype.card Q / 2) -
        3 * (Fintype.card Q : ℚ) + 3

/-- Logarithmic upper bound on the reset threshold of regular synchronizing automata (`n ≥ 2`). -/
def Claim.regular_resetThreshold_le_log.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    {A : Automaton Q α},
    2 ≤ Fintype.card Q → IsRegular A → A.IsSynchronizing →
    (A.resetThreshold : ℝ) ≤
      2 * (Fintype.card Q : ℝ) ^ 2 -
        2 * (Fintype.card Q : ℝ) * Real.log (((Fintype.card Q / 2 : ℕ) : ℝ) + 1) -
        3 * (Fintype.card Q : ℝ) + 3

/-- Floor-free strict logarithmic upper bound (`n ≥ 2`). -/
def Claim.regular_resetThreshold_lt_log_half.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    {A : Automaton Q α},
    2 ≤ Fintype.card Q → IsRegular A → A.IsSynchronizing →
    (A.resetThreshold : ℝ) <
      2 * (Fintype.card Q : ℝ) ^ 2 -
        2 * (Fintype.card Q : ℝ) * Real.log ((Fintype.card Q : ℝ) / 2) -
        3 * (Fintype.card Q : ℝ) + 3

/-- Strict global improvement over Rystsov (1995) (`2(n - 1)^2`) for every `n ≥ 2`. -/
def Claim.regular_resetThreshold_lt_rystsov.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    {A : Automaton Q α},
    2 ≤ Fintype.card Q → IsRegular A → A.IsSynchronizing →
    A.resetThreshold < 2 * (Fintype.card Q - 1) ^ 2

/-- Strict improvement over Rystsov's unsimplified bound `1 + (n - 2)(2n - 2)` for `n ≥ 3`. -/
def Claim.regular_resetThreshold_lt_rystsov_refined.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    {A : Automaton Q α},
    3 ≤ Fintype.card Q → IsRegular A → A.IsSynchronizing →
    A.resetThreshold < 1 + (Fintype.card Q - 2) * (2 * Fintype.card Q - 2)

/-- Exact Černý bound for small regular automata (`|Q| ≤ 3`). -/
def Claim.regular_resetThreshold_le_cerny_of_card_le_three.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {A : Automaton Q α},
    Fintype.card Q ≤ 3 → IsRegular A → A.IsSynchronizing →
    A.resetThreshold ≤ (Fintype.card Q - 1) ^ 2

/-- For every `n ≥ 2`, the `n`-state Černý automaton is regular and synchronizing. -/
def Claim.cernyAutomaton_isRegular_and_isSynchronizing : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
    IsRegular (cernyAutomaton n hn) ∧ (cernyAutomaton n hn).IsSynchronizing

end TruthMines.Results.RegularAutomataReset
