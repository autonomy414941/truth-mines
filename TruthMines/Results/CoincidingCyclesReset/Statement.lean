module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Iterate
public import TruthMines.Core.Automata.Basic

/-!
# Statements for Synchronizing Automata with Coinciding Cycles

Formal specification of Volkov's Class D5 (automata with coinciding cycles, `arXiv:2508.15655`,
Item D5; Ruszil, DLT 2023) and the improved quadratic reset-threshold and pair-routing bounds.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.CoincidingCyclesReset

section CycleModel

variable {Q α : Type*} (A : Automaton Q α)

/-- Single-letter iteration `(q ↦ A.step q a)^[k] q₀`. -/
def iterStep (a : α) (k : ℕ) (q : Q) : Q :=
  (fun x => A.step x a)^[k] q

/-- A word uses only letters from `Γ`. -/
def WordIn (Γ : Set α) (w : List α) : Prop :=
  ∀ c ∈ w, c ∈ Γ

/-- Contiguous arc `{q₀, q₀ · a, …, q₀ · a^{k - 1}}` of length `k` along `a`. -/
def cycleArc [DecidableEq Q] (a : α) (q₀ : Q) (k : ℕ) : Finset Q :=
  (Finset.range k).image (fun i => iterStep A a i q₀)

/-- The moved set `S_a = {q ∈ Q | A.step q a ≠ q}` of letter `a`. -/
def movedSet [Fintype Q] [DecidableEq Q] (a : α) : Finset Q :=
  Finset.univ.filter (fun q => A.step q a ≠ q)

/-- `a` acts as a single cyclic permutation on its non-singleton moved set `movedSet A a`
and fixes all states outside `movedSet A a`. -/
def IsSingleCycle [Fintype Q] [DecidableEq Q] (a : α) : Prop :=
  2 ≤ (movedSet A a).card ∧
  ∃ q₀ ∈ movedSet A a,
    cycleArc A a q₀ (movedSet A a).card = movedSet A a ∧
    iterStep A a (movedSet A a).card q₀ = q₀

/-- An automaton with coinciding cycles (`Volkov, arXiv:2508.15655, Item D5`):
1. Every `a ∈ Γ` acts as a cyclic permutation on a non-singleton subset `S_a = movedSet A a`
   and fixes all states in `Q \ S_a`.
2. Whenever `a, b ∈ Γ` have `k = |S_a ∩ S_b| > 0`, `S_a ∩ S_b` is a contiguous arc of length `k`
   along `a` and a contiguous arc of length `k` along `b`.
3. The subautomaton `⟨Q, Γ⟩` is strongly connected. -/
structure HasCoincidingCycles [Fintype Q] [DecidableEq Q] (Γ : Set α) : Prop where
  singleCycle : ∀ a ∈ Γ, IsSingleCycle A a
  coincide :
    ∀ a ∈ Γ, ∀ b ∈ Γ,
      0 < (movedSet A a ∩ movedSet A b).card →
        (∃ qa ∈ movedSet A a ∩ movedSet A b,
          movedSet A a ∩ movedSet A b =
            cycleArc A a qa (movedSet A a ∩ movedSet A b).card) ∧
        (∃ qb ∈ movedSet A a ∩ movedSet A b,
          movedSet A a ∩ movedSet A b =
            cycleArc A b qb (movedSet A a ∩ movedSet A b).card)
  stronglyConnected :
    ∀ src dst : Q, ∃ w : List α, WordIn Γ w ∧ A.eval src w = dst

end CycleModel

/-- Explicit 3-letter synchronizing automaton on `Fin n` (`n ≥ 3`) with proper coinciding cycles
`0 = (0 1)` and `1 = (1 2 … n - 1)` sharing `{1}`, and singular letter `2` mapping `1 ↦ 0` while
fixing `Fin n \ {1}`. -/
def twoCycleWitnessAutomaton (n : ℕ) (hn : 3 ≤ n) : Automaton (Fin n) (Fin 3) where
  step q a :=
    if a.val = 0 then
      if q.val = 0 then ⟨1, by omega⟩
      else if q.val = 1 then ⟨0, by omega⟩
      else q
    else if a.val = 1 then
      if q.val = 0 then q
      else if hLt : q.val + 1 < n then ⟨q.val + 1, hLt⟩
      else ⟨1, by omega⟩
    else
      if q.val = 1 then ⟨0, by omega⟩ else q

/-! ## Claims -/

/-- Leading-coefficient-two quadratic reset-threshold bound `rt(A) ≤ 2n² - 5n + 3` (`n ≥ 2`). -/
def Claim.coinciding_cycles_reset_threshold_coefficient_two : Prop :=
  ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α) {Γ : Set α},
    HasCoincidingCycles A Γ → A.IsSynchronizing → 2 ≤ Fintype.card Q →
    A.resetThreshold ≤ 2 * (Fintype.card Q) ^ 2 + 3 - 5 * Fintype.card Q

/-- Unordered-pair routing bound `4n - 9` for proper coinciding cycles (`n ≥ 3`). -/
def Claim.exists_pair_routing_word : Prop :=
  ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α) (Γ : Set α),
    HasCoincidingCycles A Γ →
    3 ≤ Fintype.card Q →
    (∀ a ∈ Γ, (movedSet A a).card < Fintype.card Q) →
    ∀ {p q r s : Q}, p ≠ q → r ≠ s →
      ∃ w : List α, WordIn Γ w ∧
        w.length ≤ 4 * Fintype.card Q - 9 ∧
        A.image ({p, q} : Finset Q) w = {r, s}

/-- Earlier quadratic reset-threshold bound `rt(A) ≤ 4n² + 17 - 16n = 4(n - 2)² + 1` (`n ≥ 2`). -/
def Claim.resetThreshold_le_coincidingCycles : Prop :=
  ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α) (Γ : Set α),
    A.IsSynchronizing → HasCoincidingCycles A Γ → 2 ≤ Fintype.card Q →
    A.resetThreshold ≤ 4 * (Fintype.card Q) ^ 2 + 17 - 16 * Fintype.card Q

/-- Nonempty-alphabet variant of the `4(n - 2)² + 1` reset-threshold bound. -/
def Claim.resetThreshold_le_coincidingCycles_of_nonempty : Prop :=
  ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α) (Γ : Set α),
    A.IsSynchronizing → HasCoincidingCycles A Γ → Γ.Nonempty →
    A.resetThreshold ≤ 4 * (Fintype.card Q) ^ 2 + 17 - 16 * Fintype.card Q

/-- Strict improvement of `4n² + 17 - 16n` over Ruszil's `6n² - 11n - 1` for all `n ≥ 3`. -/
def Claim.coincidingCycles_bound_lt_ruszil : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → 4 * n ^ 2 + 17 - 16 * n < 6 * n ^ 2 - 11 * n - 1

/-- Circular subcase reset-threshold bound `rt(A) ≤ 2n² + 5 - 6n`. -/
def Claim.circular_resetThreshold_le : Prop :=
  ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α) {a : α},
    A.IsSynchronizing → IsSingleCycle A a → (movedSet A a).card = Fintype.card Q →
    A.resetThreshold ≤ 2 * (Fintype.card Q) ^ 2 + 5 - 6 * Fintype.card Q

/-- Non-vacuity witness for every `n ≥ 3`. -/
def Claim.twoCycleWitnessAutomaton_valid : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
    let A := twoCycleWitnessAutomaton n hn
    let Γ : Set (Fin 3) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    A.IsSynchronizing ∧
    HasCoincidingCycles A Γ ∧
    (∀ a ∈ Γ, (movedSet A a).card < Fintype.card (Fin n))

end TruthMines.Results.CoincidingCyclesReset
