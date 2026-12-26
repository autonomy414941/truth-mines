module

public import Mathlib.Data.Rat.Defs
public import TruthMines.Core.Automata.Basic

/-!
# Statements for Cubic Reset-Threshold and Corank-Gap Bounds for Černý's Conjecture

Closed proposition specifications for:
1. The asymptotic sub-`7 / 48` cubic reset-threshold bound `(7 / 48 - 1 / 10^13) n^3`.
2. The unconditional all-`n` explicit small-remainder bound `(41 / 250) n^3 + 42 n^2` and its
   crossovers against Borisov, Pin–Frankl, Shitov, and Hong.
3. The sharpened source-defect and fiber-multiplicity all-rank corank-gap bounds and the infinite
   separation family `sourceExtendedCernyFour`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CernyCubicResetBound

open TruthMines.Core.Automata

/-- One-step reachable states `U₁(A)`: states occurring in the image of at least one single-letter
transition. -/
noncomputable def oneStepImage {Q α : Type*} [Fintype Q] (A : Automaton Q α) : Finset Q :=
  open Classical in
  Finset.univ.filter (fun dst => ∃ src : Q, ∃ sym : α, A.step src sym = dst)

/-- Global one-step source defect `d₁(A) = card Q - card (oneStepImage A)`: number of states with
in-degree zero across all letters. -/
noncomputable def sourceDefect {Q α : Type*} [Fintype Q] (A : Automaton Q α) : ℕ :=
  Fintype.card Q - (oneStepImage A).card

/-- Union of all singleton fibers of `A.eval · w`: states `q ∈ Q` with no other `p ≠ q`
mapping to `A.eval q w`. -/
def singletonFibers {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α) (w : List α) :
    Finset Q :=
  Finset.univ.filter (fun q => (Finset.univ.filter (fun p => A.eval p w = A.eval q w)).card = 1)

/-- Infinite `(d + 4)`-state synchronizing binary automaton witnessing tightness of the
source-defect corank-gap bound: states `0 .. d - 1` are in-degree-zero source states feeding into
state `d`, while `{d, d + 1, d + 2, d + 3}` form the 4-state Černý automaton `𝒞₄`. -/
def sourceExtendedCernyFour (d : ℕ) : Automaton (Fin (d + 4)) Bool where
  step q sym :=
    if sym then
      ⟨d + ((q.val - d + 1) % 4), by omega⟩
    else
      if q.val ≤ d then ⟨d + 1, by omega⟩ else q

/-! ## Claims -/

/-- **Asymptotic Cubic Reset-Threshold Bound `(7 / 48 - 1 / 10^{13}) n^3`**:
there exists `thresholdStates` such that every synchronizing DFA on `n ≥ thresholdStates` states
satisfies `resetThreshold(A) ≤ (7 / 48 - 1 / 10^{13}) n^3`. -/
def Claim.exists_threshold_resetThreshold_le_sub_10_pow_13 : Prop :=
  ∃ thresholdStates : ℕ,
    ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α),
      A.IsSynchronizing →
      thresholdStates ≤ Fintype.card Q →
      (A.resetThreshold : ℚ) ≤
        (7 / 48 - 1 / 10 ^ 13 : ℚ) * (Fintype.card Q : ℚ) ^ 3

/-- **Unconditional All-`n` Explicit Small-Remainder Cubic Bound `(41 / 250) n^3 + 42 n^2`**:
every synchronizing DFA on `n ≥ 1` states over any alphabet satisfies
`resetThreshold(A) ≤ (41 / 250) n^3 + 42 n^2`. -/
def Claim.resetThreshold_le_41_over_250 : Prop :=
  ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α),
    A.IsSynchronizing →
    (A.resetThreshold : ℚ) ≤
      (41 / 250 : ℚ) * (Fintype.card Q : ℚ) ^ 3 + 42 * (Fintype.card Q : ℚ) ^ 2

/-- Strict improvement over Borisov's explicit all-`n` bound `(24646 / 149769) n^3 + 50 n^2`
for every `n ≥ 1`. -/
def Claim.explicit_bound_lt_borisov_for_all_pos : Prop :=
  ∀ {n : ℕ}, 1 ≤ n →
    (41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2 <
      (24646 / 149769 : ℚ) * (n : ℚ) ^ 3 + 50 * (n : ℚ) ^ 2

/-- Strict improvement over Pin–Frankl `(n^3 - n) / 6` for all `n ≥ 15,751`. -/
def Claim.explicit_bound_lt_pin_frankl : Prop :=
  ∀ {n : ℕ}, 15751 ≤ n →
    (41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2 <
      ((n : ℚ) ^ 3 - (n : ℚ)) / 6

/-- Strict improvement over Shitov's leading cubic term `(8257 / 49923) n^3` for all `n ≥ 30,114`. -/
def Claim.explicit_bound_lt_shitov_leading : Prop :=
  ∀ {n : ℕ}, 30114 ≤ n →
    (41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2 <
      (8257 / 49923 : ℚ) * (n : ℚ) ^ 3

/-- Strict improvement over Hong's leading cubic term `(8242 / 49923) n^3` for all `n ≥ 38,383`. -/
def Claim.explicit_bound_lt_hong_leading : Prop :=
  ∀ {n : ℕ}, 38383 ≤ n →
    (41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2 <
      (8242 / 49923 : ℚ) * (n : ℚ) ^ 3

/-- **Source-Defect Exact-Transversal Corank-Gap Theorem**:
for every synchronizing DFA `A` on `n` states and every `1 ≤ r` with `r + 1 < n`,
`corankGap r ≤ minCorankLength r + (r - sourceDefect A) + 1`. -/
def Claim.corankGap_le_minCorankLength_add_sub_sourceDefect : Prop :=
  ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α),
    A.IsSynchronizing →
    ∀ {r : ℕ}, 1 ≤ r → r + 1 < Fintype.card Q →
      A.corankGap r ≤ A.minCorankLength r + (r - sourceDefect A) + 1

/-- **Fiber-Multiplicity Cheap-Gap Theorem**:
for any minimum-length corank-`r` witness `v` with `2 ≤ |singletonFibers A v|` and
`n - |singletonFibers A v| < corankGap tau`, `corankGap r ≤ minCorankLength tau + (n - |singletonFibers A v|)`. -/
def Claim.corankGap_le_minCorankLength_add_nonSingletonDefect : Prop :=
  ∀ {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α),
    A.IsSynchronizing →
    ∀ {r tau : ℕ}, 1 ≤ r → r + 1 < Fintype.card Q → tau + 1 < Fintype.card Q →
    ∀ (v : List α),
      v.length = A.minCorankLength r →
      (A.image Finset.univ v).card + r ≤ Fintype.card Q →
      2 ≤ (singletonFibers A v).card →
      Fintype.card Q - (singletonFibers A v).card < A.corankGap tau →
      A.corankGap r ≤ A.minCorankLength tau + (Fintype.card Q - (singletonFibers A v).card)

/-- **Infinite Strict Source-Defect Separation Family**:
for every `d ≥ 1`, `sourceExtendedCernyFour d` is synchronizing with `sourceDefect = d`, attains
exact equality `corankGap (d + 1) = minCorankLength (d + 1) + ((d + 1) - sourceDefect) + 1`, and
strictly improves Borisov's `minCorankLength (d + 1) + (d + 1) + 1` by `d`. -/
def Claim.sourceExtendedCernyFour_strict_separation : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    let A := sourceExtendedCernyFour d
    let r := d + 1
    A.IsSynchronizing ∧
    sourceDefect A = d ∧
    A.corankGap r = A.minCorankLength r + (r - sourceDefect A) + 1 ∧
    A.minCorankLength r + (r - sourceDefect A) + 1 + d = A.minCorankLength r + r + 1

end TruthMines.Results.CernyCubicResetBound
