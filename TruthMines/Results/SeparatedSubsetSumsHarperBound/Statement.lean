/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Statements for Separated Subset Sums at the Harper Bound (Esther Notik's Conjecture)

Defines the hypercube bandwidth sum `harperH`, `subsetSum`, `IsOneSeparatedPosTuple`,
`IsDistinctSubsetSumPosIntTuple`, `realSeparatedThreshold`, and `intDistinctSubsetSumMin`,
together with the closed `Claim.*` propositions resolving Esther Notik's Conjecture for all
`n ≥ 6`, the strict Harper `+ 1` lower bound for Erdős Problem #1 / OEIS A276661, and the exact
`n ≤ 5` sharpness characterizations.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SeparatedSubsetSumsHarperBound

open Finset

/-- The hypercube bandwidth sequence `H_n = ∑_{j=0}^{n-1} C(j, ⌊j/2⌋)`
(Harper 1966; Costa–Della Fiore 2026; Notik 2026). -/
def harperH (n : ℕ) : ℕ :=
  ∑ j ∈ range n, Nat.choose j (j / 2)

/-- Subset sum `∑_{i ∈ A} x_i` of a mask `A ⊆ Fin n`. -/
def subsetSum {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, x i

/-- A positive real `n`-tuple `x` has `1`-separated subset sums if `x_i > 0` for all `i` and
`|∑_{A} x_i - ∑_{B} x_i| ≥ 1` for all distinct `A, B ⊆ {0, ..., n - 1}`. -/
def IsOneSeparatedPosTuple (n : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < x i) ∧
  ∀ A B : Finset (Fin n), A ≠ B → (1 : ℝ) ≤ |subsetSum x A - subsetSum x B|

/-- A positive integer `n`-tuple `a` has distinct subset sums (Erdős Problem #1 / OEIS A276661)
if `a_i > 0` for all `i` and the `2^n` subset sums `A ↦ ∑_{i ∈ A} a_i` are pairwise distinct. -/
def IsDistinctSubsetSumPosIntTuple (n : ℕ) (a : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 0 < a i) ∧
  Function.Injective (fun A : Finset (Fin n) => ∑ i ∈ A, a i)

/-- `f_ℝ(n)`: infimum of `max_i x_i` over all positive real `1`-separated `n`-tuples (Notik 2026). -/
noncomputable def realSeparatedThreshold (n : ℕ) : ℝ :=
  sInf { M : ℝ | ∃ x : Fin n → ℝ, IsOneSeparatedPosTuple n x ∧ ∀ i : Fin n, x i ≤ M }

/-- `f_ℤ(n)`: minimum of `max_i a_i` over all positive integer `n`-tuples with pairwise distinct
subset sums (Erdős Problem #1 / OEIS A276661). -/
noncomputable def intDistinctSubsetSumMin (n : ℕ) : ℕ :=
  sInf { M : ℕ | ∃ a : Fin n → ℕ, IsDistinctSubsetSumPosIntTuple n a ∧ ∀ i : Fin n, a i ≤ M }

/-! ## Claims -/

/-- **Esther Notik's Conjecture on Real `1`-Separated Subset Sums (`arXiv:2611.17360v1`, §7 Item 4)**. -/
def Claim.estherNotikConjecture_proved : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    ((harperH n + 1 : ℕ) : ℝ) ≤ realSeparatedThreshold n ∧
    ∀ x : Fin n → ℝ, IsOneSeparatedPosTuple n x →
      ∃ i : Fin n, ((harperH n + 1 : ℕ) : ℝ) ≤ x i

/-- **Strict Harper `+ 1` Lower Bound for Integer Distinct Subset Sums (`OEIS A276661`)**. -/
def Claim.erdosDistinctSubsetSumsStrictHarperThreshold_proved : Prop :=
  ∀ n : ℕ, 6 ≤ n → harperH n + 1 ≤ intDistinctSubsetSumMin n

/-- **Esther Notik's Conjecture (Tuple Formulation)**:
every positive real `1`-separated `n`-tuple (`n ≥ 6`) has a coordinate `≥ harperH n + 1`. -/
def Claim.notik_conjecture_real : Prop :=
  ∀ {n : ℕ}, 6 ≤ n → ∀ {x : Fin n → ℝ},
    IsOneSeparatedPosTuple n x →
    ∃ i : Fin n, ((harperH n + 1 : ℕ) : ℝ) ≤ x i

/-- **Esther Notik's Conjecture (Infimum Formulation)**. -/
def Claim.notik_conjecture_realSeparatedThreshold : Prop :=
  ∀ {n : ℕ}, 6 ≤ n → ((harperH n + 1 : ℕ) : ℝ) ≤ realSeparatedThreshold n

/-- **Erdős Problem #1 Strict Harper `+ 1` Lower Bound (Tuple Formulation)**. -/
def Claim.erdos_distinct_subset_sums_harper_plus_one : Prop :=
  ∀ {n : ℕ}, 6 ≤ n → ∀ {a : Fin n → ℕ},
    IsDistinctSubsetSumPosIntTuple n a →
    ∃ i : Fin n, harperH n + 1 ≤ a i

/-- **Extremal Function Formulation for Erdős Problem #1**. -/
def Claim.harperH_succ_le_intDistinctSubsetSumMin : Prop :=
  ∀ {n : ℕ}, 6 ≤ n → harperH n + 1 ≤ intDistinctSubsetSumMin n

/-- **Exact Sharpness Dichotomy for `f_ℝ(n)`**. -/
def Claim.realSeparatedThreshold_eq_harperH_iff : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → (realSeparatedThreshold n = (harperH n : ℝ) ↔ n ≤ 5)

/-- **Exact Sharpness Dichotomy for `f_ℤ(n)` (OEIS A276661)**. -/
def Claim.intDistinctSubsetSumMin_eq_harperH_iff : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → (intDistinctSubsetSumMin n = harperH n ↔ n ≤ 5)

end TruthMines.Results.SeparatedSubsetSumsHarperBound
