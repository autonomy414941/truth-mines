module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Defs

/-!
# Statements for erasure MAC capacity and its maximizers

Declares the erasure MAC model (`binary`, `middle`, `erased`, `gap`, `Bias`,
`two`, `IsLaw`, `entropy`, `values`, `capacity`) and the headline theorems
`Claim.optimal_bias`, `Claim.erasure_maximizers`, `Claim.maximum`, and
`Claim.erasure_capacity`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureMAC

open Finset Function Real
open scoped Classical

/-- Output entropy for a binary law, in nats. -/
def binary (s : ℕ) (x : ℝ) :=
  negMulLog (1 - (x^s + (1 - x)^s)) + negMulLog (x^s) + negMulLog ((1 - x)^s)

def middle (m : ℕ) (x : ℝ) :=
  log x + log (x / (1 - x)) / ((x / (1 - x))^m - 1)

def erased (s : ℕ) (x : ℝ) := 1 - (x^s + (1 - x)^s)

def gap (s : ℕ) (x : ℝ) := log (erased s x) - s * middle (s - 1) x

/-- The heavier mass is exactly one half at two users. For s ≥ 3 it is
the unique solution of this equation in the open right half. -/
def Bias (s : ℕ) (x : ℝ) : Prop :=
  (s = 2 ∧ x = 1 / 2) ∨ (3 ≤ s ∧ 1 / 2 < x ∧ x < 1 ∧ gap s x = 0)

def two {I : Type} (x : ℝ) (i j k : I) :=
  if k = i then x else if k = j then 1 - x else 0

def IsLaw {I : Type} [Fintype I] (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The non-erased output masses are the products of the marginal
probabilities. The remaining probability belongs to one erasure symbol. -/
def entropy {I : Type} [Fintype I] {s : ℕ} (p : Fin s → I → ℝ) :=
  negMulLog (1 - ∑ i, ∏ u, p u i) + ∑ i, negMulLog (∏ u, p u i)

/-- Equation (18) of D’yachkov, Polyanskii, Vorobyev and Shchukin.
All s senders use the same distribution on the q input symbols. -/
def values (s q : ℕ) :=
  {z : ℝ | ∃ p : Fin q → ℝ, IsLaw p ∧ z = entropy (fun _ : Fin s ↦ p) / s}

def capacity (s q : ℕ) := sSup (values s q)

def Claim.optimal_bias : Prop :=
  ∀ {s : ℕ}, 2 ≤ s → ∃! x, Bias s x

/-- Among all independent inputs, including non-identical marginals,
equality holds exactly for a common binary optimizer on two letters. -/
def Claim.erasure_maximizers : Prop :=
  ∀ {I : Type} [Fintype I] {s : ℕ} {x : ℝ}, 2 ≤ s → Bias s x →
    ∀ {p : Fin s → I → ℝ}, (∀ u, IsLaw (p u)) →
    entropy p ≤ binary s x ∧
    (entropy p = binary s x ↔ ∃ i j : I, i ≠ j ∧ ∀ u, p u = two x i j)

def Claim.maximum : Prop :=
  ∀ {s q : ℕ} {x : ℝ}, 2 ≤ s → 2 ≤ q → Bias s x →
    IsGreatest (values s q) (binary s x / s)

/-- D’yachkov et al., Section III.C. The capacity is independent of
the input alphabet size as soon as two symbols are available. -/
def Claim.erasure_capacity : Prop :=
  ∀ {s q : ℕ}, 2 ≤ s → 2 ≤ q → capacity s q = capacity s 2

end TruthMines.Results.ErasureMAC
