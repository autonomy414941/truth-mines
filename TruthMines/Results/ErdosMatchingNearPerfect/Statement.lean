module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

/-!
# Statements for Explicit Near-Perfect Clique Windows for the Erdős Matching Conjecture

Declares `k`-uniform hypergraphs, matchings, matching-freeness, the Erdős matching number
`erdosMatchingNum`, and the formally settled claims (`Claim.*`).
-/

@[expose] public section

namespace TruthMines.Results.ErdosMatchingNearPerfect

/-- A hypergraph `F` on `Fin n` is `k`-uniform if every edge has cardinality `k`. -/
def IsUniform (k : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ E ∈ F, E.card = k

/-- A family of sets `M` is a matching if its members are pairwise disjoint. -/
def IsMatching {α : Type*} (M : Finset (Finset α)) : Prop :=
  (M : Set (Finset α)).PairwiseDisjoint id

/-- A hypergraph `F` is `t`-matching-free if it contains no `t` pairwise disjoint edges. -/
def IsMatchingFree (t : ℕ) {α : Type*} (F : Finset (Finset α)) : Prop :=
  ¬ ∃ M ⊆ F, IsMatching M ∧ M.card = t

/-- `erdosMatchingNum k n s` (`m_k(n, s)`) is the maximum number of edges in a `k`-uniform
hypergraph on `n` vertices containing no `s + 1` pairwise disjoint edges. -/
noncomputable def erdosMatchingNum (k n s : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ F : Finset (Finset (Fin n)),
    IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = c}

/-- For every uniformity `k ≥ 5`, matching threshold `s ≥ k`, and vertex count
`n ≥ k * (s + 1)` satisfying `k * (exp (b / u) - 1) * exp (k^2 / u) ≤ 1` with
`b = n - (k * (s + 1) - 1)` and `u = s - k + 1`, the Erdős matching number
`erdosMatchingNum k n s` equals the core clique size `(k * (s + 1) - 1).choose k`. -/
def Claim.erdosMatchingNearPerfectExponential : Prop :=
  ∀ k s n : ℕ,
    5 ≤ k →
    k ≤ s →
    k * (s + 1) ≤ n →
    (k : ℝ) *
      (Real.exp (((n - (k * (s + 1) - 1) : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) - 1) *
      Real.exp (((k ^ 2 : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) ≤ 1 →
    erdosMatchingNum k n s = (k * (s + 1) - 1).choose k

/-- Explicit quadratic-threshold near-perfect window for the Erdős matching conjecture:
for all `k ≥ 5`, `s ≥ 2 * k ^ 2 + k - 1`, and `k * (s + 1) ≤ n` with excess
`n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k)`, `erdosMatchingNum k n s` equals
`(k * (s + 1) - 1).choose k`. -/
def Claim.erdosMatchingQuadraticWindow : Prop :=
  ∀ k s n : ℕ,
    5 ≤ k →
    2 * k ^ 2 + k - 1 ≤ s →
    k * (s + 1) ≤ n →
    n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k) →
    erdosMatchingNum k n s = (k * (s + 1) - 1).choose k

/-- Explicit five-uniform near-perfect window for the Erdős matching conjecture:
for every `s ≥ 138` and `5 * (s + 1) ≤ n ≤ 5 * (s + 1) + (s + 1) / 6`,
`erdosMatchingNum 5 n s = (5 * s + 4).choose 5`. -/
def Claim.erdosMatchingFiveUniformWindow : Prop :=
  ∀ s n : ℕ,
    138 ≤ s →
    5 * (s + 1) ≤ n →
    n ≤ 5 * (s + 1) + (s + 1) / 6 →
    erdosMatchingNum 5 n s = (5 * s + 4).choose 5

end TruthMines.Results.ErdosMatchingNearPerfect
