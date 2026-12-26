module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Statements for the Unconditional `11 / 9` Subtour-LP Integrality Gap for Symmetric `(1,2)`-TSP

Defines the Held–Karp subtour-elimination LP (`edgeFinset`, `cutEdges`, `cutSum`, `subtourLP`),
`lpCost`, `tourCost`, and symmetric `(1,2)`-metrics (`IsOneTwoMetric`), together with the flagship
claim `Claim.existsHamiltonianCycleElevenNinthsOfOneTwoMetric`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

/-- Unordered off-diagonal edges of the complete graph on `Fin n`. -/
def edgeFinset (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬e.IsDiag

/-- Unordered edges crossing the vertex cut `S ⊆ Fin n`. -/
def cutEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ∃ u ∈ S, ∃ v ∈ Sᶜ, e = s(u, v)

/-- Total edge weight crossing the cut `S`. -/
noncomputable def cutSum {n : ℕ} (x : Sym2 (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ e ∈ cutEdges S, x e

/-- The subtour-elimination polytope (Held–Karp LP feasible region) on `Fin n`:
nonnegative edge weights, degree `2` at every vertex, and capacity at least `2` across every
nonempty proper cut. -/
def subtourLP (n : ℕ) : Set (Sym2 (Fin n) → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∀ v : Fin n, cutSum x {v} = 2) ∧
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ cutSum x S}

/-- Subtour-LP objective `c · x`, counting each off-diagonal unordered edge once. -/
noncomputable def lpCost {n : ℕ} (c x : Sym2 (Fin n) → ℝ) : ℝ :=
  ∑ e ∈ edgeFinset n, c e * x e

/-- Total cost of the edges traversed by a closed walk in `(⊤ : SimpleGraph (Fin n))`. -/
noncomputable def tourCost {n : ℕ} (c : Sym2 (Fin n) → ℝ) {v : Fin n}
    (w : (⊤ : SimpleGraph (Fin n)).Walk v v) : ℝ :=
  (w.edges.map c).sum

/-- A symmetric `(1,2)`-TSP cost function on `Fin n`: zero on diagonal pairs and `1` or `2` on
every off-diagonal unordered edge. -/
def IsOneTwoMetric {n : ℕ} (c : Sym2 (Fin n) → ℝ) : Prop :=
  (∀ u : Fin n, c s(u, u) = 0) ∧ ∀ e ∈ edgeFinset n, c e = 1 ∨ c e = 2

/-- **Unconditional `11 / 9` Subtour-LP Integrality Gap for Symmetric `(1,2)`-TSP**:
For every `n ≥ 3`, every symmetric `(1,2)`-metric `c : Sym2 (Fin n) → ℝ`, and every feasible point
`x ∈ subtourLP n` of the Held–Karp Subtour-Elimination LP, there exists a Hamiltonian cycle of cost
at most `(11 / 9) * lpCost c x`. -/
def Claim.existsHamiltonianCycleElevenNinthsOfOneTwoMetric : Prop :=
  ∀ {n : ℕ}, 3 ≤ n →
    ∀ {c x : Sym2 (Fin n) → ℝ}, IsOneTwoMetric c → x ∈ subtourLP n →
      ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
        w.IsHamiltonianCycle ∧ tourCost c w ≤ ((11 : ℝ) / 9) * lpCost c x

end TruthMines.Results.MetricTSPOneTwoGap
