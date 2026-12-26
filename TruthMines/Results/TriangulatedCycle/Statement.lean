module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Statements for a Lower Bound for Triangulated Fillings of Cycles

Declares `Triangle`, `edge`, `Triangle.value`, `unitEdge`, `rimSum`,
`Filling`, `Filling.NoShortcut`, and `Claim.vertex_bound`.
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TruthMines.Results.TriangulatedCycle

structure Triangle (V : Type*) where
  a : V
  b : V
  c : V

def edge {V : Type*} (w : V → V → ℕ) (u v : V) : ℕ := w u v + w v u

def Triangle.value {V : Type*} (w : V → V → ℕ) (t : Triangle V) : ℕ :=
  edge w t.a t.b + edge w t.b t.c + edge w t.c t.a

def unitEdge {V : Type*} (x y : V) : V → V → ℕ := fun a b ↦ if a = x ∧ b = y then 1 else 0

def rimSum {V : Type*} (r : ℕ → V) (m : ℕ) (w : V → V → ℕ) : ℕ :=
  ∑ i ∈ range m, edge w (r i) (r (i + 1))

/-- Triangulation data. The graph may even include extra edges. The rim
is a closed walk of length `m`. We only need the incidence counts, so the
theorem also applies when the walk is not simple. -/
structure Filling (V F : Type*) [Fintype F] (m : ℕ) where
  graph : SimpleGraph V
  rim : ℕ → V
  closed : rim m = rim 0
  step : ∀ i < m, graph.Adj (rim i) (rim (i + 1))
  face : F → Triangle V
  sides : ∀ f, let t := face f;
                graph.Adj t.a t.b ∧ graph.Adj t.b t.c ∧ graph.Adj t.c t.a
  incidence : ∀ x y, let w := unitEdge x y;
                      let n := ∑ f, (face f).value w;
                      n ≤ 2 ∧ ∃ d : ℕ, n = rimSum rim m w + 2 * d

/-- Every walk has at least `12k / m` times the corresponding cycle distance.
Using walks avoids any connectivity requirement on the interior. -/
def Filling.NoShortcut {V F : Type*} [Fintype F] {m : ℕ} (K : Filling V F m) (k : ℕ) : Prop :=
  ∀ i j, i ≤ j → j ≤ m → ∀ p : K.graph.Walk (K.rim i) (K.rim j),
    12 * k * min (j - i) (m - (j - i)) ≤ m * p.length

/-- Finite vertex density lower bound: `5 V ≥ 91 k²` whenever `12 k ≤ m` and
every walk between boundary vertices satisfies `K.NoShortcut k`. -/
def Claim.vertex_bound.{u, v} : Prop :=
  ∀ {V : Type u} {F : Type v} [Fintype F] [Fintype V] {m k : ℕ}
    (K : Filling V F m), 12 * k ≤ m → K.NoShortcut k →
    91 * k ^ 2 ≤ 5 * Fintype.card V

end TruthMines.Results.TriangulatedCycle
