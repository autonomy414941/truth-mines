module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Statements for Local and Global Colorability Bounds

Defines closed graph balls `ball` and the ball-size recurrence (`gain`, `layers`, `profile`),
together with `Claim.local_growth`, `Claim.diagonal`, and `Claim.odd_girth`.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.Results.LocalColoring

/-- Closed ball, using infinite distance for other components. -/
def ball {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) (j : ℕ) : Finset V :=
  univ.filter fun y ↦ G.edist x y ≤ j

/-- Ceiling of `(a + 1) * m / a` for `a` positive. -/
def gain (a m : ℕ) := ((a + 1) * m) ⌈/⌉ a

/-- Lower bound contributed by the vertices outside the recursive set. -/
def layers (a : ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | j + 2 => layers a p j + gain a (p j)

/-- Lower bound for a ball of radius `j` when the chromatic number exceeds `d * a + 1`
and the local number is at most `a + 1`. -/
def profile (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, j => max (2 * j + 1) ((a + 2) * ((j + 2) / 3))
  | d + 2, j => profile a (d + 1) j + layers a (profile a (d + 1)) j

/-- Local coloring bound: a single vertex realizes the ball-size lower bounds
simultaneously at every radius `j ≤ r`. -/
def Claim.local_growth.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {a r d : ℕ},
    0 < a → 0 < d →
    (∀ x : V, (G.induce {y | G.edist x y ≤ r}).Colorable (a + 1)) →
    ¬ G.Colorable (d * a + 1) →
    ∃ x, ∀ j ≤ r, profile a d j ≤ (ball G x j).card ∧
      2 * (a + 1) ^ (d - 1) * j ^ d ≤ (2 * a) ^ (d - 1) * d.factorial * (ball G x j).card ∧
      ∀ t u v w : ℕ, 2 * t ≤ j → 0 < v → 0 < w → a * u ^ 2 ≤ (a + 1) * (v * w) →
        (d + 1) * (u + v) = (t + 1) * (u + w) →
        (u + v) ^ t * (u + w) ^ d ≤ (t + 1) * (d + 1) * v ^ t * w ^ d * (ball G x j).card

/-- The diagonal case of Alon and Ben-Eliezer's function `f₂(r, r)`. -/
def Claim.diagonal.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {r m : ℕ},
    2 * m + 2 ≤ r →
    (∀ x : V, (G.induce {y | G.edist x y ≤ r}).Colorable 2) →
    ¬ G.Colorable r →
    11 ^ m ≤ (m + 1) * (2 * m + 2) * Fintype.card V

/-- Odd girth at least `2k + 1` and chromatic number at least `d + 2` force order at least
`2 k^d / d!`. -/
def Claim.odd_girth.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {d k : ℕ},
    0 < d →
    (∀ (x : V) (p : G.Walk x x), p.IsCycle → Odd p.length → 2 * k + 1 ≤ p.length) →
    ¬ G.Colorable (d + 1) →
    2 * k ^ d ≤ d.factorial * Fintype.card V

end TruthMines.Results.LocalColoring
