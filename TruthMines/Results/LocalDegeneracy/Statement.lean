module

public import TruthMines.Core.Combinatorics.GraphDegeneracy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log

/-!
# Statement: List coloring with degeneracy and maximum degree bounds

States `Claim.list_coloring` and `Claim.colorable` (an affirmative integer form
of Bradač, Fox, Steiner, Sudakov and Zhang, Problem 6.2).
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

open TruthMines.Core.Combinatorics

universe u v

/-- At maximum degree at most `2^n` we may save a factor proportional to `r`
in every list, as soon as `d` is at least `n * 2^(11*r)`. -/
def Claim.list_coloring : Prop :=
  ∀ {V : Type u} {K : Type v} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d n r : ℕ} (L : V → Finset K),
    0 < n → 0 < r → n * 2 ^ (11 * r) ≤ d →
    Degenerate G d → G.CliqueFree 3 → G.maxDegree ≤ 2 ^ n →
    (∀ x, (64 * d) / r ≤ #(L x)) →
    ∃ c : G.Coloring K, ∀ x, c x ∈ L x

/-- An integer form of Bradač, Fox, Steiner, Sudakov and Zhang, Problem 6.2.
Here `Δ ≤ 2^n` and `n ≤ d^(k/(k+1))`, with any fixed `k`. -/
def Claim.colorable : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d n k : ℕ},
    0 < n → n ^ (k + 1) ≤ d ^ k → 2 ^ (11 * (k + 1)) ≤ d →
    Degenerate G d → G.CliqueFree 3 → G.maxDegree ≤ 2 ^ n →
    G.Colorable ((1408 * (k + 1) * d) / Nat.log 2 d)

end TruthMines.Results.LocalDegeneracy
