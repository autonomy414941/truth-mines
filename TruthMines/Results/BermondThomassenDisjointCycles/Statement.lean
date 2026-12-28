module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise

/-!
# Statements for Vertex-Disjoint Directed Cycles (Bermond–Thomassen Conjecture)

Declares `Digraph`, `Digraph.outNeighbors`, `Digraph.inNeighbors`, `Digraph.outDegree`,
`Digraph.inDegree`, `Digraph.IsWalk`, `Digraph.IsCycle`, `Digraph.HasDisjointCycles`,
`ValidOutDegreeThreshold`, and the three settled out-degree threshold claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BermondThomassenDisjointCycles

/-- A simple loopless directed graph on vertex type `V`. Counter-parallel arcs (digons) are
permitted and form directed cycles of length `2`. -/
structure Digraph (V : Type*) where
  Adj : V → V → Prop
  loopless : ∀ v, ¬ Adj v v

namespace Digraph

variable {V : Type*}

section FiniteDegrees

variable [Fintype V]

/-- Finite set of out-neighbors of `v` in `D`. -/
noncomputable def outNeighbors (D : Digraph V) (v : V) : Finset V :=
  by classical exact Finset.univ.filter (fun w => D.Adj v w)

/-- Finite set of in-neighbors of `v` in `D`. -/
noncomputable def inNeighbors (D : Digraph V) (v : V) : Finset V :=
  by classical exact Finset.univ.filter (fun u => D.Adj u v)

/-- Out-degree `d⁺_D(v)` of `v` in `D`. -/
noncomputable def outDegree (D : Digraph V) (v : V) : ℕ :=
  (D.outNeighbors v).card

/-- In-degree `d⁻_D(v)` of `v` in `D`. -/
noncomputable def inDegree (D : Digraph V) (v : V) : ℕ :=
  (D.inNeighbors v).card

end FiniteDegrees

/-- `D.IsWalk u v l` asserts that `l` is the list of step targets of a directed walk from `u` to
`v` in `D` (of arc length `l.length`). -/
def IsWalk (D : Digraph V) : V → V → List V → Prop
  | u, v, [] => u = v
  | u, v, w :: l => D.Adj u w ∧ D.IsWalk w v l

/-- `D.IsCycle c` asserts that `c` is the vertex list of a simple directed cycle in `D`. -/
def IsCycle (D : Digraph V) (c : List V) : Prop :=
  match c with
  | [] => False
  | u :: t => (u :: t).Nodup ∧ D.IsWalk u u (t ++ [u])

/-- `D.HasDisjointCycles k` asserts that `D` contains `k` pairwise vertex-disjoint simple directed
cycles. -/
def HasDisjointCycles (D : Digraph V) (k : ℕ) : Prop :=
  ∃ cs : List (List V), cs.length = k ∧ (∀ c ∈ cs, D.IsCycle c) ∧ cs.Pairwise List.Disjoint

end Digraph

/-- `ValidOutDegreeThreshold k d` holds when every nonempty finite simple loopless digraph with
minimum out-degree at least `d` contains `k` pairwise vertex-disjoint directed cycles. -/
def ValidOutDegreeThreshold (k d : ℕ) : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
    (∀ v, d ≤ D.outDegree v) → D.HasDisjointCycles k

/-- **Universal Linear Bound `f(k) ≤ 13k` for the Bermond–Thomassen Conjecture**:
for every integer `k ≥ 1`, every finite nonempty simple loopless digraph with minimum out-degree
at least `13 * k` contains `k` pairwise vertex-disjoint directed cycles. -/
def BermondThomassenUniversalThirteenLinearBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ValidOutDegreeThreshold k (13 * k)

def Claim.bermondThomassenUniversalThirteenLinearBound_proved : Prop :=
  BermondThomassenUniversalThirteenLinearBound

/-- **Four Vertex-Disjoint Directed Cycles at Minimum Out-Degree `16` (`f(4) ≤ 16`)**:
every finite nonempty simple loopless digraph with minimum out-degree at least `16` contains
`4` pairwise vertex-disjoint directed cycles. -/
def BermondThomassenFourLeSixteen : Prop :=
  ValidOutDegreeThreshold 4 16

def Claim.bermondThomassenFourLeSixteen_proved : Prop :=
  BermondThomassenFourLeSixteen

/-- **Five Vertex-Disjoint Directed Cycles at Minimum Out-Degree `22` (`f(5) ≤ 22`)**:
every finite nonempty simple loopless digraph with minimum out-degree at least `22` contains
`5` pairwise vertex-disjoint directed cycles. -/
def BermondThomassenFiveLeTwentytwo : Prop :=
  ValidOutDegreeThreshold 5 22

def Claim.bermondThomassenFiveLeTwentytwo_proved : Prop :=
  BermondThomassenFiveLeTwentytwo

end TruthMines.Results.BermondThomassenDisjointCycles
