module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

/-!
# Statements for Feedback Arc Sets and Directed Triangle Thresholds

Declares the core digraph vocabulary (`Digraph`, `IsWalk`, `IsCycle`, `HasCycleAtMost`, `Is3Free`,
`IsAcyclic`, `deleteEdges`, `outNeighbors`, `outDegree`, `HasMinOutDegree`, `orderedNonedges`,
`nonedgeCount`) and the two settled `2063 / 2500` bounds for `3`-free digraphs.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth

/-- A loopless simple directed graph on vertex type `V`. Counter-parallel arcs (digons) are
allowed and constitute directed cycles of length `2`. -/
structure Digraph (V : Type*) where
  Adj : V → V → Prop
  loopless : ∀ v, ¬ Adj v v

namespace Digraph

variable {V : Type*}

/-- `D.IsWalk u v l` asserts that `l` records the sequence of step targets of a directed walk from
`u` to `v` in `D`, so the number of arcs in the walk equals `l.length`. -/
def IsWalk (D : Digraph V) : V → V → List V → Prop
  | u, v, [] => u = v
  | u, v, w :: l => D.Adj u w ∧ D.IsWalk w v l

/-- `D.IsCycle c` asserts that `c` is the vertex list of a simple directed cycle in `D`. -/
def IsCycle (D : Digraph V) (c : List V) : Prop :=
  match c with
  | [] => False
  | u :: t => (u :: t).Nodup ∧ D.IsWalk u u (t ++ [u])

/-- `D.HasCycleAtMost L` asserts that `D` contains a simple directed cycle of length at most `L`. -/
def HasCycleAtMost (D : Digraph V) (L : ℕ) : Prop :=
  ∃ c, D.IsCycle c ∧ c.length ≤ L

/-- `D` is `3`-free if it has no directed cycle of length at most `3` (equivalently, neither digons
nor directed triangles). -/
def Is3Free (D : Digraph V) : Prop :=
  ¬ D.HasCycleAtMost 3

/-- `D` is acyclic if it contains no simple directed cycle. -/
def IsAcyclic (D : Digraph V) : Prop :=
  ∀ c, ¬ D.IsCycle c

/-- Subdigraph obtained by deleting a set `X` of ordered vertex pairs from the arcs of `D`. -/
def deleteEdges (D : Digraph V) (X : Set (V × V)) : Digraph V where
  Adj u v := D.Adj u v ∧ (u, v) ∉ X
  loopless v h := D.loopless v h.1

section Finite

variable [Fintype V]

/-- Out-neighborhood of `u` in `D`. -/
def outNeighbors (D : Digraph V) [DecidableRel D.Adj] (u : V) : Finset V :=
  Finset.univ.filter (D.Adj u)

/-- Out-degree of `u` in `D`. -/
def outDegree (D : Digraph V) [DecidableRel D.Adj] (u : V) : ℕ :=
  (D.outNeighbors u).card

/-- `D.HasMinOutDegree r` asserts that every vertex has out-degree at least `r`. -/
def HasMinOutDegree (D : Digraph V) [DecidableRel D.Adj] (r : ℕ) : Prop :=
  ∀ u : V, r ≤ D.outDegree u

/-- Number of ordered pairs `(u, v)` of distinct nonadjacent vertices in `D` (`= 2 γ(D)`). -/
def orderedNonedges (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1).card

/-- Number of unordered pairs `{u, v}` of distinct nonadjacent vertices in `D` (`γ(D)`). -/
def nonedgeCount (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] : ℕ :=
  D.orderedNonedges / 2

end Finite

end Digraph

/-- **Harmonic Feedback Arc Bound for `3`-Free Digraphs (`β(D) ≤ (2063 / 2500) γ(D)`)**:
Every finite `3`-free digraph `D` admits a finite arc set `X` making `D \ X` acyclic with
`2500 |X| ≤ 2063 γ(D)` (`0.8252 γ(D)`), and `2500 |X| < 2063 γ(D)` whenever `γ(D) > 0`. -/
def HarmonicFeedbackArcNonedgeBound : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    D.Is3Free →
    (∃ X : Finset (V × V),
      (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧
      2500 * X.card ≤ 2063 * D.nonedgeCount) ∧
    (0 < D.nonedgeCount →
      ∃ X : Finset (V × V),
        (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧
        2500 * X.card < 2063 * D.nonedgeCount)

/-- Claim asserting `HarmonicFeedbackArcNonedgeBound`. -/
def Claim.harmonicFeedbackArcNonedgeBound_proved : Prop :=
  HarmonicFeedbackArcNonedgeBound

/-- **Minimum Out-Degree Nonedge Bound for `3`-Free Digraphs (`1250 δ (δ + 1) ≤ 2063 γ(D)`)**:
Every nonempty finite `3`-free digraph `D` with minimum out-degree at least `δ` satisfies
`2500 δ (δ + 1) ≤ 2063 · orderedNonedges(D)`. -/
def HarmonicMinOutDegreeNonedgeBound : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {δ : ℕ},
    D.Is3Free → D.HasMinOutDegree δ →
    2500 * (δ * (δ + 1)) ≤ 2063 * D.orderedNonedges

/-- Claim asserting `HarmonicMinOutDegreeNonedgeBound`. -/
def Claim.harmonicMinOutDegreeNonedgeBound_proved : Prop :=
  HarmonicMinOutDegreeNonedgeBound

end TruthMines.Results.CaccettaHaggkvistGirth
