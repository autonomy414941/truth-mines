import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Identifying codes of the hexagonal grid: definitions

The hexagonal (honeycomb) grid is modelled in brick-wall coordinates on `ℤ × ℤ`: every vertex
`(i, j)` is joined to `(i - 1, j)` and `(i + 1, j)`, and `(i, j)` is joined to `(i, j + 1)`
exactly when `i + j` is even. Every vertex has degree three and the graph is the honeycomb
lattice.

An identifying code is a set `C` of vertices such that the traces `N[v] ∩ C` of the closed
neighbourhoods are nonempty and pairwise distinct. Its (upper) density is measured in the
centred square boxes `[-n, n]²`.
-/

set_option autoImplicit false

namespace TruthMines.HexIdentifyingCode

open Filter

/-- The hexagonal grid in brick-wall coordinates. -/
def hexGrid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun p q =>
    (q.2 = p.2 ∧ q.1 = p.1 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ Even (p.1 + p.2))

/-- Closed neighbourhood `N[v] = {v} ∪ N(v)` in the hexagonal grid. -/
def closedNbhd (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  insert v (hexGrid.neighborSet v)

/-- `C` is an identifying code of the hexagonal grid: every trace `N[v] ∩ C` is nonempty
and distinct vertices have distinct traces. -/
def IsIdentifyingCode (C : Set (ℤ × ℤ)) : Prop :=
  (∀ v, (closedNbhd v ∩ C).Nonempty) ∧
    ∀ u v, closedNbhd u ∩ C = closedNbhd v ∩ C → u = v

/-- The centred box `[-n, n]²`. -/
def box (n : ℕ) : Set (ℤ × ℤ) :=
  Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n

/-- Upper density of a vertex set, measured in the boxes `[-n, n]²`. -/
noncomputable def upperDensity (C : Set (ℤ × ℤ)) : ℝ :=
  limsup (fun n : ℕ => ((C ∩ box n).ncard : ℝ) / (2 * n + 1) ^ 2) atTop

end TruthMines.HexIdentifyingCode
