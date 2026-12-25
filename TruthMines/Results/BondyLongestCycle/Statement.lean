module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Nodup

/-!
# Statements for Bondy's 1980 Longest-Cycle Conjecture (`k = 4`, All `n`)

Core graph-theoretic definitions (simple paths, simple cycles, cyclic distance, longest and locally
longest cycles, vertex connectivity, fans, and `k`-triple systems) and the 7 headline claims
resolving the minimum-degree version of Bondy's 1980 longest-cycle conjecture at `k = 4` for all
finite graph orders `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BondyLongestCycle

open SimpleGraph Finset

universe u

section PathsAndCycles

variable {V : Type u}

/-- A nonempty simple path in `G` represented as a duplicate-free list of adjacent vertices.
Its vertex count is `path.length` and its edge-length is `path.length - 1`. -/
def IsSimplePath (G : SimpleGraph V) (path : List V) : Prop :=
  path ≠ [] ∧ path.Nodup ∧
    ∀ (idx : ℕ) (hIdx : idx + 1 < path.length), G.Adj path[idx] path[idx + 1]

/-- A simple path in `G` from `src` to `dst`. -/
def IsSimplePathBetween (G : SimpleGraph V) (src dst : V) (path : List V) : Prop :=
  IsSimplePath G path ∧ path.head? = some src ∧ path.getLast? = some dst

/-- A simple path in `G` all of whose vertices lie in `sub`. -/
def PathInSubgraph (G : SimpleGraph V) (sub : Finset V) (path : List V) : Prop :=
  IsSimplePath G path ∧ ∀ v ∈ path, v ∈ sub

/-- A simple path from `src` to `dst` (`src ≠ dst`) with at least one internal vertex and all
internal vertices lying inside `comp`. -/
def IsThroughPath (G : SimpleGraph V) (comp : Finset V) (src dst : V) (path : List V) : Prop :=
  IsSimplePathBetween G src dst path ∧ src ≠ dst ∧ 3 ≤ path.length ∧
    ∀ (idx : ℕ) (_ : 0 < idx) (hHi : idx + 1 < path.length), path[idx] ∈ comp

/-- A simple cycle in `G` represented as a duplicate-free list of length at least 3 with cyclic
adjacency. -/
def IsSimpleCycle (G : SimpleGraph V) (cyc : List V) : Prop :=
  3 ≤ cyc.length ∧ cyc.Nodup ∧
    ∀ idx : Fin cyc.length,
      G.Adj cyc[idx.val] (cyc[(idx.val + 1) % cyc.length]'(Nat.mod_lt _ (by have := idx.isLt; omega)))

/-- Clockwise cyclic distance from `posA` to `posB` on a cycle of length `len`. -/
def cycleDist (len posA posB : ℕ) : ℕ :=
  if posA ≤ posB then posB - posA else len - posA + posB

/-- Maximum number of vertices in a simple path contained in `sub`. -/
noncomputable def maxPathVertices (G : SimpleGraph V) (sub : Finset V) : ℕ :=
  letI := Classical.decPred (fun len : ℕ => ∃ path, PathInSubgraph G sub path ∧ path.length = len)
  ((Finset.range (sub.card + 1)).filter
    (fun len => ∃ path, PathInSubgraph G sub path ∧ path.length = len)).sup id

/-- Induced subgraph `G[sub]` is nonempty and connected. -/
def IsConnectedSubgraph (G : SimpleGraph V) (sub : Finset V) : Prop :=
  sub.Nonempty ∧ ∀ u ∈ sub, ∀ v ∈ sub,
    ∃ path : List V, PathInSubgraph G sub path ∧ path.head? = some u ∧ path.getLast? = some v

/-- `comp` is a connected component of the induced subgraph `G[ambient]`. -/
def IsComponentOf (G : SimpleGraph V) (ambient comp : Finset V) : Prop :=
  comp ⊆ ambient ∧ IsConnectedSubgraph G comp ∧
    ∀ u ∈ comp, ∀ v ∈ ambient, G.Adj u v → v ∈ comp

/-- A longest simple cycle in `G`. -/
def IsLongestCycle (G : SimpleGraph V) (cyc : List V) : Prop :=
  IsSimpleCycle G cyc ∧ ∀ other : List V, IsSimpleCycle G other → other.length ≤ cyc.length

/-- A simple cycle `cyc` is locally longest with respect to a component `comp` of `G - V(cyc)`. -/
def IsLocallyLongestCycle [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (cyc : List V) (comp : Finset V) : Prop :=
  IsSimpleCycle G cyc ∧ IsComponentOf G (Finset.univ \ cyc.toFinset) comp ∧
    ∀ (posA posB : Fin cyc.length) (path : List V),
      IsThroughPath G comp cyc[posA.val] cyc[posB.val] path →
        path.length - 1 ≤ cycleDist cyc.length posA.val posB.val

/-- Vertex `conn`-connectivity of `G`. -/
def IsVertexConnected [Fintype V] [DecidableEq V] (G : SimpleGraph V) (conn : ℕ) : Prop :=
  conn < Fintype.card V ∧ ∀ cut : Finset V, cut.card < conn →
    IsConnectedSubgraph G (Finset.univ \ cut)

/-- A fan of `width` simple paths from `src` to `target` hitting `target` only at their ends
and pairwise intersecting only at `src`. -/
def HasFanTo (G : SimpleGraph V) (src : V) (target : Finset V) (width : ℕ) : Prop :=
  ∃ paths : Fin width → List V,
    (∀ idx, IsSimplePath G (paths idx) ∧ 2 ≤ (paths idx).length ∧
      (paths idx).head? = some src ∧
      (∃ dst ∈ target, (paths idx).getLast? = some dst) ∧
      ∀ v ∈ (paths idx).dropLast, v ∉ target) ∧
    (∀ idxA idxB, idxA ≠ idxB → ∀ v, v ∈ paths idxA → v ∈ paths idxB → v = src)

/-- A `width`-triple system `(G, cyc, comp)`: `cyc` is locally longest w.r.t. component `comp` of
`G - V(cyc)` and every vertex of `comp` has a `width`-fan to `V(cyc)`. -/
def IsTripleSystem [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (cyc : List V) (comp : Finset V) (width : ℕ) : Prop :=
  IsLocallyLongestCycle G cyc comp ∧ ∀ v ∈ comp, HasFanTo G v cyc.toFinset width

end PathsAndCycles

/-- **Local Bondy's 1980 Longest-Cycle Conjecture for `k = 4` (all `n`)** (`Type 0` form). -/
def Claim.localBondyLongestCycleFour_proved : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cyc : List V) (comp : Finset V) (degBound : ℕ),
    IsTripleSystem G cyc comp 4 →
    (∀ v ∈ comp, degBound ≤ G.degree v) →
    Fintype.card V + 12 ≤ 5 * degBound →
    maxPathVertices G comp ≤ 3

/-- **Global Bondy's 1980 Longest-Cycle Conjecture for `k = 4` (all `n`)** (`Type 0` form). -/
def Claim.globalBondyLongestCycleFour_proved : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cyc : List V),
    IsVertexConnected G 4 →
    Fintype.card V + 12 ≤ 5 * G.minDegree →
    IsLongestCycle G cyc →
    ∀ path : List V, PathInSubgraph G (Finset.univ \ cyc.toFinset) path → path.length ≤ 3

/-- Universe-polymorphic local `4`-triple-system Bondy longest-cycle bound. -/
def Claim.local_bondy_longest_cycle_four : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {degBound : ℕ},
    IsTripleSystem G cyc comp 4 →
    (∀ v ∈ comp, degBound ≤ G.degree v) →
    Fintype.card V + 12 ≤ 5 * degBound →
    maxPathVertices G comp ≤ 3

/-- Universe-polymorphic path-level local `4`-triple-system Bondy longest-cycle bound. -/
def Claim.local_bondy_longest_cycle_four_path : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {comp : Finset V} {degBound : ℕ},
    IsTripleSystem G cyc comp 4 →
    (∀ v ∈ comp, degBound ≤ G.degree v) →
    Fintype.card V + 12 ≤ 5 * degBound →
    ∀ {path : List V}, PathInSubgraph G comp path → path.length ≤ 3

/-- Universe-polymorphic global `4`-connected Bondy longest-cycle bound (explicit degree bound). -/
def Claim.global_bondy_longest_cycle_four : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {degBound : ℕ},
    IsVertexConnected G 4 →
    (∀ v : V, degBound ≤ G.degree v) →
    Fintype.card V + 12 ≤ 5 * degBound →
    IsLongestCycle G cyc →
    ∀ path : List V, PathInSubgraph G (Finset.univ \ cyc.toFinset) path → path.length ≤ 3

/-- Universe-polymorphic global `maxPathVertices` Bondy longest-cycle bound. -/
def Claim.global_bondy_longest_cycle_four_maxPathVertices : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V} {degBound : ℕ},
    IsVertexConnected G 4 →
    (∀ v : V, degBound ≤ G.degree v) →
    Fintype.card V + 12 ≤ 5 * degBound →
    IsLongestCycle G cyc →
    maxPathVertices G (Finset.univ \ cyc.toFinset) ≤ 3

/-- Universe-polymorphic global minimum-degree Bondy longest-cycle bound (`G.minDegree`). -/
def Claim.global_bondy_longest_cycle_four_minDegree : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {cyc : List V},
    IsVertexConnected G 4 →
    Fintype.card V + 12 ≤ 5 * G.minDegree →
    IsLongestCycle G cyc →
    ∀ path : List V, PathInSubgraph G (Finset.univ \ cyc.toFinset) path → path.length ≤ 3

end TruthMines.Results.BondyLongestCycle

end
