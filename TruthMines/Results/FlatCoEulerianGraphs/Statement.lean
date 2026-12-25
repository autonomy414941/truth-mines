module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Statements for Flat Co-Eulerian Graphs over `𝔽₂`

Defines Eulerian, co-Eulerian, and flat co-Eulerian finite simple graphs over `𝔽₂`, the `𝔽₂`
adjacency matrix and column space (`adjMatrixZ2`, `colSpace`), and canonical local blocks
(`bipartiteStep`, `bipartiteLeftComponent`, `localBlock`, `localBlocks`, `localBlockCount`,
`dist2`), together with the settled structural and non-existence claims for Conjecture 4.7 of
Shahn Majid (`arXiv:2611.39915v1`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.FlatCoEulerianGraphs

open SimpleGraph

section GraphDefs

variable {V : Type*}

/-- The finset of common neighbours of `u` and `v` in `G`. -/
abbrev commonNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- The finset of common neighbours of `u`, `v`, and `w` in `G`. -/
abbrev tripleNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (u v w : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v ∩ G.neighborFinset w

/-- A finite simple graph is Eulerian if every vertex has even degree. -/
def IsEulerian (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∀ u : V, Even (G.neighborFinset u).card

/-- A finite simple graph is co-Eulerian if every pair of distinct vertices has evenly many
common neighbours. -/
def IsCoEulerian (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V] : Prop :=
  ∀ u v : V, u ≠ v → Even (commonNeighbors G u v).card

/-- The `𝔽₂`-valued flatness test functional appearing in the composition of parallel transport
across two consecutive edges `x ~ v ~ b`, evaluated at `y ∈ N(x)` and `c ∈ N(b)`. -/
def flatTripleTest (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (x y c v : V) : ZMod 2 :=
  (if v = y then 1 else 0) +
    (if v = c then 0 else 1) *
      (((tripleNeighbors G v y c).card : ZMod 2) + (if G.Adj x c then 1 else 0))

/-- A finite simple graph is flat co-Eulerian if it is co-Eulerian and `flatTripleTest G x y c v`
is independent of the intermediate common neighbour `v ∈ N(x) ∩ N(b)` for all edges `x ~ y` and
`b ~ c`. -/
def IsFlatCoEulerian (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V] :
    Prop :=
  IsCoEulerian G ∧
    ∀ x y b c : V, G.Adj x y → G.Adj b c →
      ∀ v w : V, v ∈ commonNeighbors G x b → w ∈ commonNeighbors G x b →
        flatTripleTest G x y c v = flatTripleTest G x y c w

/-- The adjacency matrix of `G` over `ZMod 2`. -/
def adjMatrixZ2 (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V (ZMod 2) :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

/-- The column space of `adjMatrixZ2 G` over `ZMod 2`. -/
abbrev colSpace (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Submodule (ZMod 2) (V → ZMod 2) :=
  LinearMap.range (adjMatrixZ2 G).mulVecLin

/-- One step of the symmetric bipartite adjacency between the neighbour sets `N(x)` and `N(w)`. -/
def bipartiteStep (G : SimpleGraph V) (x w : V)
    (p q : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}) : Prop :=
  match p, q with
  | Sum.inl u, Sum.inr z => G.Adj u.1 z.1
  | Sum.inr z, Sum.inl u => G.Adj u.1 z.1
  | _, _ => False

/-- The left (`N(x)`) projection of the bipartite connected component containing `p`. -/
noncomputable def bipartiteLeftComponent (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (x w : V) (p : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}) : Finset V :=
  letI := Classical.propDecidable
  (G.neighborFinset x).filter fun u =>
    ∃ hu : G.Adj x u, Relation.ReflTransGen (bipartiteStep G x w) p (Sum.inl ⟨u, hu⟩)

/-- The canonical local block of a neighbour `u ∈ N(x)` under the bipartite step relation
`bipartiteStep G x x` (and `∅` for `u ∉ N(x)`). -/
noncomputable def localBlock (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (x u : V) : Finset V :=
  if hu : G.Adj x u then
    bipartiteLeftComponent G x x (Sum.inl ⟨u, hu⟩)
  else
    ∅

/-- The canonical partition of `N(x)` into local blocks. -/
noncomputable def localBlocks (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (x : V) : Finset (Finset V) :=
  (G.neighborFinset x).image (localBlock G x)

/-- The number of canonical local blocks in `N(x)`. -/
noncomputable def localBlockCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (x : V) : ℕ :=
  (localBlocks G x).card

/-- The set of vertices at distance two from `x`. -/
def dist2 (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V] (x : V) :
    Finset V :=
  Finset.univ.filter (fun w => w ≠ x ∧ ¬ G.Adj x w ∧ (commonNeighbors G x w).Nonempty)

end GraphDefs

/-- No connected flat co-Eulerian graph on `Fin n` with odd `3 ≤ n < 29` exists. -/
def Claim.noOddOrderFlatCoEulerianLtTwentyNine : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Odd n → 3 ≤ n → n < 29 → G.Connected → ¬ IsFlatCoEulerian G

/-- Every connected odd-order `r`-regular flat co-Eulerian graph on `Fin n` (`n ≥ 3`) satisfies
`r + 2 ≤ rank(A)` and `2 * r + 5 ≤ n`. -/
def Claim.oddOrderFlatCoEulerianRankBound : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Odd n → 3 ≤ n → G.Connected → IsFlatCoEulerian G → G.IsRegularOfDegree r →
      r + 2 ≤ Module.finrank (ZMod 2) (colSpace G) ∧ 2 * r + 5 ≤ n

/-- Universal Two-Block Even-Order Theorem on `Fin n`. -/
def Claim.twoBlockFlatCoEulerianEvenOrder : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n),
    G.Connected → IsFlatCoEulerian G → IsEulerian G → localBlockCount G x = 2 → Even n

/-- Locally triangle-free odd-order `r`-regular flat co-Eulerian graph bound on `Fin n`. -/
def Claim.triangleFreeOddOrderFlatCoEulerianBound : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n),
    Odd n → 3 ≤ n → G.Connected → IsFlatCoEulerian G → G.IsRegularOfDegree r →
    (∀ u ∈ G.neighborFinset x, ∀ v ∈ G.neighborFinset x, ¬ G.Adj u v) →
      4 * r - 3 ≤ n ∧ 29 ≤ n

/-- Unified All-Touching Block Theorem over arbitrary finite vertex types `V : Type u`. -/
def Claim.all_dist2_touch_block_even_order.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj],
    G.Connected → IsFlatCoEulerian G → IsEulerian G →
    ∀ {x : V} {P : Finset V}, P ∈ localBlocks G x →
    (∀ w ∈ dist2 G x, (P.filter (G.Adj w)).Nonempty) →
    (∀ z : V, z ≠ x → ¬ G.Adj x z → z ∈ dist2 G x) ∧
    Odd (dist2 G x).card ∧
    Even (Fintype.card V)

/-- Universal Two-Block Even-Order Theorem over arbitrary finite vertex types `V : Type u`. -/
def Claim.two_block_flat_coeulerian_even_order.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj],
    G.Connected → IsFlatCoEulerian G → IsEulerian G →
    ∀ {x : V}, localBlockCount G x = 2 → Even (Fintype.card V)

/-- General structural lower bounds over arbitrary finite vertex types `V : Type u`. -/
def Claim.odd_order_flat_coeulerian_rank_and_order_bound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj],
    G.Connected → IsFlatCoEulerian G →
    Odd (Fintype.card V) → 3 ≤ Fintype.card V →
    ∀ {r : ℕ}, G.IsRegularOfDegree r → ∀ x : V,
    8 ≤ r ∧
    4 ∣ r ∧
    4 ≤ localBlockCount G x ∧
    r + 2 ≤ Module.finrank (ZMod 2) (colSpace G) ∧
    2 * r + 5 ≤ Fintype.card V

/-- Locally triangle-free odd-order bound over arbitrary finite vertex types `V : Type u`. -/
def Claim.odd_order_triangle_free_flat_coeulerian_bound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj],
    G.Connected → IsFlatCoEulerian G →
    Odd (Fintype.card V) → 3 ≤ Fintype.card V →
    ∀ {r : ℕ}, G.IsRegularOfDegree r → ∀ {x : V},
    (∀ u ∈ G.neighborFinset x, ∀ v ∈ G.neighborFinset x, ¬ G.Adj u v) →
    4 * r - 3 ≤ Fintype.card V ∧ 29 ≤ Fintype.card V

/-- Main Non-Existence Theorem over arbitrary finite vertex types `V : Type u`: every connected
odd-order flat co-Eulerian graph on at least three vertices has at least `29` vertices. -/
def Claim.no_odd_order_flat_coeulerian_lt_29.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj],
    G.Connected → IsFlatCoEulerian G →
    Odd (Fintype.card V) → 3 ≤ Fintype.card V →
    29 ≤ Fintype.card V

/-- Non-vacuity witness: every complete graph `K_{2m}` with `m ≥ 1` is connected and flat
co-Eulerian. -/
def Claim.completeGraph_even_flat_coeulerian_witness : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (⊤ : SimpleGraph (Fin (2 * m))).Connected ∧
    IsFlatCoEulerian (⊤ : SimpleGraph (Fin (2 * m)))

end TruthMines.Results.FlatCoEulerianGraphs
