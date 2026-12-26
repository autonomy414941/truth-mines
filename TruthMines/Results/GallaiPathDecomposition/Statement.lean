module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs

/-!
# Statements for Gallai's Path Decomposition Conjecture

Defines simple edge paths (`EdgePath`, `EdgePath.edgeFinset`, `EdgePath.ofAdj`), path covers and
path decompositions (`IsPathCoverOf`, `IsPathDecomp`), odd- and positive-even-degree vertex sets
(`oddDegVerts`, `evenPosDegVerts`), and the graph path number (`pathNumber`), together with the
eight settled headline bounds from `TruthMines.Results.GallaiPathDecomposition`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GallaiPathDecomposition

open SimpleGraph Finset

section CoreTypes

variable {V : Type*}

/-- A non-empty simple path in `G`, represented by its endpoints and a Mathlib `Walk.IsPath`
witness of positive length. -/
structure EdgePath (G : SimpleGraph V) where
  src : V
  dst : V
  walk : G.Walk src dst
  isPath : walk.IsPath
  nonempty : 0 < walk.length

/-- The edge finset of a simple path. -/
def EdgePath.edgeFinset [DecidableEq V] {G : SimpleGraph V} (p : EdgePath G) :
    Finset (Sym2 V) :=
  p.walk.edges.toFinset

/-- Single-edge path from an adjacency `G.Adj u v`. -/
def EdgePath.ofAdj {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) : EdgePath G where
  src := u
  dst := v
  walk := Walk.cons hadj Walk.nil
  isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj])
  nonempty := by simp

/-- A list of edge-disjoint simple paths in `G` whose edges partition a target edge set `edges`. -/
def IsPathCoverOf [DecidableEq V] {G : SimpleGraph V} (edges : Finset (Sym2 V))
    (parts : List (EdgePath G)) : Prop :=
  parts.Pairwise (fun p q => Disjoint p.edgeFinset q.edgeFinset) ∧
    ∀ e, e ∈ edges ↔ ∃ p ∈ parts, e ∈ p.edgeFinset

/-- A path decomposition of a finite simple graph `G`: pairwise edge-disjoint non-empty simple
paths partitioning `G.edgeFinset`. -/
def IsPathDecomp [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (parts : List (EdgePath G)) : Prop :=
  IsPathCoverOf G.edgeFinset parts

/-- Vertices of odd degree in `G`. -/
def oddDegVerts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter (fun v => Odd (G.degree v))

/-- Non-isolated vertices of even degree in `G`. -/
def evenPosDegVerts [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter (fun v => Even (G.degree v) ∧ 0 < G.degree v)

/-- The path number of a finite simple graph `G`: the minimum number of edge-disjoint simple paths
partitioning `G.edgeFinset`. -/
noncomputable def pathNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical
  refine Nat.find
    (p := fun k => ∃ parts : List (EdgePath G), IsPathDecomp G parts ∧ parts.length = k) ?_
  have hAux : ∀ (S : Finset (Sym2 V)), S ⊆ G.edgeFinset →
      ∃ parts : List (EdgePath G), IsPathCoverOf S parts ∧ parts.length = S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨[], ⟨List.Pairwise.nil, by simp⟩, rfl⟩
    | @insert e S hNotMem ih =>
      intro hSub
      have heG : e ∈ G.edgeFinset := hSub (Finset.mem_insert_self e S)
      have hSubS : S ⊆ G.edgeFinset := fun x hx => hSub (Finset.mem_insert_of_mem hx)
      rcases ih hSubS with ⟨parts, ⟨hPair, hCov⟩, hLen⟩
      have hSingle : ∃ p : EdgePath G, p.edgeFinset = {e} := by
        refine Sym2.inductionOn e (fun u v huv => ?_) heG
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
        exact ⟨EdgePath.ofAdj hadj, by simp [EdgePath.ofAdj, EdgePath.edgeFinset]⟩
      rcases hSingle with ⟨p, hp⟩
      refine ⟨p :: parts, ⟨?_, ?_⟩, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, hPair⟩
        intro q hq
        rw [hp, Finset.disjoint_singleton_left]
        intro hMem
        exact hNotMem ((hCov e).mpr ⟨q, hq, hMem⟩)
      · intro x
        rw [Finset.mem_insert, hCov x]
        simp [hp]
      · rw [List.length_cons, hLen, Finset.card_insert_of_notMem hNotMem]
  rcases hAux G.edgeFinset (Finset.Subset.refl _) with ⟨parts, hDec, hLen⟩
  exact ⟨G.edgeFinset.card, parts, hDec, hLen⟩

end CoreTypes

namespace Claim

/-- **Dean–Kouider (2000) Theorem 1:** every finite simple graph `G` satisfies
`pathNumber G ≤ (oddDegVerts G).card / 2 + (2 * (evenPosDegVerts G).card) / 3`. -/
def gallaiDeanKouiderPathBound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    pathNumber G ≤ (oddDegVerts G).card / 2 + (2 * (evenPosDegVerts G).card) / 3

/-- **Uniform Sub-Two-Thirds Bound for Regular Graphs (`d ≥ 4`, integer form):**
Every `d`-regular finite simple graph with `4 ≤ d` satisfies
`3456 * pathNumber G ≤ 2303 * Fintype.card V`. -/
def gallaiRegularPathBound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ}, 4 ≤ d → G.IsRegularOfDegree d →
    3456 * pathNumber G ≤ 2303 * Fintype.card V

/-- **Uniform Sub-Two-Thirds Bound for Regular Graphs (`d ≥ 4`, rational form):**
Every `d`-regular finite simple graph with `4 ≤ d` satisfies
`(pathNumber G : ℚ) ≤ (2 / 3 - 1 / 3456) * Fintype.card V`. -/
def gallaiRegularPathBoundRat.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ}, 4 ≤ d → G.IsRegularOfDegree d →
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / 3456) * (Fintype.card V : ℚ)

/-- **Uniform Sub-Two-Thirds Bound for Connected Regular Graphs (`n ≥ 4`, all degrees `d`):**
Every connected `d`-regular finite simple graph on at least four vertices satisfies
`3456 * pathNumber G ≤ 2303 * Fintype.card V`. -/
def gallaiConnectedRegularPathBound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ}, G.Connected → 4 ≤ Fintype.card V → G.IsRegularOfDegree d →
    3456 * pathNumber G ≤ 2303 * Fintype.card V

/-- **Explicit Bound for Six-Regular Graphs:**
Every 6-regular finite simple graph satisfies `37 * pathNumber G ≤ 24 * Fintype.card V`. -/
def gallaiSixRegularPathBound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 6 →
    37 * pathNumber G ≤ 24 * Fintype.card V

/-- **Explicit Bound for Eight-Regular Graphs:**
Every 8-regular finite simple graph satisfies `195 * pathNumber G ≤ 127 * Fintype.card V`. -/
def gallaiEightRegularPathBound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 8 →
    195 * pathNumber G ≤ 127 * Fintype.card V

/-- **Connected Bounded-Ratio Sub-Two-Thirds Bound:**
For every `ratio ≥ 1` and every connected finite simple graph `G` on `n ≥ 4` vertices with
`(G.maxDegree : ℚ) * n ≤ ratio * (2 * G.edgeFinset.card)`,
`(pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * n + 1`. -/
def gallaiConnectedBoundedRatioPathBound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ratio : ℚ}, 1 ≤ ratio → G.Connected → 4 ≤ Fintype.card V →
    (G.maxDegree : ℚ) * (Fintype.card V : ℚ) ≤ ratio * (2 * (G.edgeFinset.card : ℚ)) →
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * ratio ^ 2)) * (Fintype.card V : ℚ) + 1

/-- **Connected Bounded Maximum-Degree Sub-Two-Thirds Bound:**
For every `maxBound ≥ 1` and every connected finite simple graph `G` on `n ≥ 4` vertices with
`G.maxDegree ≤ maxBound`,
`(pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * maxBound ^ 2)) * n + 1`. -/
def gallaiConnectedBoundedMaxDegreePathBound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {maxBound : ℕ}, 1 ≤ maxBound → G.Connected → 4 ≤ Fintype.card V →
    G.maxDegree ≤ maxBound →
    (pathNumber G : ℚ) ≤ (2 / 3 - 1 / (120000 * (maxBound : ℚ) ^ 2)) * (Fintype.card V : ℚ) + 1

end Claim

end TruthMines.Results.GallaiPathDecomposition
