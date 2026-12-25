module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Incremental `dynamic-LOCAL` 3-Coloring of Unrooted Trees

Clean-room definitions for the incremental `dynamic-LOCAL` model of distributed and dynamic
graph algorithms (Akbari, Eslami, Lievonen, Melnyk, Särkijärvi, and Suomela, *ICALP 2023*,
§2; Bourreau, Casagrande, Göttlicher, and Karunattillam, `arXiv:2610.19710`, §2) specialized
to proper 3-coloring of incrementally constructed forests and unrooted trees.
-/

@[expose] public section

namespace TruthMines.Results.DynamicLocalTreeColoring

/-- Symmetric single-edge graph on `Fin n` with sole undirected edge `{u, w}` (`u ≠ w`). -/
def singleEdgeGraph {n : ℕ} (u w : Fin n) (hne : u ≠ w) : SimpleGraph (Fin n) where
  Adj a b := (a = u ∧ b = w) ∨ (a = w ∧ b = u)
  symm := ⟨fun _ _ h =>
    h.elim (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl⟩

/-- An active acyclic graph (forest of unrooted trees) on an active subset of `Fin n`. -/
structure DynamicForestState (n : ℕ) where
  verts : Finset (Fin n)
  graph : SimpleGraph (Fin n)
  edge_mem : ∀ ⦃u w : Fin n⦄, graph.Adj u w → u ∈ verts ∧ w ∈ verts
  acyclic : graph.IsAcyclic

/-- Initial empty graph `G_0 = (∅, ∅)` at step `0` of a `dynamic-LOCAL` execution. -/
def DynamicForestState.empty (n : ℕ) : DynamicForestState n where
  verts := ∅
  graph := ⊥
  edge_mem _ _ h := False.elim h
  acyclic _ p hp := by
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | @cons _ b _ h _ => exact False.elim h

/-- A single incremental adversarial modification from forest state `S`, adding either
one isolated vertex or one forest-preserving edge between active vertices. -/
inductive ForestStep {n : ℕ} (S : DynamicForestState n) : Type
  | addVertex (v : Fin n) (hv : v ∉ S.verts) : ForestStep S
  | addEdge (u w : Fin n) (hu : u ∈ S.verts) (hw : w ∈ S.verts) (hne : u ≠ w)
      (hadj : ¬ S.graph.Adj u w)
      (hacyc : (S.graph ⊔ singleEdgeGraph u w hne).IsAcyclic) : ForestStep S

/-- Resulting forest state after applying one incremental step `s` to `S`. -/
def ForestStep.apply {n : ℕ} {S : DynamicForestState n} :
    ForestStep S → DynamicForestState n
  | .addVertex v _ =>
    { verts := insert v S.verts
      graph := S.graph
      edge_mem := fun _ _ h =>
        ⟨Finset.mem_insert_of_mem (S.edge_mem h).1,
         Finset.mem_insert_of_mem (S.edge_mem h).2⟩
      acyclic := S.acyclic }
  | .addEdge u w hu hw hne _ hacyc =>
    { verts := S.verts
      graph := S.graph ⊔ singleEdgeGraph u w hne
      edge_mem := fun _ _ h => by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact S.edge_mem h
        · exact ⟨hu, hw⟩
        · exact ⟨hw, hu⟩
      acyclic := hacyc }

/-- Inductive causal derivation witnessing how a `DynamicForestState n` was reached from `G_0`. -/
inductive ForestTrace (n : ℕ) : DynamicForestState n → Type
  | init : ForestTrace n (DynamicForestState.empty n)
  | snoc {S : DynamicForestState n} (t : ForestTrace n S) (s : ForestStep S) :
      ForestTrace n s.apply

/-- Full causal history `G_0, G_1, …, G_k` of incremental forest modifications on `Fin n`. -/
structure ForestHistory (n : ℕ) where
  state : DynamicForestState n
  trace : ForestTrace n state

/-- Empty causal history starting at `G_0 = (∅, ∅)`. -/
def ForestHistory.init (n : ℕ) : ForestHistory n :=
  ⟨DynamicForestState.empty n, .init⟩

/-- Extend causal history `P` by one valid single-vertex or single-edge addition `s`. -/
def ForestHistory.snoc {n : ℕ} (P : ForestHistory n) (s : ForestStep P.state) :
    ForestHistory n :=
  ⟨s.apply, .snoc P.trace s⟩

/-- Prefix relation `P ≼ Q` on incremental forest histories (`Q` is obtained from `P`
by zero or more further single-vertex or single-edge additions). -/
inductive ForestHistory.IsPrefixOf {n : ℕ} (P : ForestHistory n) :
    ForestHistory n → Prop
  | refl : P.IsPrefixOf P
  | step {Q : ForestHistory n} (s : ForestStep Q.state) :
      P.IsPrefixOf Q → P.IsPrefixOf (Q.snoc s)

/-- A completed history spans a single connected `n`-vertex unrooted tree when all `n`
vertices are active and the resulting graph is a tree (`Connected ∧ IsAcyclic`). -/
def ForestHistory.SpansUnrootedTree {n : ℕ} (Q : ForestHistory n) : Prop :=
  Q.state.verts = Finset.univ ∧ Q.state.graph.IsTree

/-- A history `P` is a valid prefix of a single connected `n`-vertex unrooted tree if it
can be completed by further valid node/edge insertions to a spanning unrooted tree. -/
def ForestHistory.ExtendsToUnrootedTree {n : ℕ} (P : ForestHistory n) : Prop :=
  ∃ Q : ForestHistory n, P.IsPrefixOf Q ∧ Q.SpansUnrootedTree

/-- Membership `x ∈ B_G(v, T)`: `v` and `x` are active vertices connected by a walk of
length at most `T` in `S.graph`. -/
def WithinDist {n : ℕ} (S : DynamicForestState n) (T : ℕ) (v x : Fin n) : Prop :=
  v ∈ S.verts ∧ x ∈ S.verts ∧ ∃ p : S.graph.Walk v x, p.length ≤ T

/-- Radius-`T` induced neighborhood agreement `G_i[B(v, T)] = G_{i-1}[B(v, T)]`:
`v` is active in both `S` and `S'`, its radius-`T` vertex ball is unchanged, and
adjacencies inside `B(v, T)` are unchanged. -/
def NeighborhoodUnchanged {n : ℕ} (T : ℕ) (S S' : DynamicForestState n) (v : Fin n) : Prop :=
  v ∈ S.verts ∧ v ∈ S'.verts ∧
    (∀ x : Fin n, WithinDist S T v x ↔ WithinDist S' T v x) ∧
    (∀ x y : Fin n, WithinDist S T v x → WithinDist S T v y →
      (S.graph.Adj x y ↔ S'.graph.Adj x y))

/-- Proper 3-coloring predicate on active vertices of `S`. -/
def IsProperThreeColoring {n : ℕ} (S : DynamicForestState n) (c : Fin n → Fin 3) : Prop :=
  ∀ ⦃u w : Fin n⦄, u ∈ S.verts → w ∈ S.verts → S.graph.Adj u w → c u ≠ c w

/-- A deterministic `dynamic-LOCAL` 3-coloring algorithm of locality `T` on `n`-vertex
incremental forests (allowing centralized global knowledge of `n`, unique vertex IDs,
and the entire causal insertion history `P`). -/
structure DynamicLocalThreeColorAlg (n T : ℕ) where
  color : ForestHistory n → Fin n → Fin 3
  proper : ∀ P : ForestHistory n, IsProperThreeColoring P.state (color P)
  local_update : ∀ (P : ForestHistory n) (s : ForestStep P.state) (v : Fin n),
    v ∈ P.state.verts → NeighborhoodUnchanged T P.state s.apply v →
      color (P.snoc s) v = color P v

/-- A deterministic `dynamic-LOCAL` 3-coloring algorithm of locality `T` restricted
solely to incremental histories that extend to a single connected `n`-vertex unrooted tree. -/
structure DynamicLocalConnectedTreeAlg (n T : ℕ) where
  color : ∀ P : ForestHistory n, P.ExtendsToUnrootedTree → Fin n → Fin 3
  proper : ∀ (P : ForestHistory n) (hP : P.ExtendsToUnrootedTree),
    IsProperThreeColoring P.state (color P hP)
  local_update : ∀ (P : ForestHistory n) (s : ForestStep P.state)
    (hP : P.ExtendsToUnrootedTree) (hPs : (P.snoc s).ExtendsToUnrootedTree) (v : Fin n),
    v ∈ P.state.verts → NeighborhoodUnchanged T P.state s.apply v →
      color (P.snoc s) hPs v = color P hP v

/-- Restriction of a `DynamicLocalThreeColorAlg` to tree-completable histories. -/
def DynamicLocalThreeColorAlg.toConnectedTreeAlg {n T : ℕ}
    (A : DynamicLocalThreeColorAlg n T) : DynamicLocalConnectedTreeAlg n T where
  color P _ := A.color P
  proper P _ := A.proper P
  local_update P s _ _ v hv hU := A.local_update P s v hv hU

/-- Iterated base-2 exponential tower `exp2Tower 0 = 8`, `exp2Tower (k + 1) = 2 ^ exp2Tower k`,
counting raw colorless-interior profiles of depth `k` and governing the `Ω(log* n)` locality
threshold for `dynamic-LOCAL` 3-coloring of unrooted trees. -/
def exp2Tower : ℕ → ℕ
  | 0 => 8
  | k + 1 => 2 ^ exp2Tower k

/-- **Forest-to-tree completion**: every valid incremental forest history on `Fin n` (`n ≥ 1`)
can be completed by subsequent valid single-vertex and single-edge additions to a single
connected `n`-vertex unrooted tree. -/
def Claim.exists_tree_completion : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ P : ForestHistory n, P.ExtendsToUnrootedTree

/-- **Model satisfiability / non-vacuity witness (`T = n`)**: for every `n : ℕ`, locality
radius `T = n` admits a valid deterministic `dynamic-LOCAL` 3-coloring algorithm on all
`n`-vertex incremental forests. -/
def Claim.nonempty_dynamicLocalThreeColorAlg_self : Prop :=
  ∀ n : ℕ, Nonempty (DynamicLocalThreeColorAlg n n)

/-- **Quantitative $\Omega(\log^* n)$ locality lower bound for `dynamic-LOCAL` 3-coloring of
unrooted trees**: if `Nonempty (DynamicLocalConnectedTreeAlg n T)` (`n ≥ 1`), then
`n < exp2Tower (T + 2)`. -/
def Claim.dynamic_tree_three_coloring_tower_lower_bound : Prop :=
  ∀ {n T : ℕ}, 0 < n → Nonempty (DynamicLocalConnectedTreeAlg n T) → n < exp2Tower (T + 2)

/-- **Negative resolution of $O(1)$-locality `dynamic-LOCAL` 3-coloring of unrooted trees**
(Suomela, October 2026). -/
def Claim.no_constant_locality_dynamic_tree_three_coloring : Prop :=
  ∀ T : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    IsEmpty (DynamicLocalConnectedTreeAlg n T) ∧
    IsEmpty (DynamicLocalThreeColorAlg n T)

end TruthMines.Results.DynamicLocalTreeColoring
