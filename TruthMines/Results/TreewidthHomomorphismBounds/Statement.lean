module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Statements for `log n`-Free `2^{O_k(n^{k-1})}` Bounded-Treewidth Homomorphism Distinguishability

Core public definitions (`homCount`, `TreeDecomposition`, `HasTreewidthAtMost`, `ColoredGraph`,
`coloredHomCount`, `k`-WL and pure `k`-WL colorings and distinguishability predicates, and
`twLogFreeWitnessBound`) and the four main `↔` claims for vertex-colored and uncolored simple graphs.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TreewidthHomomorphismBounds

/-- Number of graph homomorphisms `H →g G` between two finite simple graphs. -/
noncomputable def homCount {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card (H →g G)

/-- A Robertson–Seymour tree decomposition of width at most `k` of a simple graph `H`:
every bag has size at most `k + 1`, every vertex and edge of `H` lies in at least one bag,
and for every vertex `v` of `H`, the nodes whose bags contain `v` induce a connected subgraph
of the decomposition tree. -/
structure TreeDecomposition (k : ℕ) {W : Type*} (H : SimpleGraph W) where
  Node : Type
  [instFintype : Fintype Node]
  [instDecidableEq : DecidableEq Node]
  tree : SimpleGraph Node
  isTree : tree.IsTree
  bag : Node → Finset W
  vertex_mem : ∀ v : W, ∃ t : Node, v ∈ bag t
  edge_mem : ∀ {u v : W}, H.Adj u v → ∃ t : Node, u ∈ bag t ∧ v ∈ bag t
  bag_connected : ∀ v : W, (tree.induce {t : Node | v ∈ bag t}).Connected
  width_le : ∀ t : Node, (bag t).card ≤ k + 1

attribute [instance] TreeDecomposition.instFintype TreeDecomposition.instDecidableEq

/-- `HasTreewidthAtMost k H` asserts that `H` admits a finite tree decomposition of width `≤ k`. -/
def HasTreewidthAtMost (k : ℕ) {W : Type*} (H : SimpleGraph W) : Prop :=
  Nonempty (TreeDecomposition k H)

/-- Atomic equality-and-adjacency type of a `k`-tuple in a simple graph. -/
def TupleAtp (k : ℕ) : Type :=
  Fin k → Fin k → Bool × Bool

/-- Atomic equality-and-adjacency profile of a candidate vertex `x` against a `k`-tuple. -/
def ExtAtp (k : ℕ) : Type :=
  Fin k → Bool × Bool

/-- `tupleAtp G w` records `(decide (w i = w j), decide (G.Adj (w i) (w j)))` for `i, j : Fin k`. -/
noncomputable def tupleAtp {V : Type*} {k : ℕ} (G : SimpleGraph V) (w : Fin k → V) :
    TupleAtp k := by
  classical
  exact fun i j => (decide (w i = w j), decide (G.Adj (w i) (w j)))

/-- `extAtp G w x` records `(decide (w i = x), decide (G.Adj (w i) x))` for `i : Fin k`. -/
noncomputable def extAtp {V : Type*} {k : ℕ} (G : SimpleGraph V) (w : Fin k → V) (x : V) :
    ExtAtp k := by
  classical
  exact fun i => (decide (w i = x), decide (G.Adj (w i) x))

/-- Color tree produced at round `t` of `k`-dimensional Weisfeiler–Leman (`k ≥ 1`). -/
def KWLColor (k : ℕ) : ℕ → Type
  | 0 => TupleAtp k
  | t + 1 => KWLColor k t × Multiset (ExtAtp k × (Fin k → KWLColor k t))

/-- Round-`t` `k`-WL color assigned to a `k`-tuple `w : Fin k → V` in `G`. -/
noncomputable def kwlColor (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (t : ℕ) → (Fin k → V) → KWLColor k t
  | 0, w => tupleAtp G w
  | t + 1, w =>
      (kwlColor k G t w,
       Finset.univ.val.map (fun x : V =>
         (extAtp G w x, fun j : Fin k => kwlColor k G t (Function.update w j x))))

/-- Two graphs `G₁` and `G₂` are distinguished by `k`-WL at round `t` if some `k`-WL color
occurs with different multiplicities in `V₁^k` and `V₂^k`. -/
def kwlDistinguishableAt (k t : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop := by
  classical
  exact ∃ c : KWLColor k t,
    (Finset.univ.filter (fun u : Fin k → V₁ => kwlColor k G₁ t u = c)).card ≠
      (Finset.univ.filter (fun v : Fin k → V₂ => kwlColor k G₂ t v = c)).card

/-- Two graphs `G₁` and `G₂` are distinguished by `k`-WL if they are distinguished at some
finite refinement round `t : ℕ`. -/
def kwlDistinguishable (k : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  ∃ t : ℕ, kwlDistinguishableAt k t G₁ G₂

/-- Pure tuple-replacement `k`-WL color tree (omitting the explicit `(k + 1)`-extension atomic
profile, as written for `k ≥ 2` in Immerman–Lander 1990 and Simon Döring & Daniel Neuen
`arXiv:2609.17364`). -/
def PureKWLColor (k : ℕ) : ℕ → Type
  | 0 => TupleAtp k
  | t + 1 => PureKWLColor k t × Multiset (Fin k → PureKWLColor k t)

/-- Round-`t` pure tuple-replacement `k`-WL coloring. -/
noncomputable def pureKwlColor (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (t : ℕ) → (Fin k → V) → PureKWLColor k t
  | 0, w => tupleAtp G w
  | t + 1, w =>
      (pureKwlColor k G t w,
       Finset.univ.val.map (fun x : V =>
         fun j : Fin k => pureKwlColor k G t (Function.update w j x)))

/-- Pure tuple-replacement `k`-WL distinguishability at round `t`. -/
def pureKwlDistinguishableAt (k t : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop := by
  classical
  exact ∃ c : PureKWLColor k t,
    (Finset.univ.filter (fun u : Fin k → V₁ => pureKwlColor k G₁ t u = c)).card ≠
      (Finset.univ.filter (fun v : Fin k → V₂ => pureKwlColor k G₂ t v = c)).card

/-- Pure tuple-replacement `k`-WL distinguishability across all finite rounds. -/
def pureKwlDistinguishable (k : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  ∃ t : ℕ, pureKwlDistinguishableAt k t G₁ G₂

/-- A finite simple graph equipped with a vertex coloring `color : V → ℕ`. -/
structure ColoredGraph (V : Type*) where
  graph : SimpleGraph V
  color : V → ℕ

/-- Number of color-preserving graph homomorphisms from `H` to `G`. -/
noncomputable def coloredHomCount {W V : Type*} [Fintype W] [Fintype V]
    (H : ColoredGraph W) (G : ColoredGraph V) : ℕ :=
  Nat.card {φ : H.graph →g G.graph // ∀ u : W, G.color (φ u) = H.color u}

/-- Colored round-`0` atomic type of a `k`-tuple: vertex colors plus pairwise equality/adjacency. -/
def ColoredTupleAtp (k : ℕ) : Type :=
  (Fin k → ℕ) × TupleAtp k

/-- Colored `(k + 1)`-extension atomic profile of a candidate vertex `x` against `w`. -/
def ColoredExtAtp (k : ℕ) : Type :=
  ℕ × ExtAtp k

/-- Colored atomic type of `w : Fin k → V` in `G`. -/
noncomputable def coloredTupleAtp {V : Type*} {k : ℕ} (G : ColoredGraph V) (w : Fin k → V) :
    ColoredTupleAtp k :=
  (fun i => G.color (w i), tupleAtp G.graph w)

/-- Colored extension profile of `x : V` against `w : Fin k → V` in `G`. -/
noncomputable def coloredExtAtp {V : Type*} {k : ℕ} (G : ColoredGraph V) (w : Fin k → V)
    (x : V) : ColoredExtAtp k :=
  (G.color x, extAtp G.graph w x)

/-- Color tree for `(k + 1)`-extension-augmented `k`-WL on vertex-colored graphs. -/
def ColoredKWLColor (k : ℕ) : ℕ → Type
  | 0 => ColoredTupleAtp k
  | t + 1 => ColoredKWLColor k t × Multiset (ColoredExtAtp k × (Fin k → ColoredKWLColor k t))

/-- Round-`t` `(k + 1)`-extension-augmented `k`-WL coloring on a vertex-colored graph. -/
noncomputable def coloredKwlColor (k : ℕ) {V : Type*} [Fintype V] (G : ColoredGraph V) :
    (t : ℕ) → (Fin k → V) → ColoredKWLColor k t
  | 0, w => coloredTupleAtp G w
  | t + 1, w =>
      (coloredKwlColor k G t w,
       Finset.univ.val.map (fun x : V =>
         (coloredExtAtp G w x,
          fun j : Fin k => coloredKwlColor k G t (Function.update w j x))))

/-- Distinguishability at round `t` for `coloredKwlColor`. -/
def coloredKwlDistinguishableAt (k t : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) : Prop := by
  classical
  exact ∃ c : ColoredKWLColor k t,
    (Finset.univ.filter (fun u : Fin k → V₁ => coloredKwlColor k G₁ t u = c)).card ≠
      (Finset.univ.filter (fun v : Fin k → V₂ => coloredKwlColor k G₂ t v = c)).card

/-- Distinguishability across all finite rounds for `coloredKwlColor`. -/
def coloredKwlDistinguishable (k : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) : Prop :=
  ∃ t : ℕ, coloredKwlDistinguishableAt k t G₁ G₂

/-- Pure tuple-replacement `k`-WL color tree on vertex-colored graphs (`k ≥ 2`). -/
def ColoredPureKWLColor (k : ℕ) : ℕ → Type
  | 0 => ColoredTupleAtp k
  | t + 1 => ColoredPureKWLColor k t × Multiset (Fin k → ColoredPureKWLColor k t)

/-- Round-`t` pure tuple-replacement `k`-WL coloring on a vertex-colored graph (`k ≥ 2`). -/
noncomputable def coloredPureKwlColor (k : ℕ) {V : Type*} [Fintype V] (G : ColoredGraph V) :
    (t : ℕ) → (Fin k → V) → ColoredPureKWLColor k t
  | 0, w => coloredTupleAtp G w
  | t + 1, w =>
      (coloredPureKwlColor k G t w,
       Finset.univ.val.map (fun x : V =>
         fun j : Fin k => coloredPureKwlColor k G t (Function.update w j x)))

/-- Distinguishability at round `t` for `coloredPureKwlColor`. -/
def coloredPureKwlDistinguishableAt (k t : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) : Prop := by
  classical
  exact ∃ c : ColoredPureKWLColor k t,
    (Finset.univ.filter (fun u : Fin k → V₁ => coloredPureKwlColor k G₁ t u = c)).card ≠
      (Finset.univ.filter (fun v : Fin k → V₂ => coloredPureKwlColor k G₂ t v = c)).card

/-- Distinguishability across all finite rounds for `coloredPureKwlColor`. -/
def coloredPureKwlDistinguishable (k : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) : Prop :=
  ∃ t : ℕ, coloredPureKwlDistinguishableAt k t G₁ G₂

/-- `log n`-free witness-order upper bound `k^{12 n^{k-1}}` for `k`-WL and treewidth-`k`
homomorphism distinguishability on graphs of order at most `n`. -/
def twLogFreeWitnessBound (n k : ℕ) : ℕ :=
  k ^ (12 * n ^ (k - 1))


/-! ## Claims -/

/-- `log n`-free quantitative Dvořák–Weisfeiler–Leman equivalence for vertex-colored finite simple
graphs under `(k + 1)`-extension-augmented `k`-WL (`k ≥ 2`), with witnessing graph order bounded
by `twLogFreeWitnessBound n k = k^{12 n^{k-1}}`. -/
def Claim.coloredKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le : Prop :=
  ∀ {n k : ℕ}, 2 ≤ k →
    ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
      (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂),
      Fintype.card V₁ ≤ n → Fintype.card V₂ ≤ n →
      (coloredKwlDistinguishable k G₁ G₂ ↔
        ∃ (m : ℕ) (H : ColoredGraph (Fin m)),
          HasTreewidthAtMost k H.graph ∧ m ≤ twLogFreeWitnessBound n k ∧
            coloredHomCount H G₁ ≠ coloredHomCount H G₂)

/-- `log n`-free quantitative Dvořák–Weisfeiler–Leman equivalence for vertex-colored finite simple
graphs under pure tuple-replacement `k`-WL (`k ≥ 2`), with witnessing graph order bounded by
`twLogFreeWitnessBound n k = k^{12 n^{k-1}}`. -/
def Claim.coloredPureKwlDistinguishable_iff_exists_treewidth_coloredHom_ne_le : Prop :=
  ∀ {n k : ℕ}, 2 ≤ k →
    ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
      (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂),
      Fintype.card V₁ ≤ n → Fintype.card V₂ ≤ n →
      (coloredPureKwlDistinguishable k G₁ G₂ ↔
        ∃ (m : ℕ) (H : ColoredGraph (Fin m)),
          HasTreewidthAtMost k H.graph ∧ m ≤ twLogFreeWitnessBound n k ∧
            coloredHomCount H G₁ ≠ coloredHomCount H G₂)

/-- `log n`-free quantitative Dvořák–Weisfeiler–Leman equivalence for uncolored finite simple
graphs under `(k + 1)`-extension-augmented `k`-WL (`k ≥ 2`), with witnessing graph order bounded
by `twLogFreeWitnessBound n k = k^{12 n^{k-1}}`. -/
def Claim.kwlDistinguishable_iff_exists_treewidth_hom_ne_le : Prop :=
  ∀ {n k : ℕ}, 2 ≤ k →
    ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      Fintype.card V₁ ≤ n → Fintype.card V₂ ≤ n →
      (kwlDistinguishable k G₁ G₂ ↔
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          HasTreewidthAtMost k H ∧ m ≤ twLogFreeWitnessBound n k ∧
            homCount H G₁ ≠ homCount H G₂)

/-- `log n`-free quantitative Dvořák–Weisfeiler–Leman equivalence for uncolored finite simple
graphs under pure tuple-replacement `k`-WL (`k ≥ 2`), with witnessing graph order bounded by
`twLogFreeWitnessBound n k = k^{12 n^{k-1}}`. -/
def Claim.pureKwlDistinguishable_iff_exists_treewidth_hom_ne_le : Prop :=
  ∀ {n k : ℕ}, 2 ≤ k →
    ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      Fintype.card V₁ ≤ n → Fintype.card V₂ ≤ n →
      (pureKwlDistinguishable k G₁ G₂ ↔
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          HasTreewidthAtMost k H ∧ m ≤ twLogFreeWitnessBound n k ∧
            homCount H G₁ ≠ homCount H G₂)

end TruthMines.Results.TreewidthHomomorphismBounds
