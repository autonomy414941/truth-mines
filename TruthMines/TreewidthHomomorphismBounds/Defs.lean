module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Bounded-Treewidth Homomorphism Distinguishability and `k`-Dimensional Weisfeiler–Leman

Core definitions for bounded-treewidth graph homomorphism distinguishability and the
`k`-dimensional Weisfeiler–Leman (`k`-WL) refinement hierarchy on vertex-colored (`ColoredGraph`)
and uncolored (`SimpleGraph`) finite simple graphs:

* `homCount H G` and `coloredHomCount H G`: homomorphism and color-preserving homomorphism counts.
* `TreeDecomposition k H` and `HasTreewidthAtMost k H`: standard Robertson–Seymour tree
  decompositions of width at most `k` (every bag has cardinality at most `k + 1`).
* `kwlColor` / `pureKwlColor` and `coloredKwlColor` / `coloredPureKwlColor`: `(k + 1)`-extension-
  augmented and pure tuple-replacement `k`-dimensional Weisfeiler–Leman colorings, together with
  exact round-by-round distinguishability equivalences for all `k ≥ 2`.
* `twLogFreeWitnessBound n k := k ^ (12 * n ^ (k - 1))`: `log n`-free `2^{O_k(n^{k-1})}` upper
  bound on the minimum order `|V(H)|` of a witnessing graph `H` of treewidth at most `k` (`k ≥ 2`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.TreewidthHomomorphismBounds

/-! ## Graph Homomorphism Counts and Treewidth -/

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

/-! ## `k`-Dimensional Weisfeiler–Leman (`k`-WL) Refinement -/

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

/-! ## Pure Tuple-Replacement `k`-WL Formulation (`k ≥ 2`) and Exact Equivalence -/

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

/-- Extract the underlying round-`0` atomic type from a `PureKWLColor`. -/
def pureKwlBase {k : ℕ} : {t : ℕ} → PureKWLColor k t → TupleAtp k
  | 0, c => c
  | _ + 1, c => pureKwlBase c.1

lemma pureKwlBase_pureKwlColor {k : ℕ} {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ (t : ℕ) (w : Fin k → V), pureKwlBase (pureKwlColor k G t w) = tupleAtp G w
  | 0, _ => rfl
  | t + 1, w => pureKwlBase_pureKwlColor G t w

/-- Forget the explicit `ExtAtp k` component from `KWLColor` to `PureKWLColor`. -/
def forgetExtKWL (k : ℕ) : (t : ℕ) → KWLColor k t → PureKWLColor k t
  | 0, c => c
  | t + 1, c =>
      (forgetExtKWL k t c.1,
       c.2.map (fun p => fun j => forgetExtKWL k t (p.2 j)))

lemma forgetExtKWL_kwlColor (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ (t : ℕ) (w : Fin k → V), forgetExtKWL k t (kwlColor k G t w) = pureKwlColor k G t w
  | 0, _ => rfl
  | t + 1, w => by
      dsimp [kwlColor, pureKwlColor, forgetExtKWL]
      congr 1
      · exact forgetExtKWL_kwlColor k G t w
      · rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun x _ => ?_
        funext j
        exact forgetExtKWL_kwlColor k G t (Function.update w j x)

/-- Reconstruct `KWLColor k t` from `PureKWLColor k t` whenever `k ≥ 2`, since for every `i : Fin k`
there exists `j : Fin k` with `j ≠ i` whose replaced tuple `Function.update w j x` carries both
`w i` and `x` in its round-`0` atomic type. -/
def reconstructKWL (k : ℕ) (hk : 2 ≤ k) : (t : ℕ) → PureKWLColor k t → KWLColor k t
  | 0, c => c
  | t + 1, c =>
      (reconstructKWL k hk t c.1,
       c.2.map (fun sub : Fin k → PureKWLColor k t =>
         (fun i : Fin k =>
            let j : Fin k := if i.val = 0 then ⟨1, hk⟩ else ⟨0, by omega⟩
            pureKwlBase (sub j) i j,
          fun j : Fin k => reconstructKWL k hk t (sub j))))

lemma reconstructKWL_pureKwlColor (k : ℕ) (hk : 2 ≤ k) {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∀ (t : ℕ) (w : Fin k → V), reconstructKWL k hk t (pureKwlColor k G t w) = kwlColor k G t w
  | 0, _ => rfl
  | t + 1, w => by
      classical
      dsimp [pureKwlColor, kwlColor, reconstructKWL]
      congr 1
      · exact reconstructKWL_pureKwlColor k hk G t w
      · rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun x _ => ?_
        apply Prod.ext
        · funext i
          dsimp [extAtp]
          let j : Fin k := if i.val = 0 then ⟨1, hk⟩ else ⟨0, by omega⟩
          have hij : i ≠ j := by
            intro hEq
            have hVal : i.val = j.val := congrArg Fin.val hEq
            dsimp [j] at hVal
            split_ifs at hVal with h0
            · simp at hVal; omega
            · simp at hVal; omega
          change pureKwlBase (pureKwlColor k G t (Function.update w j x)) i j =
            (decide (w i = x), decide (G.Adj (w i) x))
          rw [pureKwlBase_pureKwlColor]
          dsimp [tupleAtp]
          rw [Function.update_of_ne hij, Function.update_self]
        · funext j
          exact reconstructKWL_pureKwlColor k hk G t (Function.update w j x)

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

lemma kwlColor_eq_iff_pureKwlColor_eq {k : ℕ} (hk : 2 ≤ k) {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (t : ℕ) (u : Fin k → V₁) (v : Fin k → V₂) :
    kwlColor k G₁ t u = kwlColor k G₂ t v ↔
      pureKwlColor k G₁ t u = pureKwlColor k G₂ t v := by
  constructor
  · intro h
    rw [← forgetExtKWL_kwlColor k G₁ t u, ← forgetExtKWL_kwlColor k G₂ t v, h]
  · intro h
    rw [← reconstructKWL_pureKwlColor k hk G₁ t u, ← reconstructKWL_pureKwlColor k hk G₂ t v, h]

theorem kwlDistinguishableAt_iff_pureKwlDistinguishableAt {k : ℕ} (hk : 2 ≤ k) (t : ℕ)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    kwlDistinguishableAt k t G₁ G₂ ↔ pureKwlDistinguishableAt k t G₁ G₂ := by
  classical
  unfold kwlDistinguishableAt pureKwlDistinguishableAt
  constructor
  · rintro ⟨c, hc⟩
    by_cases h1 : ∃ u : Fin k → V₁, kwlColor k G₁ t u = c
    · rcases h1 with ⟨u₀, rfl⟩
      refine ⟨pureKwlColor k G₁ t u₀, ?_⟩
      have hF₁ : Finset.univ.filter (fun u : Fin k → V₁ =>
          pureKwlColor k G₁ t u = pureKwlColor k G₁ t u₀) =
          Finset.univ.filter (fun u : Fin k → V₁ =>
            kwlColor k G₁ t u = kwlColor k G₁ t u₀) := by
        ext u
        simp [kwlColor_eq_iff_pureKwlColor_eq hk G₁ G₁ t u u₀]
      have hF₂ : Finset.univ.filter (fun v : Fin k → V₂ =>
          pureKwlColor k G₂ t v = pureKwlColor k G₁ t u₀) =
          Finset.univ.filter (fun v : Fin k → V₂ =>
            kwlColor k G₂ t v = kwlColor k G₁ t u₀) := by
        ext v
        simp [kwlColor_eq_iff_pureKwlColor_eq hk G₂ G₁ t v u₀]
      rw [hF₁, hF₂]
      exact hc
    · have h2 : ∃ v : Fin k → V₂, kwlColor k G₂ t v = c := by
        by_contra h2
        have hE₁ : Finset.univ.filter (fun u : Fin k → V₁ => kwlColor k G₁ t u = c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro u _; exact fun hu => h1 ⟨u, hu⟩
        have hE₂ : Finset.univ.filter (fun v : Fin k → V₂ => kwlColor k G₂ t v = c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v _; exact fun hv => h2 ⟨v, hv⟩
        rw [hE₁, hE₂] at hc
        exact hc rfl
      rcases h2 with ⟨v₀, rfl⟩
      refine ⟨pureKwlColor k G₂ t v₀, ?_⟩
      have hF₁ : Finset.univ.filter (fun u : Fin k → V₁ =>
          pureKwlColor k G₁ t u = pureKwlColor k G₂ t v₀) =
          Finset.univ.filter (fun u : Fin k → V₁ =>
            kwlColor k G₁ t u = kwlColor k G₂ t v₀) := by
        ext u
        simp [kwlColor_eq_iff_pureKwlColor_eq hk G₁ G₂ t u v₀]
      have hF₂ : Finset.univ.filter (fun v : Fin k → V₂ =>
          pureKwlColor k G₂ t v = pureKwlColor k G₂ t v₀) =
          Finset.univ.filter (fun v : Fin k → V₂ =>
            kwlColor k G₂ t v = kwlColor k G₂ t v₀) := by
        ext v
        simp [kwlColor_eq_iff_pureKwlColor_eq hk G₂ G₂ t v v₀]
      rw [hF₁, hF₂]
      exact hc
  · rintro ⟨c, hc⟩
    refine ⟨reconstructKWL k hk t c, ?_⟩
    by_cases hEq : forgetExtKWL k t (reconstructKWL k hk t c) = c
    · have hF₁ : Finset.univ.filter (fun u : Fin k → V₁ =>
          kwlColor k G₁ t u = reconstructKWL k hk t c) =
          Finset.univ.filter (fun u : Fin k → V₁ => pureKwlColor k G₁ t u = c) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          rw [← forgetExtKWL_kwlColor, h, hEq]
        · intro h
          rw [← reconstructKWL_pureKwlColor k hk G₁ t u, h]
      have hF₂ : Finset.univ.filter (fun v : Fin k → V₂ =>
          kwlColor k G₂ t v = reconstructKWL k hk t c) =
          Finset.univ.filter (fun v : Fin k → V₂ => pureKwlColor k G₂ t v = c) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          rw [← forgetExtKWL_kwlColor, h, hEq]
        · intro h
          rw [← reconstructKWL_pureKwlColor k hk G₂ t v, h]
      rw [hF₁, hF₂]
      exact hc
    · have hE₁ : Finset.univ.filter (fun u : Fin k → V₁ => pureKwlColor k G₁ t u = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ hu
        apply hEq
        rw [← hu, reconstructKWL_pureKwlColor, forgetExtKWL_kwlColor]
      have hE₂ : Finset.univ.filter (fun v : Fin k → V₂ => pureKwlColor k G₂ t v = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ hv
        apply hEq
        rw [← hv, reconstructKWL_pureKwlColor, forgetExtKWL_kwlColor]
      rw [hE₁, hE₂] at hc
      exact False.elim (hc rfl)

theorem kwlDistinguishable_iff_pureKwlDistinguishable {k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    kwlDistinguishable k G₁ G₂ ↔ pureKwlDistinguishable k G₁ G₂ :=
  exists_congr (fun t => kwlDistinguishableAt_iff_pureKwlDistinguishableAt hk t G₁ G₂)

/-! ## Vertex-Colored Simple Graphs, Colored Homomorphisms, and Colored `k`-WL -/

/-- A finite simple graph equipped with a vertex coloring `color : V → ℕ`. -/
structure ColoredGraph (V : Type*) where
  graph : SimpleGraph V
  color : V → ℕ

/-- Embed an uncolored simple graph as a `ColoredGraph` with constant vertex color `0`. -/
def ColoredGraph.ofSimpleGraph {V : Type*} (G : SimpleGraph V) : ColoredGraph V :=
  ⟨G, fun _ => 0⟩

/-- Number of color-preserving graph homomorphisms from `H` to `G`. -/
noncomputable def coloredHomCount {W V : Type*} [Fintype W] [Fintype V]
    (H : ColoredGraph W) (G : ColoredGraph V) : ℕ :=
  Nat.card {φ : H.graph →g G.graph // ∀ u : W, G.color (φ u) = H.color u}

lemma coloredHomCount_ofSimpleGraph {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    coloredHomCount (ColoredGraph.ofSimpleGraph H) (ColoredGraph.ofSimpleGraph G) =
      homCount H G := by
  classical
  unfold coloredHomCount homCount ColoredGraph.ofSimpleGraph
  rw [Fintype.card_eq_nat_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => fun _ => rfl))

lemma coloredHomCount_eq_zero_of_color_ne_zero {W V : Type*} [Fintype W] [Fintype V]
    (H : ColoredGraph W) (G : SimpleGraph V) {u : W} (hu : H.color u ≠ 0) :
    coloredHomCount H (ColoredGraph.ofSimpleGraph G) = 0 := by
  unfold coloredHomCount ColoredGraph.ofSimpleGraph
  have hEmpty : IsEmpty {φ : H.graph →g G // ∀ w : W, (0 : ℕ) = H.color w} :=
    ⟨fun ⟨_, hcol⟩ => hu (hcol u).symm⟩
  exact Nat.card_eq_zero.mpr (Or.inl hEmpty)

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

/-- Extract the underlying round-`0` colored atomic type from `ColoredKWLColor`. -/
def coloredKwlBase {k : ℕ} : {t : ℕ} → ColoredKWLColor k t → ColoredTupleAtp k
  | 0, c => c
  | _ + 1, c => coloredKwlBase c.1

lemma coloredKwlBase_coloredKwlColor {k : ℕ} {V : Type*} [Fintype V] (G : ColoredGraph V) :
    ∀ (t : ℕ) (w : Fin k → V), coloredKwlBase (coloredKwlColor k G t w) = coloredTupleAtp G w
  | 0, _ => rfl
  | t + 1, w => coloredKwlBase_coloredKwlColor G t w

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

/-- Extract the underlying round-`0` colored atomic type from `ColoredPureKWLColor`. -/
def coloredPureKwlBase {k : ℕ} : {t : ℕ} → ColoredPureKWLColor k t → ColoredTupleAtp k
  | 0, c => c
  | _ + 1, c => coloredPureKwlBase c.1

lemma coloredPureKwlBase_coloredPureKwlColor {k : ℕ} {V : Type*} [Fintype V]
    (G : ColoredGraph V) :
    ∀ (t : ℕ) (w : Fin k → V),
      coloredPureKwlBase (coloredPureKwlColor k G t w) = coloredTupleAtp G w
  | 0, _ => rfl
  | t + 1, w => coloredPureKwlBase_coloredPureKwlColor G t w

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

/-- Forget `ColoredExtAtp` from `ColoredKWLColor` to `ColoredPureKWLColor`. -/
def forgetExtColoredKWL (k : ℕ) : (t : ℕ) → ColoredKWLColor k t → ColoredPureKWLColor k t
  | 0, c => c
  | t + 1, c =>
      (forgetExtColoredKWL k t c.1,
       c.2.map (fun p => fun j => forgetExtColoredKWL k t (p.2 j)))

lemma forgetExtColoredKWL_coloredKwlColor (k : ℕ) {V : Type*} [Fintype V] (G : ColoredGraph V) :
    ∀ (t : ℕ) (w : Fin k → V),
      forgetExtColoredKWL k t (coloredKwlColor k G t w) = coloredPureKwlColor k G t w
  | 0, _ => rfl
  | t + 1, w => by
      dsimp [coloredKwlColor, coloredPureKwlColor, forgetExtColoredKWL]
      congr 1
      · exact forgetExtColoredKWL_coloredKwlColor k G t w
      · rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun x _ => ?_
        funext j
        exact forgetExtColoredKWL_coloredKwlColor k G t (Function.update w j x)

/-- Reconstruct `ColoredKWLColor k t` from `ColoredPureKWLColor k t` when `k ≥ 2`. -/
def reconstructColoredKWL (k : ℕ) (hk : 2 ≤ k) :
    (t : ℕ) → ColoredPureKWLColor k t → ColoredKWLColor k t
  | 0, c => c
  | t + 1, c =>
      (reconstructColoredKWL k hk t c.1,
       c.2.map (fun sub : Fin k → ColoredPureKWLColor k t =>
         (let z0 : Fin k := ⟨0, by omega⟩
          ((coloredPureKwlBase (sub z0)).1 z0,
           fun i : Fin k =>
             let j : Fin k := if i.val = 0 then ⟨1, hk⟩ else ⟨0, by omega⟩
             (coloredPureKwlBase (sub j)).2 i j),
          fun j : Fin k => reconstructColoredKWL k hk t (sub j))))

lemma reconstructColoredKWL_coloredPureKwlColor (k : ℕ) (hk : 2 ≤ k) {V : Type*} [Fintype V]
    (G : ColoredGraph V) :
    ∀ (t : ℕ) (w : Fin k → V),
      reconstructColoredKWL k hk t (coloredPureKwlColor k G t w) = coloredKwlColor k G t w
  | 0, _ => rfl
  | t + 1, w => by
      classical
      dsimp [coloredPureKwlColor, coloredKwlColor, reconstructColoredKWL]
      congr 1
      · exact reconstructColoredKWL_coloredPureKwlColor k hk G t w
      · rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun x _ => ?_
        apply Prod.ext
        · apply Prod.ext
          · change (coloredPureKwlBase
                (coloredPureKwlColor k G t (Function.update w ⟨0, by omega⟩ x))).1 ⟨0, by omega⟩ =
              G.color x
            rw [coloredPureKwlBase_coloredPureKwlColor]
            simp [coloredTupleAtp]
          · funext i
            let j : Fin k := if i.val = 0 then ⟨1, hk⟩ else ⟨0, by omega⟩
            have hij : i ≠ j := by
              intro hEq
              have hVal : i.val = j.val := congrArg Fin.val hEq
              dsimp [j] at hVal
              split_ifs at hVal <;> simp at hVal <;> omega
            change (coloredPureKwlBase (coloredPureKwlColor k G t (Function.update w j x))).2 i j =
              (decide (w i = x), decide (G.graph.Adj (w i) x))
            rw [coloredPureKwlBase_coloredPureKwlColor]
            dsimp [coloredTupleAtp, tupleAtp]
            rw [Function.update_of_ne hij, Function.update_self]
        · funext j
          exact reconstructColoredKWL_coloredPureKwlColor k hk G t (Function.update w j x)

lemma coloredKwlColor_eq_iff_coloredPureKwlColor_eq {k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂)
    (t : ℕ) (u : Fin k → V₁) (v : Fin k → V₂) :
    coloredKwlColor k G₁ t u = coloredKwlColor k G₂ t v ↔
      coloredPureKwlColor k G₁ t u = coloredPureKwlColor k G₂ t v := by
  constructor
  · intro h
    rw [← forgetExtColoredKWL_coloredKwlColor k G₁ t u,
      ← forgetExtColoredKWL_coloredKwlColor k G₂ t v, h]
  · intro h
    rw [← reconstructColoredKWL_coloredPureKwlColor k hk G₁ t u,
      ← reconstructColoredKWL_coloredPureKwlColor k hk G₂ t v, h]

private lemma exists_card_filter_ne_imp {α β C₁ C₂ : Type*} [Fintype α] [Fintype β]
    (p₁ : α → C₁) (p₂ : β → C₁) (q₁ : α → C₂) (q₂ : β → C₂)
    (e11 : ∀ a₁ a₂ : α, p₁ a₁ = p₁ a₂ ↔ q₁ a₁ = q₁ a₂)
    (e12 : ∀ (a : α) (b : β), p₁ a = p₂ b ↔ q₁ a = q₂ b)
    (e22 : ∀ b₁ b₂ : β, p₂ b₁ = p₂ b₂ ↔ q₂ b₁ = q₂ b₂) :
    by
      classical
      exact (∃ c₁ : C₁, (Finset.univ.filter (fun a => p₁ a = c₁)).card ≠
          (Finset.univ.filter (fun b => p₂ b = c₁)).card) →
        (∃ c₂ : C₂, (Finset.univ.filter (fun a => q₁ a = c₂)).card ≠
          (Finset.univ.filter (fun b => q₂ b = c₂)).card) := by
  classical
  rintro ⟨c₁, hc⟩
  by_cases hA : ∃ a₀ : α, p₁ a₀ = c₁
  · rcases hA with ⟨a₀, rfl⟩
    refine ⟨q₁ a₀, ?_⟩
    have hF₁ : Finset.univ.filter (fun a => q₁ a = q₁ a₀) =
        Finset.univ.filter (fun a => p₁ a = p₁ a₀) := by
      ext a; simp [e11 a a₀]
    have hF₂ : Finset.univ.filter (fun b => q₂ b = q₁ a₀) =
        Finset.univ.filter (fun b => p₂ b = p₁ a₀) := by
      ext b; simp [eq_comm (a := q₂ b), eq_comm (a := p₂ b), e12 a₀ b]
    rw [hF₁, hF₂]; exact hc
  · have hB : ∃ b₀ : β, p₂ b₀ = c₁ := by
      by_contra hB
      have hE₁ : Finset.univ.filter (fun a => p₁ a = c₁) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro a _ ha; exact hA ⟨a, ha⟩
      have hE₂ : Finset.univ.filter (fun b => p₂ b = c₁) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro b _ hb; exact hB ⟨b, hb⟩
      rw [hE₁, hE₂] at hc; exact hc rfl
    rcases hB with ⟨b₀, rfl⟩
    refine ⟨q₂ b₀, ?_⟩
    have hF₁ : Finset.univ.filter (fun a => q₁ a = q₂ b₀) =
        Finset.univ.filter (fun a => p₁ a = p₂ b₀) := by
      ext a; simp [e12 a b₀]
    have hF₂ : Finset.univ.filter (fun b => q₂ b = q₂ b₀) =
        Finset.univ.filter (fun b => p₂ b = p₂ b₀) := by
      ext b; simp [e22 b b₀]
    rw [hF₁, hF₂]; exact hc

/-- Generic transfer of fiber-cardinality distinguishability across pairwise-equivalent colorings. -/
lemma exists_card_filter_ne_iff {α β C₁ C₂ : Type*} [Fintype α] [Fintype β]
    (f₁ : α → C₁) (f₂ : β → C₁) (g₁ : α → C₂) (g₂ : β → C₂)
    (h11 : ∀ a₁ a₂ : α, f₁ a₁ = f₁ a₂ ↔ g₁ a₁ = g₁ a₂)
    (h12 : ∀ (a : α) (b : β), f₁ a = f₂ b ↔ g₁ a = g₂ b)
    (h22 : ∀ b₁ b₂ : β, f₂ b₁ = f₂ b₂ ↔ g₂ b₁ = g₂ b₂) :
    by
      classical
      exact (∃ c₁ : C₁, (Finset.univ.filter (fun a => f₁ a = c₁)).card ≠
          (Finset.univ.filter (fun b => f₂ b = c₁)).card) ↔
        (∃ c₂ : C₂, (Finset.univ.filter (fun a => g₁ a = c₂)).card ≠
          (Finset.univ.filter (fun b => g₂ b = c₂)).card) := by
  classical
  exact ⟨exists_card_filter_ne_imp f₁ f₂ g₁ g₂ h11 h12 h22,
    exists_card_filter_ne_imp g₁ g₂ f₁ f₂
      (fun a₁ a₂ => (h11 a₁ a₂).symm)
      (fun a b => (h12 a b).symm)
      (fun b₁ b₂ => (h22 b₁ b₂).symm)⟩

theorem coloredKwlDistinguishableAt_iff_coloredPureKwlDistinguishableAt {k : ℕ} (hk : 2 ≤ k)
    (t : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) :
    coloredKwlDistinguishableAt k t G₁ G₂ ↔ coloredPureKwlDistinguishableAt k t G₁ G₂ :=
  exists_card_filter_ne_iff _ _ _ _
    (coloredKwlColor_eq_iff_coloredPureKwlColor_eq hk G₁ G₁ t)
    (coloredKwlColor_eq_iff_coloredPureKwlColor_eq hk G₁ G₂ t)
    (coloredKwlColor_eq_iff_coloredPureKwlColor_eq hk G₂ G₂ t)

theorem coloredKwlDistinguishable_iff_coloredPureKwlDistinguishable {k : ℕ} (hk : 2 ≤ k)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : ColoredGraph V₁) (G₂ : ColoredGraph V₂) :
    coloredKwlDistinguishable k G₁ G₂ ↔ coloredPureKwlDistinguishable k G₁ G₂ :=
  exists_congr (fun t => coloredKwlDistinguishableAt_iff_coloredPureKwlDistinguishableAt hk t G₁ G₂)

/-- Drop vertex colors from `ColoredKWLColor` to `KWLColor`. -/
def forgetVertexColorKWL (k : ℕ) : (t : ℕ) → ColoredKWLColor k t → KWLColor k t
  | 0, c => c.2
  | t + 1, c =>
      (forgetVertexColorKWL k t c.1,
       c.2.map (fun p => (p.1.2, fun j => forgetVertexColorKWL k t (p.2 j))))

/-- Embed uncolored `KWLColor` into constant-zero `ColoredKWLColor`. -/
def embedZeroColorKWL (k : ℕ) : (t : ℕ) → KWLColor k t → ColoredKWLColor k t
  | 0, c => (fun _ => 0, c)
  | t + 1, c =>
      (embedZeroColorKWL k t c.1,
       c.2.map (fun p => ((0, p.1), fun j => embedZeroColorKWL k t (p.2 j))))

lemma forgetVertexColorKWL_coloredKwlColor (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ (t : ℕ) (w : Fin k → V),
      forgetVertexColorKWL k t (coloredKwlColor k (ColoredGraph.ofSimpleGraph G) t w) =
        kwlColor k G t w
  | 0, _ => rfl
  | t + 1, w => by
      dsimp [coloredKwlColor, kwlColor, forgetVertexColorKWL, ColoredGraph.ofSimpleGraph,
        coloredExtAtp]
      congr 1
      · exact forgetVertexColorKWL_coloredKwlColor k G t w
      · rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun x _ => ?_
        apply Prod.ext
        · rfl
        · funext j
          exact forgetVertexColorKWL_coloredKwlColor k G t (Function.update w j x)

lemma embedZeroColorKWL_kwlColor (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∀ (t : ℕ) (w : Fin k → V),
      embedZeroColorKWL k t (kwlColor k G t w) =
        coloredKwlColor k (ColoredGraph.ofSimpleGraph G) t w
  | 0, _ => rfl
  | t + 1, w => by
      dsimp [coloredKwlColor, kwlColor, embedZeroColorKWL, ColoredGraph.ofSimpleGraph,
        coloredExtAtp]
      congr 1
      · exact embedZeroColorKWL_kwlColor k G t w
      · rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun x _ => ?_
        apply Prod.ext
        · rfl
        · funext j
          exact embedZeroColorKWL_kwlColor k G t (Function.update w j x)

lemma coloredKwlColor_ofSimpleGraph_eq_iff (k : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (t : ℕ) (u : Fin k → V₁) (v : Fin k → V₂) :
    coloredKwlColor k (ColoredGraph.ofSimpleGraph G₁) t u =
        coloredKwlColor k (ColoredGraph.ofSimpleGraph G₂) t v ↔
      kwlColor k G₁ t u = kwlColor k G₂ t v := by
  constructor
  · intro h
    rw [← forgetVertexColorKWL_coloredKwlColor k G₁ t u,
      ← forgetVertexColorKWL_coloredKwlColor k G₂ t v, h]
  · intro h
    rw [← embedZeroColorKWL_kwlColor k G₁ t u, ← embedZeroColorKWL_kwlColor k G₂ t v, h]

theorem coloredKwlDistinguishableAt_ofSimpleGraph_iff (k t : ℕ)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    coloredKwlDistinguishableAt k t (ColoredGraph.ofSimpleGraph G₁)
        (ColoredGraph.ofSimpleGraph G₂) ↔
      kwlDistinguishableAt k t G₁ G₂ :=
  exists_card_filter_ne_iff _ _ _ _
    (coloredKwlColor_ofSimpleGraph_eq_iff k G₁ G₁ t)
    (coloredKwlColor_ofSimpleGraph_eq_iff k G₁ G₂ t)
    (coloredKwlColor_ofSimpleGraph_eq_iff k G₂ G₂ t)

theorem coloredKwlDistinguishable_ofSimpleGraph_iff (k : ℕ)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    coloredKwlDistinguishable k (ColoredGraph.ofSimpleGraph G₁)
        (ColoredGraph.ofSimpleGraph G₂) ↔
      kwlDistinguishable k G₁ G₂ :=
  exists_congr (fun t => coloredKwlDistinguishableAt_ofSimpleGraph_iff k t G₁ G₂)

/-- `log n`-free witness-order upper bound `k^{12 n^{k-1}}` for `k`-WL and treewidth-`k`
homomorphism distinguishability on graphs of order at most `n`. -/
def twLogFreeWitnessBound (n k : ℕ) : ℕ :=
  k ^ (12 * n ^ (k - 1))

end TruthMines.TreewidthHomomorphismBounds
