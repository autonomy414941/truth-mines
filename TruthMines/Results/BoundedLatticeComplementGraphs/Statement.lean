module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Disjoint

/-!
# Definitions and Claims for Bounded Lattice Complement Graphs

This module defines `NonExtremal`, `complementGraph`, `nonExtremalComplementGraph`,
`IsConnectedComponentIso`, `IsTriangleFree`, `OddCycleVertex`, `oddCycleGraph`, and `pentagonGraph`,
and declares the universe-polymorphic headline claims resolving the `C_5`-component open question
from the Conclusion of Joel Kuperman and Pedro Sánchez Terraf, *The associative-poset point of view
on right regular bands* (`arXiv:2511.05721`), together with the sharp triangle-free complement
obstruction.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BoundedLatticeComplementGraphs

universe u v

/-- The subtype of non-extremal elements `L \ {⊥, ⊤}` of a bounded order. -/
abbrev NonExtremal (L : Type u) [Bot L] [Top L] : Type u :=
  { elem : L // elem ≠ ⊥ ∧ elem ≠ ⊤ }

/-- The complement graph of a bounded lattice `L`: vertices `left` and `right` are adjacent iff
they are distinct complements in `L`. -/
def complementGraph (L : Type u) [Lattice L] [BoundedOrder L] : SimpleGraph L where
  Adj left right := left ≠ right ∧ IsCompl left right
  symm := ⟨fun _ _ hAdj => ⟨hAdj.1.symm, hAdj.2.symm⟩⟩
  loopless := ⟨fun _ hAdj => hAdj.1 rfl⟩

/-- The non-extremal complement graph of a bounded lattice `L`, induced on `L \ {⊥, ⊤}`. -/
def nonExtremalComplementGraph (L : Type u) [Lattice L] [BoundedOrder L] :
    SimpleGraph (NonExtremal L) :=
  (complementGraph L).comap Subtype.val

/-- `graph` is isomorphic to a non-extremal connected component `comp` of `complementGraph L`,
meaning `comp` contains neither `⊥` nor `⊤` and its induced subgraph is isomorphic to `graph`. -/
def IsConnectedComponentIso {V : Type u} {L : Type v} [Lattice L] [BoundedOrder L]
    (graph : SimpleGraph V) (comp : (complementGraph L).ConnectedComponent) : Prop :=
  (⊥ : L) ∉ comp.supp ∧ (⊤ : L) ∉ comp.supp ∧
    Nonempty (graph ≃g (complementGraph L).induce comp.supp)

/-- A simple graph is triangle-free if no three vertices are pairwise adjacent. -/
def IsTriangleFree {W : Type u} (graph : SimpleGraph W) : Prop :=
  ∀ left mid right : W, graph.Adj left mid → graph.Adj mid right → graph.Adj left right → False

/-- Vertex set `ZMod (2 * halfLen + 1)` of the odd cycle of length `2 * halfLen + 1`. -/
abbrev OddCycleVertex (halfLen : ℕ) : Type :=
  ZMod (2 * halfLen + 1)

/-- The odd cycle graph `C_{2 * halfLen + 1}` on `ZMod (2 * halfLen + 1)`. -/
def oddCycleGraph (halfLen : ℕ) : SimpleGraph (OddCycleVertex halfLen) where
  Adj left right := left ≠ right ∧ (right - left = 1 ∨ left - right = 1)
  symm := ⟨fun _ _ hAdj => ⟨hAdj.1.symm, hAdj.2.symm⟩⟩
  loopless := ⟨fun _ hAdj => hAdj.1 rfl⟩

/-- The pentagon cycle graph `C_5` on `ZMod 5`. -/
abbrev pentagonGraph : SimpleGraph (OddCycleVertex 2) :=
  oddCycleGraph 2

/-! ## Claims -/

/-- **Universal Connected-Component Classification**: every nonempty connected simple graph
`graph : SimpleGraph V` (`V : Type u`) occurs as a non-extremal connected component of
`complementGraph L` for a complete bounded lattice `L`, finite whenever `Finite V`. -/
def Claim.boundedLattice_complementComponent_classification : Prop :=
  ∀ (V : Type u) (graph : SimpleGraph V) [Nonempty V],
    graph.Connected →
    ∃ (L : Type u) (_ : CompleteLattice L),
      (Finite V → Finite L) ∧
      ∃ root : L, root ≠ ⊥ ∧ root ≠ ⊤ ∧
        IsConnectedComponentIso graph ((complementGraph L).connectedComponentMk root)

/-- **Explicit Pentagon Component Realization**: there exists a finite complete bounded lattice `L`
having `pentagonGraph` (`C_5`) as a non-extremal connected component of `complementGraph L`. -/
def Claim.pentagonGraph_component_realization : Prop :=
  ∃ (L : Type) (_ : CompleteLattice L) (_ : Finite L) (root : L),
    root ≠ ⊥ ∧ root ≠ ⊤ ∧
      IsConnectedComponentIso pentagonGraph ((complementGraph L).connectedComponentMk root)

/-- **Triangle-Free Complement Obstruction**: for every bounded lattice `L : Type u`,
1. if `(nonExtremalComplementGraph L)ᶜ` is triangle-free, then it equals the comparability graph of
   strict order on `L \ {⊥, ⊤}`;
2. for every `halfLen ≥ 2`, `nonExtremalComplementGraph L` is not isomorphic to
   `(oddCycleGraph halfLen)ᶜ`;
3. in particular, `nonExtremalComplementGraph L` is not isomorphic to `pentagonGraph`. -/
def Claim.boundedLattice_triangleFree_complement_obstruction : Prop :=
  ∀ (L : Type u) [Lattice L] [BoundedOrder L],
    (IsTriangleFree (nonExtremalComplementGraph L)ᶜ →
      ∀ left right : NonExtremal L,
        (nonExtremalComplementGraph L)ᶜ.Adj left right ↔
          left.val < right.val ∨ right.val < left.val) ∧
    (∀ halfLen : ℕ, 2 ≤ halfLen →
      ¬ Nonempty (nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ)) ∧
    ¬ Nonempty (nonExtremalComplementGraph L ≃g pentagonGraph)

end TruthMines.Results.BoundedLatticeComplementGraphs
