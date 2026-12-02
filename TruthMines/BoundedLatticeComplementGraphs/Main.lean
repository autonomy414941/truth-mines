import TruthMines.BoundedLatticeComplementGraphs.ComplementGraph
import TruthMines.BoundedLatticeComplementGraphs.UniversalRealization
import TruthMines.BoundedLatticeComplementGraphs.TriangleFreeObstruction

/-!
# Complement Graphs of Bounded Lattices: Universal Realization and Sharp Obstruction

This module bundles the complete connected-component classification and sharp triangle-free
whole-graph obstruction for complement graphs of bounded lattices, resolving the `C_5`-component
open question (and contributing a general whole-graph obstruction toward the `K_R` question) from
the Conclusion of Joel Kuperman and Pedro Sánchez Terraf, *The associative-poset point of view on
right regular bands* (`arXiv:2511.05721`):

1. **Universal Connected-Component Classification**
   (`boundedLattice_complementComponent_classification`):
   every nonempty connected simple graph `graph : SimpleGraph V` (universe-polymorphic `V : Type u`)
   occurs as a non-extremal connected component of `complementGraph L` for a complete bounded
   lattice `L` (which is finite whenever `Finite V`).
2. **Explicit Pentagon Realization** (`pentagonGraph_component_realization`):
   in particular, the pentagon `pentagonGraph` (`C_5`) occurs as a non-extremal connected component
   of `complementGraph L` for a finite complete bounded lattice `L`.
3. **Triangle-Free Complement Obstruction**
   (`boundedLattice_triangleFree_complement_obstruction`):
   for every bounded lattice `L` (universe-polymorphic `L : Type u`), if
   `(nonExtremalComplementGraph L)ᶜ` is triangle-free then it equals the comparability graph of `<`
   on `L \ {⊥, ⊤}`; consequently, for every `halfLen ≥ 2`, no bounded lattice `L` has
   `nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ`, and in particular no bounded lattice
   `L` has `nonExtremalComplementGraph L ≃g pentagonGraph`.
-/

set_option autoImplicit false

namespace BoundedLatticeComplementGraphs

universe u

/-- **Universal Connected-Component Classification**: every nonempty connected simple graph
`graph : SimpleGraph V` occurs as a non-extremal connected component of `complementGraph L` for a
complete bounded lattice `L`, finite whenever `Finite V`. -/
theorem boundedLattice_complementComponent_classification {V : Type u}
    (graph : SimpleGraph V) [Nonempty V] (hConn : graph.Connected) :
    ∃ (L : Type u) (_ : CompleteLattice L),
      (Finite V → Finite L) ∧
      ∃ root : L, root ≠ ⊥ ∧ root ≠ ⊤ ∧
        IsConnectedComponentIso graph ((complementGraph L).connectedComponentMk root) :=
  exists_completeLattice_component_iso graph hConn

/-- **Explicit Pentagon Component Realization**: there exists a finite complete bounded lattice `L`
having `pentagonGraph` (`C_5`) as a non-extremal connected component of `complementGraph L`. -/
theorem pentagonGraph_component_realization :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : Finite L) (root : L),
      root ≠ ⊥ ∧ root ≠ ⊤ ∧
        IsConnectedComponentIso pentagonGraph ((complementGraph L).connectedComponentMk root) :=
  exists_finite_boundedLattice_pentagon_component

/-- **Triangle-Free Complement Obstruction**: for every bounded lattice `L`,
1. if `(nonExtremalComplementGraph L)ᶜ` is triangle-free, then it equals the comparability graph of
   strict order on `L \ {⊥, ⊤}`;
2. for every `halfLen ≥ 2`, `nonExtremalComplementGraph L` is not isomorphic to
   `(oddCycleGraph halfLen)ᶜ`;
3. in particular, `nonExtremalComplementGraph L` is not isomorphic to `pentagonGraph`. -/
theorem boundedLattice_triangleFree_complement_obstruction (L : Type u)
    [Lattice L] [BoundedOrder L] :
    (IsTriangleFree (nonExtremalComplementGraph L)ᶜ →
      ∀ left right : NonExtremal L,
        (nonExtremalComplementGraph L)ᶜ.Adj left right ↔
          left.val < right.val ∨ right.val < left.val) ∧
    (∀ halfLen : ℕ, 2 ≤ halfLen →
      ¬ Nonempty (nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ)) ∧
    ¬ Nonempty (nonExtremalComplementGraph L ≃g pentagonGraph) :=
  ⟨fun hTriFree _ _ => nonExtremalComplementGraph_compl_adj_iff_comparable hTriFree,
   fun _ hLen => not_nonExtremalComplementGraph_iso_oddCycle_compl hLen,
   not_nonExtremalComplementGraph_iso_pentagon⟩

end BoundedLatticeComplementGraphs
