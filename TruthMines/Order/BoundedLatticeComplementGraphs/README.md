# Complement Graphs of Bounded Lattices

This directory formalizes the complete classification of **connected components** of complement graphs of bounded lattices — affirmatively resolving the `C_5`-component open question from the Conclusion of Joel Kuperman and Pedro Sánchez Terraf, *The associative-poset point of view on right regular bands* (`arXiv:2511.05721`) — together with a sharp triangle-free complement obstruction distinguishing whole complement graphs (`K_R`, and their non-extremal subgraphs `L \ {⊥, ⊤}`) from connected components. Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Source problem and results

For a bounded lattice `L`, the complement graph `complementGraph L` has vertex set `L` with distinct vertices `x` and `y` adjacent iff `IsCompl x y`, while `nonExtremalComplementGraph L` is the induced subgraph on `L \ {⊥, ⊤}`. In the Conclusion of `arXiv:2511.05721`, Kuperman and Sánchez Terraf asked which graphs lie in the class `K_R` of all complement graphs `(L, C)` of bounded lattices (where `C` is the complement relation on all of `L`; for nontrivial `L`, `{⊥, ⊤}` forms an isolated `K_2` component, while the trivial one-element lattice has a self-loop in `C` that `SimpleGraph` omits), noted that the pentagon `C_5` cannot be obtained (i.e., `C_5 ⊔ K_2` as the full complement graph, equivalently `C_5` as the non-extremal part `nonExtremalComplementGraph L`), and explicitly left open whether `C_5` can occur as *one of the connected components* of a graph in `K_R`.

While characterizing all *whole* graphs in `K_R` (without isolated vertices) remains open in general, we completely settle the connected-component problem and prove a sharp whole-graph obstruction (universe-polymorphic `Type u` in `Statement.lean` and `Theorem.lean`):

1. **Universal Connected-Component Classification (`Proof/UniversalRealization.lean`, `Theorem.lean`)**:
   **Every** nonempty connected simple graph `graph : SimpleGraph V` (finite or infinite) occurs as a non-extremal connected component of `complementGraph L` for a complete bounded lattice `L` (which is finite whenever `Finite V`). In particular, `pentagonGraph` (`C_5`) occurs as a non-extremal connected component of `complementGraph L` for a finite complete bounded lattice `L`.
2. **Triangle-Free Complement Obstruction (`Proof/TriangleFreeObstruction.lean`, `Theorem.lean`)**:
   For **every** bounded lattice `L`, if `(nonExtremalComplementGraph L)ᶜ` is triangle-free then it equals the comparability graph of the strict lattice order `<` on `L \ {⊥, ⊤}`. Because every odd cycle `oddCycleGraph halfLen` of length `2 * halfLen + 1 ≥ 5` (`halfLen ≥ 2`) is triangle-free yet admits no transitive orientation, **no** bounded lattice `L` has `nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ`. Since `pentagonGraph` (`halfLen = 2`) is self-complementary, `pentagonGraph` cannot be `nonExtremalComplementGraph L` for any bounded lattice `L`, sharply separating full non-extremal complement graphs from connected components.

## Proof architecture

1. **Extremal isolation (`Proof/ComplementGraph.lean`)**:
   - Proves `isCompl_ne` (for `[Nontrivial L]`), `isCompl_bot_iff_eq_top`, `isCompl_top_iff_eq_bot`, and `extremal_notMem_component_of_ne_extremal` showing that `{⊥, ⊤}` is isolated from all non-extremal elements.
2. **Layered-poset Dedekind–MacNeille construction (`Proof/UniversalRealization.lean`)**:
   - Given any simple graph `graph : SimpleGraph V`, forms the five-layer poset `LayeredVertex graph` (`bot`, `lower` indexed by non-adjacent pairs including diagonal pairs `(v, v)`, `mid` indexed by `V`, `upper` indexed by non-adjacent pairs, and `top`), with every `lower` element below every `upper` element and `lower (u, v) ≤ mid w ↔ w = u ∨ w = v ↔ mid w ≤ upper (u, v)`.
   - Constructs its Dedekind–MacNeille completion `MacNeilleLattice graph` as a `CompleteLattice`, proves `Finite (MacNeilleLattice graph)` when `[Finite V]`, and embeds `V` via principal ideals `embedVertex graph v := Iic (mid v)`.
   - Proves `masterClosureDichotomy`: every non-extremal closed set is either `embedVertex graph v`, contained in `{bot} ∪ lowerLayer graph`, or contains all of `lowerLayer graph`.
   - Deduces `isCompl_embedVertex_iff` (`IsCompl (embedVertex graph u) (embedVertex graph v) ↔ graph.Adj u v`) and `not_isCompl_of_notMem_range_embedVertex` (every non-extremal element outside `Set.range (embedVertex graph)` has no complement, hence is isolated in `complementGraph`), yielding `macNeilleComponentIso` and `exists_completeLattice_component_iso`.
3. **Triangle-free comparability and odd-cycle obstruction (`Proof/TriangleFreeObstruction.lean`)**:
   - Proves `nonExtremalComplementGraph_compl_adj_iff_comparable`: if two distinct non-extremal elements are incomparable and non-complementary, then either their meet (`≠ ⊥`) or their join (`≠ ⊤`) forms a triangle with them in `(nonExtremalComplementGraph L)ᶜ`.
   - Proves `oddCycleGraph_isTriangleFree`, `oddCycleGraph_not_comparability`, `oddCycleGraph_connected`, and `pentagonGraphComplIsoSelf`.
   - Deduces `not_nonExtremalComplementGraph_iso_oddCycle_compl`, `not_nonExtremalComplementGraph_iso_pentagon`, and `exists_finite_boundedLattice_pentagon_component`.
4. **Concept gateway (`Statement.lean`, `Theorem.lean`)**:
   - Declares and proves `boundedLattice_complementComponent_classification`, `pentagonGraph_component_realization`, and `boundedLattice_triangleFree_complement_obstruction` in 1-to-1 bijection with the `Claim.*` propositions.

## File inventory

- `Statement.lean`: transparent definitions (`NonExtremal`, `complementGraph`, `nonExtremalComplementGraph`, `IsConnectedComponentIso`, `IsTriangleFree`, `OddCycleVertex`, `oddCycleGraph`, `pentagonGraph`) and the 3 closed universe-polymorphic `Claim.*` propositions.
- `Proof/ComplementGraph.lean`: extremal isolation lemmas for `complementGraph` and `nonExtremalComplementGraph`.
- `Proof/UniversalRealization.lean`: `LayeredVertex`, `MacNeilleLattice`, `embedVertex`, `masterClosureDichotomy`, `isCompl_embedVertex_iff`, `not_isCompl_of_notMem_range_embedVertex`, `macNeilleComponentIso`, and `exists_completeLattice_component_iso`.
- `Proof/TriangleFreeObstruction.lean`: `nonExtremalComplementGraph_compl_adj_iff_comparable`, `oddCycleGraph_isTriangleFree`, `oddCycleGraph_not_comparability`, `pentagonGraphComplIsoSelf`, `not_nonExtremalComplementGraph_iso_oddCycle_compl`, `not_nonExtremalComplementGraph_iso_pentagon`, and `exists_finite_boundedLattice_pentagon_component`.
- `Theorem.lean`: concept gateway proving all 3 `Claim.*` propositions in 1-to-1 bijection.
- Landmark record: [landmarks/bounded-lattice-complement-graphs.json](../../../landmarks/bounded-lattice-complement-graphs.json).

## Verification commands

Run these commands from the repository root:

```sh
lake build TruthMines.Order.BoundedLatticeComplementGraphs.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Order/BoundedLatticeComplementGraphs/Statement.lean \
  TruthMines/Order/BoundedLatticeComplementGraphs/Theorem.lean \
  TruthMines/Order/BoundedLatticeComplementGraphs/Proof/ComplementGraph.lean \
  TruthMines/Order/BoundedLatticeComplementGraphs/Proof/UniversalRealization.lean \
  TruthMines/Order/BoundedLatticeComplementGraphs/Proof/TriangleFreeObstruction.lean
python3 tools/check_concepts.py
```

## Consolidation Note

Original formalization by `tomato414941` (`TruthMines/BoundedLatticeComplementGraphs/`), consolidated into `TruthMines/Results/BoundedLatticeComplementGraphs/` in PR #1454, and migrated to the concept layout at `TruthMines/Order/BoundedLatticeComplementGraphs/`.
