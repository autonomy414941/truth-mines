# Bounded lattice complement graphs

This directory holds the exact finite-lattice computational verifier and unit test suite accompanying the Lean 4 formalization in `TruthMines/BoundedLatticeComplementGraphs/` resolving the `C_5`-component and general connected-component realization problem (and establishing a triangle-free whole-graph obstruction toward `K_R`) from the Conclusion of Joel Kuperman and Pedro Sánchez Terraf, *The associative-poset point of view on right regular bands* (`arXiv:2511.05721`).

## Scope: Lean vs Python

- The universal theorems in Lean under `TruthMines/BoundedLatticeComplementGraphs/` hold for **arbitrary simple graphs of every cardinality** (finite or infinite, universe-polymorphic `V : Type u`) and **arbitrary bounded lattices** `L` (finite or infinite).
- This Python suite provides an independent, exact computational verification on concrete finite simple graphs and concrete finite bounded lattices:
  - explicit finite bounded-lattice axiom validation directly from `tuple` order, join, and meet tables;
  - three variants of the 5-layer Dedekind–MacNeille construction across a 15-graph suite (`45` full realizations total), including direct verification of the Master Closure Dichotomy and exact graph isomorphism on the BFS-extracted complement-graph components; and
  - direct verification of the triangle-free non-complement comparability theorem across `14` finite bounded lattices plus exhaustive transitive-orientation non-existence verification across `8` target/control graphs.

## Files

- `verify_bounded_lattice_complement_graphs.py` implements:
  - immutable `@dataclass(frozen=True, slots=True)` representations (`SimpleGraph`, `FiniteBoundedLattice`, `ComplementGraphExtraction`, `MacNeilleConstruction`, `RealizationResult`, `TriangleFreeObstructionLatticeResult`, `TransitiveOrientationResult`, and `FullVerificationReport`) backed exclusively by exact primitives and pure canonical nested `tuple`s (zero `MappingProxyType`, zero `dict` fields on dataclasses, zero `assert` statements, zero floating-point literals), with consecutive single-pass `object.__getattribute__` reads and fresh detached reconstruction on every validation boundary;
  - independent verification of all nontrivial bounded-lattice axioms (reflexivity, antisymmetry, transitivity, unique distinct $\bot \ne \top$, and exact LUB/GLB consistency for every pair $(x, y)$); requiring $\bot \ne \top$ restricts the finite lattice validator to nontrivial bounded lattices (whereas in the trivial one-element bounded lattice $\bot = \top$ is self-complementary, producing a self-loop in $C$ that irreflexive `SimpleGraph` omits);
  - exact 5-layer Dedekind–MacNeille construction `DM(P(G))` in three modes (with `validate_macneille_construction` independently re-deriving the complete set of Galois-closed cuts and exact lattice tables from `(target_graph, mode)`):
    1. `ordered_all_non_adj`: $T = \{(u, v) \in V \times V : \neg \operatorname{adj}(u, v)\}$, matching Lean's `MacNeilleLattice` directly ($|L| = 58$ for $C_5$);
    2. `unordered_all_non_adj`: $T = \{\{u, v\} : u \le v \text{ and } \neg \operatorname{adj}(u, v)\}$ ($|L| = 38$ for $C_5$);
    3. `compact_non_edges`: $T = \{\{u, v\} : u < v \text{ and } \neg \operatorname{adj}(u, v)\}$ plus diagonal witnesses $\{v, v\}$ only for universal vertices when non-edges exist (giving the compact **28-element finite bounded lattice** realizing $C_5$ as a connected component);
  - exact Master Closure Dichotomy verification on every $X \in \operatorname{DM}(P(G)) \setminus \{\bot, \top\}$, BFS connected-component extraction on $(L, C)$, backtracking graph-isomorphism verification between $G$ and the non-extremal non-isolated components of $(L, C)$, and isolation verification for every element outside $\{\bot, \top\} \cup V(G)$;
  - exact verification of the triangle-free comparability theorem ($\overline{(L \setminus \{0, 1\}, C)}$ triangle-free $\implies \overline{(L \setminus \{0, 1\}, C)} = \operatorname{Comp}(L \setminus \{0, 1\}, <)$) across 14 bounded lattices, plus exact backtracking transitive-orientation verification across 8 target graphs confirming $C_5 \sqcup K_2$, $\overline{C_7} \sqcup K_2$, and $\overline{C_9} \sqcup K_2$ cannot be $(L, C)$ for any bounded lattice $L$;
  - exact canonical default-CLI report verification checking every field of every suite entry (including exact canonical `target_edges`, Mantel's triangle-free edge bound, `master_dichotomy_both_lower_count <= 1`, small-edge orientability, and strict `orientation_targets` matching for every orientation witness).
- `test_verify_bounded_lattice_complement_graphs.py` runs `unittest` checks covering static AST enforcement (zero `assert`, zero float literals, zero `MappingProxyType`, all 8 dataclasses frozen and slotted with no `dict` fields), the 28/38/58-element $C_5$ realizations, universal-vertex diagonal witness necessity on $P_3$, disconnected/edgeless/complete realizations, non-isomorphic 2-regular graph separation ($C_6$ vs $2K_3$), exhaustive $2^{|E|}$ brute-force cross-checks of transitive orientability, triangle-free comparability across canonical lattices, colliding product-lattice labels, tampering detection (bowtie non-lattice poset, corrupted order/join/meet tables, forged extractions, forged non-cut diamond masks `(1, 3, 5, 7)` for compact $K_1$, and forged DM constructions), adversarial boundary types (`bool`, `IntEnum`, `int`/`str`/`list`/`tuple` subclasses, `dict`, `UserDict`, `MappingProxyType`, `set`, dataclass subclasses), consecutive single-pass detachment and `EvilEqProbe` immutability checks, report forgery (including Mantel bound violations, `both_lower_count == 2`, $K_3$ non-orientable forgery, `C_6` imposter suite-swap, and empty `orientation_targets=()` bypass attempts), `_validate_default_cli_report` completeness, and CLI execution.

## Verified suites

1. **5-Layer Dedekind–MacNeille Realizations (15 graphs × 3 modes = 45 realizations):**
   - Graphs: $K_1$, $K_2$, $2K_1$, $K_3$, $P_3$, $P_4$, $C_4$, $C_5$, $C_6$, $C_7$, $K_3 + K_1$, $\mathrm{Paw}$, $\mathrm{Wheel}_5$, $C_5 + P_2$, and the Petersen graph.
   - Highlights: $C_5$ is realized as a connected component by a **28-element** bounded lattice (`compact_non_edges`, 21 isolated vertices), a **38-element** bounded lattice (`unordered_all_non_adj`, 31 isolated vertices), and a **58-element** bounded lattice (`ordered_all_non_adj`, 51 isolated vertices, matching the Lean construction).
2. **Triangle-Free Non-Complement Comparability (14 bounded lattices, 8 triangle-free):**
   - Triangle-free $\overline{(L \setminus \{0, 1\}, C)}$ (all verified equal to $\operatorname{Comp}(L \setminus \{0, 1\}, <)$): $\mathrm{Chain}_3$, $\mathrm{Chain}_4$, $B_2$, $M_3$, $M_4$, $N_5$, $\mathrm{Ordinal}_{L_2, L_2}$ (realizing $C_4 \sqcup K_2$ with no isolated vertices), and $\mathrm{Ordinal}_{L_2, L_1, L_1}$.
   - Non-triangle-free controls: $\mathrm{Chain}_5$, $B_3$, $B_2 \times \mathrm{Chain}_3$, $L_{\mathrm{compact}}(C_5)$, $L_{\mathrm{unord}}(C_5)$, and $L_{\mathrm{DM,ord}}(C_5)$.
3. **Transitive Orientation Obstruction (8 targets: 3 obstructed, 4 orientable, 1 non-orientable with triangles):**
   - Obstructed (triangle-free non-orientable complement, so $G \sqcup K_2$ cannot be $(L, C)$ for any bounded lattice $L$): $C_5$, $\overline{C_7}$, and $\overline{C_9}$.
   - Orientable controls: $C_4$, $P_4$, $\overline{C_6}$, and $K_3$.
   - Non-triangle-free non-orientable control: $C_6$ (whose complement $\overline{C_6}$ is the triangular prism with 2 triangles).

## Running the verifier

Run the verifier and unit tests from the repository root under both normal and `-O` execution:

```bash
python3 -B experiments/bounded-lattice-complement-graphs/verify_bounded_lattice_complement_graphs.py
python3 -O -B experiments/bounded-lattice-complement-graphs/verify_bounded_lattice_complement_graphs.py
python3 -B -m unittest discover -s experiments/bounded-lattice-complement-graphs -p 'test_*.py' -v
python3 -O -B -m unittest discover -s experiments/bounded-lattice-complement-graphs -p 'test_*.py' -v
```
