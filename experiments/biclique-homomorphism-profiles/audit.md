# Verification and review

## Blind derivation

A Claude Opus 5.5 session received the biclique decision problem and hints about incidence graphs, formal interpolation and signed pairs. It had no manuscript, code or tools. It reconstructed a polynomial-time many-one reduction using the bipartite complement convention throughout. Its version multiplies by a common mixed monomial and evaluates the symmetrized difference on the diagonal to rule out cancellation. It obtained containment separately from a finite grid and closure of GapP under polynomial sums of squares. It also recovered the cograph implication and distinguished Turing from many-one reductions. Verdict on the full biclique classification: accepted. The balanced-only strengthening and the explicit individual probes were checked in the manuscript review.

## Manuscript review

A separate Claude Opus 5.5 session inspected the complete proof. It checked the integer coefficient bound and both dominant-base inequalities, circuit consistency, projection of the cover polynomial, interpolation signs, the number of copies at each multiplication, and detection by uncolored balanced tests. Its mathematical verdict was ACCEPT. It requested clarification of the empty target, fixed bipartite yes-instance and circuit parts and suggested a self-contained polynomial-size clique filter. The revision incorporates those points. The published linear-size filter and the cited Turing-reduction theorem were also checked directly in the MFCS paper.

A further independent reading of the revised manuscript by Claude Opus 5.5 returned **ACCEPT**, including the self-contained filter, the integer bounds for both probes, output size, and all exceptional cases. Bibliographic checks were performed separately against the primary texts listed in [Sources](sources.md).

## Exact replays

- `verify.py` constructs actual bipartite inputs and reconstructs their independent-set polynomial values from the resulting adjacency matrices. Three pairs, including a yes-instance with different graphs, give 75 graph-level interpolation identities. The first nontrivial example has uncolored $K_{3,3}$ counts 159224 and 159080. Seven ordinary-graph filters are checked from their edges. Changing the cofactor signs or replacing a join by disjoint union is detected.
- For `independent.py`, a separate Claude Opus 5.5 session wrote a standard-library replay from the mathematical specification, without the manuscript or first implementation. It enumerates every labeled four-vertex graph, compares onto-map recurrences, ordered support sums and direct homomorphism counts, and checks both single probes. It independently derives the projection by polynomial arithmetic on 14 incidence graphs. Transposing shores extracts edge covers; taking the top coefficient extracts subsets incident to no edge. A comparison in the orientation control was normalized to the same Vandermonde factor in the final replay.
- The balanced-profile collision on five vertices is separated by $K_{1,2}$. The ten-cycle and two five-cycles agree on the tested full profile, while an eight-cycle and two four-cycles are separated. Both replays run with `python3 -E -B -O` and use integer arithmetic.
