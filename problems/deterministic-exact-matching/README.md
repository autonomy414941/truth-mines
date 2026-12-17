# Deterministic Exact Matching

Status: open

Can one decide in deterministic polynomial time whether a graph with red and blue edges has a perfect matching using exactly k red edges? An unconditional quasipolynomial algorithm even for the bipartite case would change the frontier.

* Literature. [Goel](https://arxiv.org/abs/2612.04427) uses permanent hardness to derive a 2^(n^o(1)) deterministic algorithm; the quantitative bound using [OpenAI Family 379](https://github.com/openai/math/blob/main/CONTENTS.md#family-379) still has two exponentials. The [bipartite polynomial-time claim](https://arxiv.org/abs/2604.01571) was withdrawn. Family 120 addresses cardinality, without the red count prescription.
* Strategy (argument to test). A target coefficient of a symbolic Pfaffian is multilinear in the edge variables. This matters for reconstructing a generator polynomial from an alleged vanishing identity. Examine the low-degree witness before the permanent projection in the tensor-price argument, and try to replace the full seed grid with tests of bounded support or special structure. Look for an algorithm avoiding a separate reconstruction cost at every edge. Check both cases of the expansion dichotomy.

## Exploring the modular obstruction

* Literature. [Silina](https://arxiv.org/abs/2511.03863) handles avoiding a single residue by the linear matching lattice. The abstract of [Shevtsov](https://doi.org/10.5281/zenodo.24951127) reports a classification and a polynomial algorithm for a prescribed residue modulo three on bipartite graphs. [Goel](https://arxiv.org/abs/2612.04427) identifies the first nonbinary group as a previously intractable target in general graphs. Check for newer claims on nonbipartite graphs.
* Argument to test. Over the field of three elements the indicator of a prescribed residue of w·x is a quadratic polynomial in the matching vector x. The span of the second tensor powers of these vectors would suffice. Explore whether one can detect the missing rank-one quadratic by linear tests on faces, avoiding the seed-grid growth in a generic permanent-based reconstruction.

## Current results

* Argument. The multilinear hybrid with a degree-d generator permits reconstruction at a seed of support s from a failed test on supports through s+d, by Taylor inversion. This may cost d fresh positions at each edge; no quasipolynomial saving follows without simultaneous control.
* Computation. For prescribed residue modulo three on general graphs, requiring symmetric second moments with each row in the span of matchings containing that edge, even with the target equality, is insufficient. A ten-vertex example in the log passes this relaxation with target 2 while only 0 and 1 occur. A 16-vertex cubic example also shows that a matching in a missing-residue instance need not have its residue fixed by any two of its edges.
* Argument. Delete edges that force an unwanted residue. In the remaining graph test each edge e by forcing e. On that face an ordinary real linear lift of the 0/1 residues is recognizable by interpolating on a perfect matching lattice basis and optimizing. A lift or an empty result from further fixing-edge deletions permits deleting e globally. Finding just one eliminable edge in each no-instance suffices for a polynomial algorithm, since if no such edge remains one could infer a yes-instance. The structural assertion is open.
* Computation. Both tests found an eliminable edge for all 8,328 qualifying binary residue patterns (modulo complement) over the graph ranges in the log, including all connected cubic graphs on 12, 14 and 16 vertices. The tests used explicit perfect matchings and exact elimination. A promising next step is to study how a non-liftable coloring can survive fixing each edge, using the structure of alternating cycles. No claim of a general algorithm.


## New active route: packing prescribed-residue alternating cycles

[Argument, elementary reduction, not a novelty claim] Fix a perfect matching M with a different residue from the target, and measure changes in Z/3Z relative to M. A matching of relative residue 2 exists exactly when an M-alternating cycle of increment 2 exists, or two vertex-disjoint M-alternating cycles of increment 1 exist. Indeed symmetric difference with M is a disjoint union of simple alternating cycles: if it has no increment 2, its number of increment-1 cycles must be 2 modulo 3. Flipping either the single cycle or the disjoint pair is sufficient.

[Unverified] Examine a constructive alternating-cycle packing-versus-small-transversal statement compatible with forced matching faces. Its point would be to give a polynomial algorithm for the prescribed-residue case on general graphs, not merely a lattice test on an explicitly enumerated matching polytope. A transversal statement alone is not yet an algorithm, and this is not an algorithm for exact integer red count. Compare the closest general-graph result of Goel (arXiv:2612.04427) and the reported bipartite modulo-three result before claiming any advance.


## Affine-lift obstruction via small relations

[Argument] In a no-instance, translate the two surviving residues to 0 and 1. The resulting matching label f preserves every relation between two matchings and two matchings with the same edge multiset: the imbalance is a multiple of 3 in [-2,2]. An affine lift exists exactly when all integral relations preserve f, by rational row-space/kernel duality. When the perfect-matching toric ideal is generated in degree at most 3, the only possible obstruction is the same cubic multigraph with a decomposition into three 0-label matchings and also a decomposition into three 1-label matchings. This follows by following the generator moves within each edge-multiset fiber. For a forced-edge face a cubic obstruction retains three copies of the forced edge.

[Source] [Mori, Motomura, Ohsugi, Tsuchiya](https://arxiv.org/html/2501.19209v2), Theorem 1.1 and Proposition 6.9 give degree at most 3 for the bipartite perfect-matching polytope; the corresponding bound 4 for general graphs is their Conjecture 1.6, not an available theorem. This observation is a structural diagnostic, not a new algorithm or a verified general degree bound.

[Unverified next step] Characterize when cubic obstructions can persist on every forced-edge face. Seek a non-bipartite argument that is independent of the conjectural generation bound, or an explicit counterexample to the edge-elimination route.


## Pairwise exchange restriction for a missing residue
[Argument] Normalize the two surviving residues to 0 and 1. For any two matchings M and N with the same residue, every alternating cycle in their symmetric difference has increment zero relative to M. For any pair with different residues, exactly one of those cycles has nonzero relative increment. Indeed each cycle can be flipped individually, so every nonzero increment must be the sole other available label minus the starting label. Flipping two disjoint such cycles would then give the missing residue. This proves both statements and shows, in particular, that any Cartesian factorization of matching choices can have nonconstant residue on at most one independent factor. It neither detects the missing residue efficiently nor extends to exact integer count.
[Next] Seek compatibility of the single-changing-cycle property across forced-edge faces. Use a basis of matching differences over the field of three elements: after fixing the base label at zero, enumerate binary images of basis vectors that are themselves matching differences; every other matching is a linear condition requiring its image in {0,1}. Compare real affine rank on each forced face for surviving patterns. Enumeration is only a search for a structural witness, not an algorithm for the general input. The current subexponential benchmark remains Goel (arXiv:2612.04427).

---

## Complete-graph baseline for the affine lift search
[Computation, exact integer elimination, no Lean] In K6, 101 normalized binary label patterns arise from edge labels over the field of three elements, and 15 fail an affine lift over the reals. Every forced-edge face is K4 (with one fixed edge) and always lifts. In K8 all 533 normalized patterns lift. Enumeration fixes the base matching label at zero and selects a basis of original matching differences over the field of three elements (dimension 9 and 20 respectively). Each basis matching label ranges in {0,1}. Expand every other matching difference in those original basis vectors and immediately reject a forced coefficient of 2 after assigning its last basis coordinate. Test affine lift by integer row elimination including the right-hand side; the all-ones affine column is redundant given a constant matching cardinality. K10 and sparse nonbipartite graphs are not certified by this computation. Next, search sparse forced-edge obstructions or prove compatibility between face restrictions.
