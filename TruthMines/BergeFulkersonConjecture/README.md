# Berge–Fulkerson Conjecture, Cut Reductions, and Petersen Snark Rigidity

Pure-kernel Lean 4 formalization of the **Berge–Fulkerson Conjecture** (D. R. Fulkerson, 1971;
C. Berge), its two-factor complement duality and implication hierarchy (**Berge's 5-Matching
Conjecture** and the **Fan–Raspaud Conjecture**), **Jaeger Petersen-coloring pullback**, non-weakening
**independent 3-edge-cut gluing** and **triangle contraction lifting**, and the complete 1-factor
classification, excessive-index-5 sharpness barrier, and $S_6$-uniqueness theorem for the
**Petersen snark**.

## Mathematical Background and Prior Art

**Fulkerson's Conjecture** (D. R. Fulkerson, *Blocking and anti-blocking pairs of polyhedra*,
*Math. Programming* **1**, 1971, 168–194; independently formulated by C. Berge) asserts that every
finite bridgeless cubic graph $G$ admits six perfect matchings $M_0, \dots, M_5$ covering every
edge of $G$ with multiplicity $2$ (`HasFulkersonCover`). Dropping any one matching yields five
perfect matchings covering every edge at least once (**Berge's 5-Matching Conjecture**,
`HasBergeCover`, i.e., excessive index $\chi'_e(G) \le 5$), which G. Mazzuoccolo (*J. Graph Theory*
**68**(2), 2011, 125–128) proved globally equivalent to the Berge–Fulkerson Conjecture across all
bridgeless cubic graphs, and taking any three of the six matchings yields a **Fan–Raspaud triple**
(`HasFanRaspaudTriple`, G. Fan and A. Raspaud, *J. Combin. Theory Ser. B* **61**, 1994, 133–138).

For 3-edge-colorable cubic graphs, doubling the three Tait color classes gives a trivial Fulkerson
cover (`hasFulkersonCover_of_isThreeEdgeColorable`), reducing the conjecture to **snarks**
(bridgeless cubic graphs that are not 3-edge-colorable). Standard cyclic-connectivity reductions
further eliminate triangles and nontrivial independent 3-edge cuts, restricting minimal
counterexamples to cyclically 4-edge-connected snarks of girth $\ge 5$ (or girth $\ge 4$). Recent
work has sharply reshaped this frontier:
- **Exhaustive snark census (March 2026)**: G. Brinkmann and S. Van Overberghe
  (*Algorithms for the generation of snarks*, `arXiv:2603.17789`, March 18, 2026) generated complete
  lists of girth-4 snarks up to $40$ vertices and girth $\ge 5$ snarks up to $38$ vertices, leaving
  the Berge–Fulkerson Conjecture open for snarks on $\ge 40$ vertices (girth $\ge 5$) and $\ge 42$
  vertices (girth $4$).
- **6-Cycle 4-Cover Duality (March 2026)**: N. Ulyanov (*Oriented Berge–Fulkerson Conjecture*,
  `arXiv:2501.05348v3`, March 24, 2026) studied the dual 6-cycle 4-cover formulation obtained by
  taking complements $E(G) \setminus M_i$ (`hasFulkersonCover_iff_hasSixTwoFactorFourCover`).
- **Disproof of Jaeger's Petersen Coloring Conjecture (October 2026)**: F. Jaeger (*Nowhere-zero
  flow problems*, 1988) conjectured that every bridgeless cubic graph admits a normal Petersen
  coloring (`HasPetersenColoring`), which pulls back the Petersen snark's Fulkerson cover to any
  Petersen-colorable graph (`hasFulkersonCover_of_hasPetersenColoring`). In October 2026
  (`arXiv:2608.10028v4`), an infinite family of counterexamples disproved the Petersen Coloring
  Conjecture, making direct structural reductions on `HasFulkersonCover` essential.
- **Claw-free and small-defect classes (2025–2026)**: Berge's 5-matching cover conjecture was
  established for bridgeless cubic graphs of coloring defect $3$ (J. Karabash, E. Máčajová,
  R. Nedela, and M. Škoviera, `arXiv:2210.13234v3`, January 2025) and for all bridgeless claw-free
  cubic graphs (`arXiv:2610.01137v2`, October 2026).

## Main Verified Results

1. **Core Structural Hierarchy (`DefsAndCoreEquivalences.lean`)**:
   - `even_card_of_isCubic`: handshake parity $|V(G)| \equiv 0 \pmod{2}$ for every finite cubic
     graph.
   - `hasBergeCover_of_hasFulkersonCover` and `hasFanRaspaudTriple_of_hasFulkersonCover`: every
     Fulkerson cover induces a 5-perfect-matching Berge cover and an empty-intersection
     Fan–Raspaud triple.
   - `hasFulkersonCover_of_isThreeEdgeColorable` and `edgePartition_of_hasFulkersonCover`: every
     3-edge-colorable cubic graph admits a Fulkerson cover, and every vertex induces three disjoint
     matching-index pairs in `Fin 6`.

2. **Non-Weakening Cut Gluing, Triangle Lifting, and Two-Factor Duality
   (`CutReductionsAndNonWeakening.lean`)**:
   - `permuteFulkersonCover`, `exists_perm_aligning_pairs`, and `incidentPairs_partition`:
     $S_6$-equivariance and transitive alignment of the three 2-element incident-edge fibers of
     `Fin 6` at any degree-3 vertex.
   - `hasFulkersonCover_iff_hasSixTwoFactorFourCover`: exact complement equivalence between
     `HasFulkersonCover G` and `HasSixTwoFactorFourCover G` on every finite cubic graph.
   - `hasFulkersonCover_of_independentThreeEdgeCut`: glues Fulkerson covers of `leftCutGraph G A u`
     and `rightCutGraph G A w` across any independent 3-edge cut separating $A$ from $A^c$.
   - `hasFulkersonCover_of_iso`, `hasFulkersonCover_completeFour`, and
     `hasFulkersonCover_of_triangleContraction`: transports Fulkerson covers along graph
     isomorphisms and lifts any Fulkerson cover of `triangleContractedGraph G a b c a' b' c'` back
     to $G$ by gluing with $K_4$.

3. **Petersen Snark Obstruction, Excessive Index $5$, $S_6$-Uniqueness, and Jaeger Pullback
   (`PetersenAndSnarkCovers.lean`)**:
   - `petersenGraph_isCubic`, `petersenGraph_isBridgeless`, and `petersenGraph_isBridgelessCubic`:
     pure-kernel 4-step detour proof that the 10-vertex Petersen graph is bridgeless cubic.
   - `petersenGraph_not_isThreeEdgeColorable`: pure-kernel spoke-parity and fixed-point-free
     involution proof that the Petersen graph is not 3-edge-colorable (outer 5-cycle adjacency
     $\pm 1 \pmod 5$ vs. inner pentagram adjacency $\pm 2 \pmod 5$).
   - `petersenGraph_hasFulkersonCover` and `petersenGraph_perfectMatching_iff`: constructs
     `petersenFulkerson` and classifies **all** perfect matchings of `petersenGraph` via the
     4-vertex independent set $\{0, 2, 8, 9\}$, proving `petersenGraph` has **exactly $6$** perfect
     matchings.
   - `petersenGraph_not_hasFourMatchingCover`: proves $\chi'_e(\mathrm{Petersen}) = 5$
     (`¬ HasFourMatchingCover petersenGraph`), certifying that Berge's constant $5$ cannot be
     improved to $4$.
   - `petersenGraph_fulkersonCover_unique_up_to_perm`: proves every Fulkerson cover of
     `petersenGraph` is a permutation of `petersenFulkerson`.
   - `hasFulkersonCover_of_hasPetersenColoring`: proves Jaeger's functorial pullback from
     `HasPetersenColoring G` to `HasFulkersonCover G`.

## Module Overview

| File | Description |
| --- | --- |
| `DefsAndCoreEquivalences.lean` | Core predicates (`IsBridgelessCubic`, `HasFulkersonCover`, `HasBergeCover`, `HasFanRaspaudTriple`, `IsThreeEdgeColorable`), vertex-count parity, and hierarchy implications |
| `CutReductionsAndNonWeakening.lean` | `S_6` fiber alignment, 6-two-factor 4-cover duality, independent 3-edge-cut gluing, isomorphism invariance, and triangle-contraction lifting |
| `PetersenAndSnarkCovers.lean` | Petersen snark non-3-edge-colorability, complete 1-factor classification, excessive-index-5 barrier, $S_6$-uniqueness of Fulkerson cover, and Jaeger Petersen-coloring pullback |
| `Questions.lean` | `#frontier` registrations (3 settled theorems, 3 open conjectures) |
