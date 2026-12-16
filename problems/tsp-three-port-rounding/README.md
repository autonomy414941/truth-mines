Status: open





# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: robust four-thirds laws for three-port blocks with prescribed unit pairs, glued over bridgeless cubic quotients. The general metric TSP conjecture remains open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head 57b27e6b, now includes all real thirteen-slot points with at most fourteen positive residual edges, along with the previous complete eleven-slot results and diagonal and four-cell refinement regions. The fourteen-edge catalogue contains 87,404 relevant extreme orbits, of which 53,443 reduce universally and 33,961 have exact direct laws. Full catalogue regeneration, the submission gate, and the standard suite passed.

The same update gives the exact equal-ternary-prism criterion (each matched disagreement probability at least 2/9), a realizable Hall obstruction to rematching, and uniform and specified nonuniform complete-column prism lifts for every arity at least four.

Sparse complete-bipartite column proofs remain a separate next contribution: balanced K_{r,r} for r>=2 and K_{r,r-1} for r>=4 with exterior mass on the larger part. Their small exact motif checker passed. They concern feasible prism supports, not general extreme points.

The fifteen-edge case has 803 uncolored supports: 667 of degree-space dimension two, 133 of dimension three, and three of dimension four. Enumeration continues. A stratified scout found exact laws on all 134 selected nonmergeable weighted orbits; this is not completeness. A bounded follow-up uses cached topology decks to search additional nonmergeable weighted orbits and verifies each discovered law rationally. Next: complete enumeration and formalize the checked bipartite-prism contribution.


The balanced and one-vertex-unbalanced bipartite-prism proof and its independent small-motif checker are staged for the same draft PR. The valid motifs passed under optimized execution, a deliberately disconnected motif was rejected, and the submission gate passed. The full standard suite is running before the update can be published.


The degree-space dimension-two enumeration for fifteen residual edges is now complete: 607,343 relevant weighted orbits among its 667 uncolored shapes. A first universal contraction works on 382,929; 224,414 need a direct law or a stronger reduction. The dimension-three/four shards are still partial. A bounded second direct-law batch is now running from the 4,800 already checked states of the orbit search.


The fifteen-edge direct-law batch has passed exact checks on more than 13,400 nonmergeable weighted orbits without an observed failure. A separate benchmark canonicalizes only the unweighted support and transports the laws back exactly; the first 600 yielded no deck-cache reuse, so relabeling is not a useful speedup for this part of the catalogue. The outstanding higher-dimensional generation is now also processed in descending shape order with atomic checkpoints.


Direct exact replay now has no observed failure on 18,800 nonmergeable weighted orbits. An independent native state-deck enumerator produced exactly the same complete state sets as the Python version on all 64 trial supports, with measured deck-generation time 0.25s versus 2.13s for this sample. A further bounded batch uses the faster generator while retaining rational per-law replay. The fifteen-edge completeness claim remains open.
