Status: open






# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: robust four-thirds laws for three-port blocks with prescribed unit pairs, glued over bridgeless cubic quotients. The general metric TSP conjecture remains open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head 504bb6bc, now includes all real thirteen-slot points with at most fourteen positive residual edges, along with the previous complete eleven-slot results and diagonal and four-cell refinement regions. The fourteen-edge catalogue contains 87,404 relevant extreme orbits, of which 53,443 reduce universally and 33,961 have exact direct laws. Full catalogue regeneration, the submission gate, and the standard suite passed.

The same update gives the exact equal-ternary-prism criterion (each matched disagreement probability at least 2/9), a realizable Hall obstruction to rematching, and uniform and specified nonuniform complete-column prism lifts for every arity at least four.

Sparse complete-bipartite column proofs remain a separate next contribution: balanced K_{r,r} for r>=2 and K_{r,r-1} for r>=4 with exterior mass on the larger part. Their small exact motif checker passed. They concern feasible prism supports, not general extreme points.

The fifteen-edge case has 803 uncolored supports: 667 of degree-space dimension two, 133 of dimension three, and three of dimension four. Enumeration continues. A stratified scout found exact laws on all 134 selected nonmergeable weighted orbits; this is not completeness. A bounded follow-up uses cached topology decks to search additional nonmergeable weighted orbits and verifies each discovered law rationally. Next: complete enumeration and formalize the checked bipartite-prism contribution.


The balanced and one-vertex-unbalanced bipartite-prism proof and exact motif checker are now published in the same draft PR. The validity and negative-control tests, static gate, and standard suite passed.


The degree-space dimension-two enumeration for fifteen residual edges is now complete: 607,343 relevant weighted orbits among its 667 uncolored shapes. A first universal contraction works on 382,929; 224,414 need a direct law or a stronger reduction. The dimension-three/four shards are still partial. A bounded second direct-law batch is now running from the 4,800 already checked states of the orbit search.


The fifteen-edge direct-law batch has passed exact checks on more than 13,400 nonmergeable weighted orbits without an observed failure. A separate benchmark canonicalizes only the unweighted support and transports the laws back exactly; the first 600 yielded no deck-cache reuse, so relabeling is not a useful speedup for this part of the catalogue. The outstanding higher-dimensional generation is now also processed in descending shape order with atomic checkpoints.


Direct exact replay now has no observed failure on 18,800 nonmergeable weighted orbits. An independent native state-deck enumerator produced exactly the same complete state sets as the Python version on all 64 trial supports, with measured deck-generation time 0.25s versus 2.13s for this sample. A further bounded batch uses the faster generator while retaining rational per-law replay. The fifteen-edge completeness claim remains open.


New separate candidate: the balanced prism lift survives removing an arbitrary h-regular bipartite spanning subgraph from K_{r,r}, for r>=36h+6 (one perfect matching: r>=32). Use uniform residual weight (2r-1)/(2r(r-h)), exterior weight 1/(2r), degree-at-most-three parity trees, and degree-preserving switches: after deleting forbidden edge (u,v), root its two components at u and v and choose an edge with a right child on the u side or left child on the v side. At least ceil((2r-2)/3) choices preserve the tree, at most 6h create another forbidden edge, and at most three choices per forbidden endpoint create a given allowed edge. Repair adds at most 12h/((r-1)(ceil((2r-2)/3)-6h)) expected use to a given allowed edge. The one-matching case loses no choices. Uniform allowed toggling changes both side odd counts if needed; it costs at most 1/(r(r-h)) per edge. The independent check enumerated 3,600 maximum-degree-three trees of K_{4,4} and 86,400 valid switches, and checked 2,200 numerical cases of the analytic bound. Restricted to this regular-deletion family; this is not in the published head yet.
