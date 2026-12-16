Status: open


# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: construct robust local four-thirds laws for three-port blocks with prescribed unit pairs, and glue them over bridgeless cubic quotients. The general metric TSP conjecture remains open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head a6b7c237, contains complete real eleven-slot coverage and real thirteen-slot two-factor supports, diagonal and four-cell refinements, maximal/near-maximal hierarchy, and a realizable ternary connected-interior obstruction. Static and standard checks passed for that head.

A further staged update covers all real thirteen-slot points with at most fourteen positive residual edges (87,404 relevant extreme orbits; 53,443 universal contractions and 33,961 direct laws), the exact equal-ternary-prism criterion and real Hall obstruction, and equal/near-uniform complete-column prisms of all arities at least four. Exact packaged replay passed locally, including complete regeneration of the thirteen-slot catalogue. Transfer and submission checks passed; standard verification is still running before publication.

A newer analytic family uses sparse complete-bipartite columns. Balanced K_{r,r} works for every r>=2, and one-vertex-unbalanced K_{r,r-1} works for r>=4 with exterior mass on the larger part. The proofs build projected connected parity laws using prescribed-degree bipartite trees and a finite small-motif table, then apply the same fair column complement. Equal-degree and nonuniform column versions have been documented; the finite table passed exact replay. These results concern feasible prism supports, not general extreme points.

The remaining fifteen-edge thirteen-slot case has 803 uncolored support shapes after exact quotienting: 667 degree-space dimension two, 133 dimension three, and three dimension four. A partial checkpoint of 591 shapes yielded 415,422 distinct weighted orbits, of which 147,525 had no first universal two-pair merge. Dimension three and four generation has started; the integer four-dimensional intersection code passed direct substitution of 999 nonsingular systems. No completeness or infeasibility is asserted for fifteen-edge supports. Next: complete enumeration and test direct robust local laws for the unmerged orbits.


Latest fifteen-edge exploratory replay: 134 hash-selected, nonmergeable orbits across available denominators each yielded an exact robust law of connected states. This is only a stratified scout, not a full positivity certificate. Both exact orbit-generation shards continue.
