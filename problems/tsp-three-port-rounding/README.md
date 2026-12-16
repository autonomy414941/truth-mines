Status: open

# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: construct robust local four-thirds laws for three-port blocks with prescribed unit pairs, and glue them over bridgeless cubic quotients. The general metric TSP conjecture remains open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head a6b7c237, contains complete real eleven-slot coverage and real thirteen-slot two-factor supports, diagonal and four-cell refinements, maximal/near-maximal hierarchy, and a realizable ternary connected-interior obstruction. Static and standard checks passed.

A further update has been staged: all real thirteen-slot points with at most fourteen positive residual edges (87,404 relevant extreme orbits; 53,443 universal contractions and 33,961 direct laws), the exact equal-ternary-prism criterion and real Hall obstruction, and equal/near-uniform complete-column prisms of all arities at least four. Exact packaged replay passed locally, including complete regeneration of the thirteen-slot catalogue. Transfer and submission checks now passed; standard verification is running before publication.

A newer analytic family uses sparse complete-bipartite columns. Balanced K_{r,r} works for every r>=2, and one-vertex-unbalanced K_{r,r-1} works for r>=4 with exterior mass on the larger part. The proofs build projected connected parity laws using prescribed-degree bipartite trees and a finite small-motif table, then apply the same fair column complement. Equal-degree and nonuniform column versions are documented. The finite table passed independent exact replay. These are results about feasible prism supports, not a characterization of general extreme points.

Next remaining thirteen-slot support size is fifteen. The 3,342 positive labeled support presentations are being quotiented exactly and the degree-space dimension-two part is under checkpointed enumeration. For general near-maximal support, positive-weight Kruskal layers also give a laminar active basis; explore imposing those relations directly rather than arbitrary subsets.
