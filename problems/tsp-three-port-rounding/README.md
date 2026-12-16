Status: open

# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: find robust local four-thirds laws for three-port blocks with prescribed unit pairs and glue them over bridgeless cubic quotients. The general metric TSP conjecture is open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head 3ed97d5c, verifies all real eleven-slot blocks, unequal diagonal refinements, and the orientation and sparse regions for four-cell pair refinement. The staged update includes the complete real thirteen-slot degree-two subregion (176 extra quarter-integral extreme orbits), maximum-support and near-maximum hierarchy lemmas, and a realizable fixed-law obstruction for the ternary prism. Static checks passed; the standard gate is running.

With fourteen residual edges at thirteen slots, 53,443 orbit representatives reduce to eleven slots or fewer. All 272 otherwise unresolved denominator-ten cases and an additional exact-checked partial set of 1,752 cases pass. Remaining orbits are being processed in restartable shards. This does not complete fourteen-edge coverage.

The equal ternary prism now has an analytic sufficient window for connected-interior lifting of a fixed law: every pair's left-right exterior disagreement is in [2/9,2/3]. The lower cut bounds alone exactly characterize the projected three-vertex horizontal law; the upper bounds let a fair left-right complement meet all original unit limits. A realizable law at disagreement (8/9,2/9,2/3) nevertheless lifts, so the upper condition is not necessary. Whether the lower bounds suffice for all abstract exterior laws remains unresolved. A fixed rule depending only on one state type was numerically infeasible; an adaptive rule can use the entire exterior law. The exact polytope clipping attempt is checkpointed.
