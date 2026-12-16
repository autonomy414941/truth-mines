Status: open

# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: construct robust local four-thirds laws for three-port blocks with prescribed unit pairs, glue them over bridgeless cubic quotients, and extend the class. The general metric TSP conjecture remains open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head 331555ee, verifies all real eleven-slot blocks and now includes the sharp diagonal fixed-law criterion and arbitrary-depth unequal diagonal refinements. Its standard certificate suite and submission checks passed.

Pending PR update: complete lifting criteria based on the abstract eight boundary types for arbitrary two-by-two residual bundles. Both orientation masses at least one quarter suffice (216 joint extreme points). If the smaller orientation is below one quarter, a smaller entry of the larger orientation at most one quarter also suffices (85 joint extreme points). All 301 laws passed exact replay. Outside these regions there is an abstract type obstruction, not claimed to be realizable for every mixture. In addition to the earlier symmetric obstruction there is now an actual nonsymmetric all-positive example. At thirteen and fourteen positive residual edges, respectively, 5,873 and 5,021 of the certified eleven-slot extreme orbits have a universally liftable tight two-pair set; the remaining cases can require a specially selected law.

Next: larger true extreme families, beginning with thirteen slots whose residual positive support has degree two, and boundary-law selection for the tight pairs outside the universal criterion. The degree-two enumeration is under way; no general thirteen-slot real theorem is claimed yet.
