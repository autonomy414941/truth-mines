Status: open

# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: construct robust local four-thirds laws for three-port blocks with prescribed unit pairs and glue them over bridgeless cubic quotients. The general metric TSP conjecture remains open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), commit a9507118, now verifies all real eleven-slot blocks, including all 7,593 maximal-support extreme orbits, in addition to the smaller and half-integral families. The standard certificate suite passed; the complete candidate keys were independently matched against the laws.

Pending extension: an exact criterion for fixed-law lifting of unequal diagonal bundles. With designated endpoint attachment groups of the prescribed masses, a lift exists exactly when the two selected exterior parities disagree with probability at most two thirds. Once a split succeeds, a prescribed recursive grouping retains the criterion at either child. A tenth-integral root with diagonal weights 1/5 and 4/5 was replayed exactly through nineteen slots. For equal diagonal weights, at least one of the two possible matchings always works.

A further universal theorem eliminates the need to choose a special law when the total residual mass in each of the two diagonal orientations of a four-cell bundle is at least one quarter. This includes asymmetric and zero-cell matrices. The joint boundary-and-bundle polytope has 216 exact vertices; all corresponding laws were obtained and exactly checked. The common orientation threshold is sharp, as witnessed within the symmetric family. On a side with marginal in [1/8,7/8], both descendants can be further refined by selecting off-diagonal weights 1/8 and adjusting the two diagonal weights to that marginal. Publication packaging and the independent fixture check are under way.
