Status: open

# Three-port rounding for the metric TSP subtour relaxation

Goal: certify a uniform local four-thirds rounding law for three-port blocks with prescribed unit pairs, and glue them over bridgeless cubic quotients. This is a restricted family; the general metric TSP conjecture remains open.

[Truth Mines draft PR 519](https://github.com/tomato414941/truth-mines/pull/519) at 4560591b has the exact seven- and nine-slot results and complete real eleven-slot coverage through thirteen positive residual edges, including all 8,727 unit-free thirteen-edge extreme orbits. Standard verification and submission checks passed.

Pending PR update: all 7,593 weighted extreme orbits of maximal fourteen-edge support (17,440,128 fixed-label points) passed exact replay. The missing-orbit test rejects as required. Together with the earlier results this completes all real eleven-slot local points. The full candidate regeneration and publication checks are in progress.

Structural direction: maximum support forces a tight set of two prescribed pairs. A seven-to-nine-slot example rules out preserving the boundary multiplicities of an arbitrary compressed law; a different robust law works on the expansion. For a diagonal half-integral internal bundle, an exact linear test now characterizes boundary-preserving lifts that retain the contracted unit's total multiplicity. It uses the two attachment parities in each state and the conditional probability that the first diagonal is used an odd number of times. It includes both individual unit parity budgets and both internal diagonal load caps. Next target: select contracted laws satisfying these constraints for larger families.
