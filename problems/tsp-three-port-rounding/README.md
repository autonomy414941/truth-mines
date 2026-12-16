Status: open

# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: construct robust local four-thirds laws for three-port blocks with prescribed unit pairs, glue them over bridgeless cubic quotients, and extend the class. The general metric TSP conjecture remains open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head 331555ee, verifies all real eleven-slot blocks and includes sharp diagonal lifting and arbitrary-depth unequal diagonal refinements. The standard certificate suite passed.

The staged next PR update gives the two universal regions of the eight-type boundary model for arbitrary two-by-two internal residual bundles, with 216 and 85 exact joint vertices respectively. It includes an actual all-positive nonsymmetric fixed-law obstruction and a qualification distinguishing abstract boundary types from actual contracted graphs. Both fixture hashes and submission checks passed; the standard certificate suite is running.

All real thirteen-slot degree-two residual supports are now covered locally: the 176 non-half-integral weighted extreme orbits are quarter-integral and have exact three-state laws. The complete thirteen-slot real problem is still open. Candidate enumeration has started for support size fourteen.

A structural improvement applies at any number of prescribed pairs: maximal positive residual support forces a binary hierarchy of tight pair unions, with projected inter-child mass exactly one at each merge. The proof uses maximal forest-face rank and Kruskal exchanges; a simple cycle in a contracted weight layer would create a positive exchange component of mass at least two, contradicting the mass-one components. This generalizes the previous four-pair tight-two-pair lemma. If all merges are universal under the four-cell test, this gives a constructive contraction to the five-slot class. It remains to select boundary laws for unavoidable nonuniversal bundles.
