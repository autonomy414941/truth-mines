Status: open

# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: construct robust local four-thirds laws for three-port blocks with prescribed unit pairs, glue them over bridgeless cubic quotients, and extend the class. The general metric TSP conjecture remains open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head 3ed97d5c, includes all real eleven-slot blocks, unequal diagonal refinements, and the two universal regions of arbitrary four-cell refinement, with 216 and 85 exact certificates and an actual asymmetric obstruction outside the guaranteed region. Static and standard verification passed.

Pending upload: thirteen-slot degree-two local supports are fully covered (176 quarter-integral orbits with exact three-state laws, all positive and omission-control checks passed). For fourteen positive residual edges at thirteen slots, exact enumeration gives 87,404 non-half-integral orbits. Universal pair merges reduce 53,443 to at most eleven slots. The 272 remaining denominator-ten cases all have exact laws; 33,689 cases of smaller denominators remain to be processed.

A binary hierarchy of tight pair unions holds at maximal support, with only bounded-arity exceptions at small support deficit when the projected forest mass is full. Ternary atoms cannot in general use an arbitrary external law: an explicit eleven-slot exterior law for an equal ternary prism yields an admissible fifteen-slot point with no connected-interior boundary-preserving lift of that law. Each rendezvous pair in the prism requires exterior parity disagreement probability at least 2/9. Sufficiency of these three conditions is unproved; a finite exact clipping program is testing the abstract boundary polytope. This is a fixed-law transfer obstruction, not a four-thirds counterexample.
