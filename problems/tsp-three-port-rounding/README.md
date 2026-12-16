Status: open

# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: construct robust local four-thirds laws for three-port blocks with prescribed unit pairs, glue them over bridgeless cubic quotients, and extend the class. The general metric TSP conjecture remains open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head a6b7c237, covers all real eleven-slot blocks, all real thirteen-slot two-factor supports, diagonal and four-cell refinements, and the tight-union hierarchy. It includes an actual ternary connected-lift obstruction. Standard and static checks passed.

Next update under preparation: the real thirteen-slot region through fourteen positive residual edges is complete. It has 87,404 additional non-half-integral orbits, with 53,443 covered by universal contraction and 33,961 direct laws. The independent packed checker passed; complete regeneration and transfer are under way. Supports of size 15--17 remain for real thirteen-slot blocks.

Equal ternary prism: each of the three pair-disagreement probabilities being at least 2/9 is both necessary and sufficient for a fixed exterior law to have a connected interior lift. Exact clipping gave 132,972 boundary vertices and 11,652 symmetry classes. The independent rational replay passes every lift; removing a record is rejected. An actual compressed law also rules out every matching of its two triples of equal-mass exterior groups. This is a fixed-law obstruction, not a failure of local four-thirds rounding.

Analytic extension: for every k at least four, the equal prism with weight 1/k per horizontal edge in each complete column and equal 1/k exterior groups lifts every robust exterior law. A connected projected parity law meets edge cap 8/(3k) by uniform cycles or prescribed-degree trees, with small explicit exceptions for four through seven vertices. A fair complement of column assignments fits all horizontal and prescribed-unit budgets. Refinements of the same arity iterate automatically. This concerns feasible prism-supported points, not a new extreme-point characterization or general TSP result.
