# Uniform Connected Spanning Subgraphs and Weighted Cube Forests

## Claims

1. **Positive edge covariance for uniform connected spanning subgraphs (`connected-subgraph-counterexample`, standard tier):**
   - `verify.py` verifies by two independent exact integer methods (enumeration of all `2^15` background edge subsets and root-component inclusion-exclusion over vertex subsets) that subdividing Guo's 8-vertex core with path lengths `(18, 73, 1159, 385)` yields a 3,701-vertex, 3,710-edge simple graph where the two vertex-disjoint marked edges have strictly positive covariance under the uniform connected spanning subgraph measure.
2. **Weighted forest Rayleigh positivity on the cube and cycle-square certificates/obstructions (`weighted-forest-cube-and-core`, standard tier):**
   - `verify_forest_squares.cpp` certifies Erickson's prescribed cycle-square identity on Guo's 8-vertex core (7 edge-pair orbits / 64 pairs, including Guo's marked pair `01,67`; 3 incompatible orbits / 72 pairs) and on every edge pair of both 1-edge proper minors of the 3-cube (55 pairs each).
   - `verify_cube_forests.py` certifies strict negative covariance across all 4 edge-pair orbits (66 pairs) of the 3-cube: nonnegative coefficients for incident and face-parallel pairs, exact cycle-square identity for opposite-parallel pairs, and bounded-ratio / two-activity certificates for the skew pair.
   - `verify_unrestricted_cube_activities.py` certifies arbitrary positive edge activities on the skew pair using the exact integer Gram-matrix certificate `cube-skew-gram.jsonl` (1,218 positive-definite blocks across degrees 7–11 verified by exact Bareiss elimination).
   - `verify_three_cube_activities.py`, `verify_sign_obstruction.py`, and `verify_unit_vector_obstruction.py` verify the 3-activity partition cover (9,330 partitions) and the exact obstructions ruling out prescribed cycle-square and unit-vector representations for the skew pair.

## Verification

```sh
python3 -E -B -O tools/verify_certificates.py certificates/uniform-connected-subgraphs --tier all
```
