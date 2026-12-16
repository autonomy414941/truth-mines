Status: open

# Hadwiger–Nelson problem in the plane

Decide whether the Euclidean unit-distance graph has chromatic number six or seven.

[Truth Mines draft PR #518](https://github.com/tomato414941/truth-mines/pull/518) gives a six-colouring for all 105 antipodal unit-direction pairs of M2, excluding seven-chromatic witnesses in M2, not the plane. An exact interval check extends the same outer parameters to 38 of the 42 extra M3 pairs after reselecting the profile; this is not a full M3 certificate.

Uniform nondegenerate parameter feasibility at arbitrarily high levels would imply a planar six-colouring by weak-star compactness of the profiles and density of directions. A new analytic obstruction rules out that eventual strategy throughout a neighborhood of the M2 parameter tuple: the same-column constraints alone force p <= sqrt(1-H^2) + sqrt(1-beta^2) - lambda(H+beta) for all-direction feasibility when the corresponding sheared shifts have positive horizontal component. At the M2 parameters the right side is less than 1.824 but p=1.83901. This does not rule out a different compact parameter region or a different tile family. Next step: derive all-direction constraints from the adjacent-column interactions independently and test whether there is any parameter region left, otherwise pivot tile families.
