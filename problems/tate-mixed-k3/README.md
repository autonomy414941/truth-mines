Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

An ample degree-two joint image with isolated singularities and a smooth projective SNC resolution must have one exceptional surface carrying the entire orbit of 2n(n-1) non-opposite two-axis Frobenius weights in H^2. The trace square supplies one such eigenvalue by the elliptic division-algebra argument; Poincare duality puts its inverse in H^2 of the resolution. It cannot come from H^2 of the divisor itself by ample weak Lefschetz. Leray and isolated support put it in H^2 of the exceptional fibers; the weight-two part of the SNC spectral sequence comes from the individual smooth exceptional surfaces. A single such surface then contains the entire orbit by rationality of its Frobenius polynomial, after extension to define all components.

For the Picard-two height-ten example this requires a single surface with b_2 at least 181 and at least 45 eigenvalues of slope 0.8. For ordinary multiple points with smooth projective tangent cones the Betti formula forces at least one multiplicity to be seven or more. A singularity configuration with only exceptional surfaces whose eigenvalues lie in abelian extensions cannot work either. Nonisolated singularities and arbitrary higher-degree correspondences remain open. Draft PR 569 was updated and the static gate passed.
