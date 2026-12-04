# Verification

The mathematical proof, including the uniform constants in its rounding inequality, is in the manuscript. The executable checks use the Python standard library and retain their comparisons under optimized execution.

```sh
python3 -E -B -O verify.py
```

- For dimensions two through eight, the verifier builds integer directions for a Helmert basis and a regular simplex in the same hyperplane. It checks both quadratic energies and the residue-dependent competitor gap using normalized Gram entries with exact multiplicities. In four examples it also rounds the actual fractional-power energies upward by integer powering and bisection.
- A cluster tilted along four complex phases has a positive transverse mass and a strictly smaller quadratic energy than the balanced basis. The verifier checks that mass from its eigenvalues and compares it with the sum of the actual pair defects. A second control has zero transverse mass and nonorthogonal principal lines. The planar triangle gives opposite comparisons with the balanced basis at two rational exponents.
- Exhaustive small multiplicity vectors check the equalities in integer balancing. Forward-difference certificates check the signs of the polynomial margins for every integer dimension at least two.

A blind Claude Opus 5.5 session received the proposed asymptotic statement and hints about the quadratic deficit, overlap defect and rounding. It had no manuscript, code or tool access. It recovered both orders for real and complex frames, using symmetric orthogonalization and diagonal masses in a rounded orthonormal basis. It independently distinguished uniqueness strictly below the transition from possible ties at the transition. Its dimension constants differ from those in the manuscript. Its same-cluster trace estimate also shortens the submitted proof by replacing a comparison with the other clusters.

A separate read-only Claude Opus 5.5 manuscript review checked the explicit constants, the anchor argument on every point, the same-cluster trace estimate, the centered trace expansion and the competing tight frame. It requested an explicit treatment of configurations with only zero or unit overlaps in the uniqueness corollary, field-specific thresholds, and the finite cardinality condition. The revised statement includes all three. A fresh Claude Opus 5.5 review of the revised proof returned **ACCEPT**, confirming both uniqueness cases, the inclusion of the field-specific optimality intervals and the strict transition bound. The proof reviews used no tools. The verifier was executed separately.
