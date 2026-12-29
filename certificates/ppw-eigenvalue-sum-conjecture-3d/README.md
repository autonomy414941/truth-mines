# 3D Payne-Polya-Weinberger Eigenvalue Sum Conjecture Certificates

This certificate family (`ppw-eigenvalue-sum-conjecture-3d`) certifies `ThreeDimPPWBartaCoverHolds` across all 73 rational regions partitioning the ordered 3D anisotropy simplex `{(p, q) : p >= 0, q >= 0, p + q < 1}` for the three-dimensional Payne-Polya-Weinberger eigenvalue sum conjecture:

```
(lambda_2 + lambda_3 + lambda_4) / lambda_1 <= 3 * j_{3/2, 1}^2 / j_{1/2, 1}^2 = 3 * j_{3/2, 1}^2 / pi^2
```

## Components

- `certificate_data.json` — exact rational parameters (`denom = 1048576`) for the 73 regions:
  1. **Regime I (`0 <= p + q <= 1/8`)**: second-order `O(h^2)`-divided unit-ball Barta perturbation around the isotropic 3D spherical Bessel optimizer.
  2. **42 Unit-Ball Trapezoid Triangles (`"ball"`)**: shared positive piecewise-polynomial + Bessel weight on `|y|^2 < 1` with perspective-convex vertex flux interpolation.
  3. **30 Two-Zone Outer-Ellipsoid Trapezoid Triangles (`"outer"`)**: two-zone (`|y|^2 < 1` and `1 <= |y|^2, E(y) < 1`) Barta witnesses on axis-aligned ellipsoids `R_k = R_num[k] / 16 > 1`.
- `verify.cpp` — independent C++20 verifier using IEEE-754 hardware directed outward rounding (`FE_UPWARD`), 3D `j_{3/2,1}` enclosure, exact mesh partition check, Bernstein algebraic simplex positivity, and adaptive radial subdivision.
- `verify_dyadic.py` — independent pure-Python 3.12 stdlib verifier using exact 160-bit dyadic integer interval arithmetic (`[lo, hi] * 2^-160`, zero floating-point operations) and multivariate Bernstein simplex subdivision.
- `manifest.toml` — `standard`-tier manifest binding both positive verifiers and 10 negative tamper-rejection checks to the Lean reduction in `TruthMines/Results/PPWEigenvalueSumConjecture3D/`.
