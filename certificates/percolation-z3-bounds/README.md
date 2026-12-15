# Deterministic Lower Bound for Cubic-Lattice Bond Percolation

Exact integer and directed-rounding dyadic transfer-matrix certificates proving $p_c^{\mathrm{bond}}(\mathbb{Z}^3) > 22553/100000 = 0.22553$, via an 11-step lookback geodesic transfer matrix over 881,147 symmetry-reduced self-avoiding walk states (41,934,150 oriented walks) and 4,177,905 directed extensions.

## Claims

1. **`cubic-bond-percolation-cpp-and-cube` (`standard`)**: Exhaustively checks 444 individual path probability bounds on all 4,096 bond configurations of the unit cube (`check_cube.py`), builds the independent C++17 62-bit dyadic verifier (`independent.cpp`), certifies $\rho(M) \le 99999/100000$ at $p = 22553/100000$ and $\rho(M) \ge 100001/100000$ at $113/500$ and $1/2$, and verifies negative contraction controls at $p = 113/500$ and $p = 1/2$.
2. **`cubic-bond-percolation-exact-rational` (`heavy`)**: Runs the exact rational Python verifier (`verify.py`) confirming all three exact spectral-radius certificates and rejecting contraction at $p = 113/500$ (~141s wall time on standard hardware).

## Files

- `independent.cpp`: C++17 symmetry-reduced transfer-matrix builder and 128-bit integer verifier.
- `verify.py`: pure-Python exact-`Fraction` transfer-matrix verifier.
- `check_cube.py`: exhaustive 4,096-configuration unit-cube path-bound audit.
