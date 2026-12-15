# Lower Bound for the Growth Constant of Fixed Polycubes

Integer transfer-matrix certificate proving lower bounds on the growth constant $\lambda_3 = \lim_{n \to \infty} A_n^{1/n}$ of fixed three-dimensional polycubes (connected lattice animals in $\mathbb{Z}^3$) via a quotient transfer graph with jumps $(17, 21, 22)$.

## Claims

1. **`polycube-transfer-controls-and-six-site` (`standard`)**: Builds `verify.cpp`, runs `controls.py` (20 exact return-polynomial cross-checks against finite binary-word enumeration, 1,126 lifted 3D translation classes through volume 5, winding-cycle and exact rational rounding checks), and runs the six-site transfer certificate (`4,292,166` states) proving $\lambda_3 > 7.05$, plus a negative control verifying rejection of $\lambda_3 > 7.50$ at six sites.
2. **`polycube-eight-site-record` (`heavy`)**: Runs the eight-site transfer certificate (`210,922,790` states, requiring ~30 GiB RAM) with jumps $(17, 21, 22)$ and rate $147/20$, certifying strict growth with minimum ratio $10\,156\,110\,526\,823 / 10\,156\,069\,141\,730$ and proving $\lambda_3 > 7.3500037$, plus a negative control rejecting $150/20 = 7.50$.

## Files

- `verify.cpp`: C++20 transfer-matrix state enumerator and integer lower-bound verifier.
- `controls.py`: finite-enumeration, geometric-lifting, and exact-rounding control suite.
