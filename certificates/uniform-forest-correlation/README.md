# Pairwise Edge Correlation in Uniform Forests

Computational verification that $\gamma_G(e, f) = \Pr(e \in F)\Pr(f \in F) - \Pr(e, f \in F) \ge 0$ for every simple graph $G$ on at most ten vertices and every pair of distinct edges $e \ne f$ of $G$ (with equality iff no simple cycle contains both $e$ and $f$), together with series-substitution negative-coefficient bounds on 21 selected marked graphs plus one length-12 coefficient. Order 10 is enumerated over biconnected graphs only; non-biconnected 10-vertex graphs reduce by block factorization of uniform forests to blocks of order at most 9 (smaller blocks are embedded by padding with isolated vertices), covered by the complete order-9 census.

## Claims

1. **`series-and-census-witnesses` (`standard`)**: Builds `census.cpp`, verifies series-substitution identities and negative-coefficient bounds on 21 selected marked graphs (all 15 marked $K_4$ pairs plus 6 additional cases) and one selected length-12 coefficient (`verify_series_coefficients.py`), cross-checks `census` (`--counts`, `--check-trees`, and full census) against direct forest enumeration on all 52 unlabeled simple graphs of orders 1–5 (generated in pure Python), checks Burnside's lemma edge-count totals on `nine-vertices.csv`, and verifies all 34 nine-vertex and 36 ten-vertex gap witnesses against both `census --counts` and independent forest enumeration / contraction-cut computation.
2. **`full-nine-and-ten-vertex-census` (`heavy`)**: Requires `nauty` (`geng` / `nauty-geng`). Replays the complete nine-vertex census (274,668 graphs, 43,481,290 edge pairs) and the ten-vertex biconnected census (12,005,168 catalogue graphs, 9,743,542 biconnected graphs, 2,570,347,998 edge pairs), checking against `nine-vertices.csv`, `ten-vertices.csv`, and `geng -C`.

## Files

- `census.cpp`: C++20 exact Bareiss matrix-tree and subset-DP forest-correlation census engine.
- `verify.py`: pure-Python small-order cross-checker, Burnside counter, witness enumerator/contraction verifier, and full-census replay driver.
- `verify_series_coefficients.py`: exact Rayleigh-polynomial series substitution and negative-coefficient bound verifier.
- `nine-vertices.csv`, `ten-vertices.csv`: certified census summary tables and gap witnesses for orders 9 and 10.
