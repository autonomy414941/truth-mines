# Domination Polynomials with Only Real Roots

Computational verification of Oboudi's conjecture (every connected graph of order at least two whose domination polynomial has only real roots is sunlike) and six algebraic leafless-cluster theorems.

## Claims

1. **`c-engine-cross-checks` (`standard`)**: Builds `leafed.c`, `trees.c`, and `core_leaves.c` and cross-checks their domination polynomial computations and sunlike classification against direct subset enumeration (`brute_check.py`, `brute_check_trees.py`, `brute_check_core.py`) across complete pure-Python catalogues of connected graphs (orders 2–5), trees (orders 2–9), and core-plus-pendant families.
2. **`algebraic-leafless-cluster-theorems` (`heavy`)**: Requires `cypari2`. Verifies exact symbolic identities, Sturm real-root bounds, and Hankel moment criteria for leafless vertex clusters (`isolated_leafless_vertex.py`, `odd_leaf_counts.py`, `dominated_leafless_vertex.py`, `low_degree_leafless_vertex.py`, `cluster_moment_criterion.py`).
3. **`exhaustive-oboudi-search` (`heavy`)**: Requires `nauty` (`geng`, `gentreeg`) and `cypari2`. Replays the exhaustive search over connected graphs up to order 12, trees up to order 24, and core-plus-pendant graphs ($r \le 8, M = 4$ and $r = 9, M = 2$), checking all Newton-passing non-sunlike polynomials via PARI's `polsturm`.

## Files

- `leafed.c`, `trees.c`, `core_leaves.c`: C domination polynomial generators and Newton-inequality filters.
- `brute_check.py`, `brute_check_trees.py`, `brute_check_core.py`: direct dominating-set enumerators.
- `check_c_engines.py`: self-contained catalogue generator, C-engine cross-checker, negative-control runner, and nauty+PARI pipeline driver.
- `real_roots.py`, `real_roots_tagged.py`: exact PARI Sturm real-root checkers.
- `isolated_leafless_vertex.py`, `odd_leaf_counts.py`, `dominated_leafless_vertex.py`, `low_degree_leafless_vertex.py`, `cluster_moment_criterion.py`: PARI verifiers for the leafless-cluster theorems.
