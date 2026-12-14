# Single-Nomination Impartial Selection (`n = 5..9` Exact Minimax Certificates)

This directory contains exact-rational primal and LP-dual (Farkas) certificates determining the
exact minimax approximation ratios $\alpha^*(\mathcal{G}_n)$ of randomized impartial selection
mechanisms on $n$-vertex loopless single-nomination (functional) digraphs $\mathcal{G}_n$ for
$n \in \{5, 6, 7, 8, 9\}$:

| $n$ | Unlabeled classes | Deleted classes | Labeled $(n-1)^n$ | Exact $\alpha^*(\mathcal{G}_n)$ |
| --- | ---: | ---: | ---: | :---: |
| $5$ | $13$ | $19$ | $1{,}024$ | $3/4$ |
| $6$ | $40$ | $47$ | $15{,}625$ | $35/48$ |
| $7$ | $100$ | $130$ | $279{,}936$ | $76/105$ |
| $8$ | $291$ | $343$ | $5{,}764{,}801$ | $139/192$ |
| $9$ | $797$ | $951$ | $134{,}217{,}728$ | $457/630$ |

In particular, this settles the exact finite-$n$ tightness question for Cembrano, Fischer, and
Klimm's fixed-$n$ upper bound $\frac{3n^3 - 19n^2 + 30n - 4}{4n(n-2)(n-4)}$ (*Mathematics of
Operations Research* 51(2):1486-1513, 2026) at $n = 6, 7, 8, 9$ (including the global minimum
$76/105$ at $n = 7$) and refutes the unproved $n \in \{7, 8, 9\}$ entry cited in Footnote 1 of
Cembrano-Fischer-Klimm (2026) from Fischer-Klimm (2015).

## Files

- `exact_minimax_n5_to_n9.json`: Exact rational primal selection probabilities $x([G_{-v}])$ and
  exact rational dual multipliers $(y_{[G]}, u_{[G]})$ for $n \in \{5, 6, 7, 8, 9\}$.
- `verify_impartial_selection.py`: Pure Python standard-library verifier checking Burnside
  orbit-stabilizer completeness, primal feasibility, LP-dual optimality, and exhaustive labeled
  evaluation on $n = 5$ ($1{,}024$ digraphs) and $n = 6$ ($15{,}625$ digraphs).
- `manifest.toml`: Declarative certificate manifest with positive and negative controls.
