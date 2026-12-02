# Alpern Rendezvous Experiments & Independent Verification

This directory holds the prior-art audit and the standalone exact-arithmetic verifier for
`TruthMines/AlpernRendezvous/`:

- `prior-work.md`: prior-art audit record confirming that the $(4.1520, 4.2574)$ interval of
  Han, Du, Vera, and Zuluaga (*Operations Research* 56(3), 2008, DOI `10.1287/opre.1070.0439`)
  remained undefeated prior to this formalization.
- `verify_alpern_bounds.py`: pure-Python (`int` / `fractions.Fraction`, zero floats, zero external
  dependencies) verifier that parses the exact certificate tables directly from
  `TruthMines/AlpernRendezvous/UpperCertData.lean` and
  `TruthMines/AlpernRendezvous/LowerCertData.lean` and independently checks:
  1. Every one of the 372 length-18 generators is a valid $\pm 1$-step trajectory starting at $+1$,
     all $372^2$ pairs are distance-preserving across all 4 orientations, and the exact renewal
     expectation $\frac{1697999546}{399105172} < \frac{425452}{100000}$.
  2. Every one of the $256^2 = 65{,}536$ entries of the $n = 9$ $\mathbb{Z}_2$-symmetric integer
     Cholesky certificate $(L_+, L_-)$ satisfies both matrix inequalities for $p = 4199$,
     $q = 1000$, $B = 100000$ via direct exact integer dot products (independently cross-checking
     the Lean Kronecker verifier).

Run from the repository root:

```bash
python3 experiments/alpern-rendezvous/verify_alpern_bounds.py
```
