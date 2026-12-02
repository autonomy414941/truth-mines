# Alpern Rendezvous Experiments & Independent Verification

This directory holds the prior-art search log and the standalone exact-arithmetic verifier for
`TruthMines/AlpernRendezvous/`:

- `prior-work.md`: automated prior-art search record covering OpenAlex, arXiv, GitHub, Palomar,
  and LeftToSolve (automated queries do not by themselves prove novelty; manual inspection of
  matched items, including `lefttosolve2/open-math-agents#10719` which states the open `4.25`
  conjecture without proving bounds, found no published bound beating $(4.1520, 4.2574)$ of
  Han, Du, Vera, and Zuluaga, *Operations Research* 56(3), 2008, DOI `10.1287/opre.1070.0439`).
- `verify_alpern_bounds.py`: pure-Python (`int` / `fractions.Fraction`, zero floats, zero external
  dependencies) verifier that strips Lean comments and parses only the active `upperEntries` and
  `lowerCertCompactData` declarations from `TruthMines/AlpernRendezvous/UpperCertData.lean` and
  `TruthMines/AlpernRendezvous/LowerCertData.lean`, independently checking:
  1. Every one of the 372 length-18 generators is a valid $\pm 1$-step trajectory starting at $+1$,
     all $372^2$ pairs are distance-preserving across all 4 orientations, and the exact renewal
     expectation $\frac{1697999546}{399105172} < \frac{425452}{100000}$.
  2. Every one of the $256^2 = 65{,}536$ entries of the $n = 9$ $\mathbb{Z}_2$-symmetric integer
     Cholesky certificate $(L_+, L_-)$ satisfies both entrywise matrix inequalities for $p = 4199$,
     $q = 1000$, $B = 100000$ via direct exact integer dot products (independently cross-checking
     the Lean Kronecker verifier; the finite-horizon reduction itself is verified in Lean).

Run from the repository root:

```bash
python3 experiments/alpern-rendezvous/verify_alpern_bounds.py
```
